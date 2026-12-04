// Synthetic source controls for the public read-only boundary. These fixtures
// deliberately recompute envelope checksums: checksums are not structural proof.
// No application initialization, real stores, keys, or authentication substitutes.
use super::header::{DB_HEADER_SIZE, DatabaseHeader};
use super::layout::{DatabaseLayout, RegionLayout};
use super::{FILE_FORMAT_VERSION2, PAGE_SIZE, PageNumber, xxh3_checksum};
use crate::transaction_tracker::TransactionId;
use crate::tree_store::{BRANCH, BtreeHeader, InternalTableDefinition, LEAF, TableType};
use crate::{ReadOnlyDatabase, StorageBackend, TableDefinition, Value};
use std::io;
use std::mem::size_of;
use std::sync::{Arc, Mutex};
use std::sync::atomic::{AtomicU64, Ordering};

#[derive(Debug, Clone)]
struct Evidence {
    bytes: Arc<Mutex<Vec<u8>>>,
    writes: Arc<AtomicU64>,
}

/// The capture ceiling every control above opens under. The fixtures here are
/// kilobytes; the ceiling only has to be above them.
const CAPTURE_CEILING: u64 = 1 << 30;

impl StorageBackend for Evidence {
    fn len(&self) -> io::Result<u64> { Ok(self.bytes.lock().unwrap().len() as u64) }
    fn read(&self, offset: u64, len: usize) -> io::Result<Vec<u8>> {
        let bytes = self.bytes.lock().unwrap();
        bytes.get(offset as usize..offset as usize + len).map(|b| b.to_vec())
            .ok_or_else(|| io::ErrorKind::UnexpectedEof.into())
    }
    fn set_len(&self, _: u64) -> io::Result<()> {
        self.writes.fetch_add(1, Ordering::Relaxed);
        Err(io::ErrorKind::PermissionDenied.into())
    }
    fn write(&self, _: u64, _: &[u8]) -> io::Result<()> {
        self.writes.fetch_add(1, Ordering::Relaxed);
        Err(io::ErrorKind::PermissionDenied.into())
    }
    fn sync_data(&self, _: bool) -> io::Result<()> { Ok(()) }
}

fn number(index: u32) -> PageNumber { PageNumber::new(0, index, 0) }

fn root(index: u32, data: &[u8], length: u64) -> BtreeHeader {
    BtreeHeader::new(number(index), xxh3_checksum(data), length)
}

fn leaf(fixed_key: bool, fixed_value: bool, pairs: &[(&[u8], &[u8])]) -> Vec<u8> {
    let count = pairs.len();
    let mut data = vec![0; 4 + 4 * count * (usize::from(!fixed_key) + usize::from(!fixed_value))];
    data[0] = LEAF;
    data[2..4].copy_from_slice(&(count as u16).to_le_bytes());
    for (n, (key, _)) in pairs.iter().enumerate() {
        data.extend_from_slice(key);
        if !fixed_key {
            let end = data.len() as u32;
            data[4 + 4 * n..8 + 4 * n].copy_from_slice(&end.to_le_bytes());
        }
    }
    for (n, (_, value)) in pairs.iter().enumerate() {
        data.extend_from_slice(value);
        if !fixed_value {
            let start = 4 + 4 * n + if fixed_key { 0 } else { 4 * count };
            let end = data.len() as u32;
            data[start..start + 4].copy_from_slice(&end.to_le_bytes());
        }
    }
    data
}

fn branch(children: &[BtreeHeader]) -> Vec<u8> {
    let count = children.len() - 1;
    let start = 8 + children.len() * 24;
    let mut data = vec![0; start + count * 4];
    data[0] = BRANCH;
    data[2..4].copy_from_slice(&(count as u16).to_le_bytes());
    for (n, child) in children.iter().enumerate() {
        data[8 + n * 16..24 + n * 16].copy_from_slice(&child.checksum.to_le_bytes());
        let offset = 8 + children.len() * 16 + n * 8;
        data[offset..offset + 8].copy_from_slice(&child.root.to_le_bytes());
    }
    for n in 0..count {
        data.push(b'x' + n as u8);
        let end = data.len() as u32;
        data[start + 4 * n..start + 4 * n + 4].copy_from_slice(&end.to_le_bytes());
    }
    data
}

fn image(selected: Option<BtreeHeader>, pages: &[(u32, Vec<u8>)]) -> Evidence {
    // A single small region, with capacity derived from the fixture.
    let capacity = pages.iter().map(|(n, _)| n + 1).max().unwrap_or(1);
    let layout = DatabaseLayout::new(1, RegionLayout::new(capacity, 1, PAGE_SIZE as u32), None);
    let mut header = DatabaseHeader::new(layout, TransactionId::new(0), FILE_FORMAT_VERSION2, number(0));
    header.recovery_required = false;
    header.secondary_slot_mut().user_root = selected;
    header.swap_primary_slot();
    let mut bytes = vec![0; layout.len() as usize];
    bytes[..DB_HEADER_SIZE].copy_from_slice(&header.to_bytes(true));
    for (n, page) in pages {
        let start = (2 + *n as usize) * PAGE_SIZE;
        bytes[start..start + page.len()].copy_from_slice(page);
    }
    Evidence { bytes: Arc::new(Mutex::new(bytes)), writes: Arc::new(AtomicU64::new(0)) }
}

fn refused(evidence: Evidence) {
    let before = evidence.bytes.lock().unwrap().clone();
    let error = ReadOnlyDatabase::open_with_backend(evidence.clone(), CAPTURE_CEILING).err().expect("corrupt image must refuse");
    assert!(matches!(error, crate::DatabaseError::Storage(crate::StorageError::Corrupted(_))), "{error}");
    assert_eq!(evidence.writes.load(Ordering::Relaxed), 0);
    assert_eq!(*evidence.bytes.lock().unwrap(), before);
}

fn table_image(mut definition: impl FnMut(&mut Vec<u8>), data: Vec<u8>) -> Evidence {
    let header = root(1, &data, 1);
    let table = InternalTableDefinition::new::<u64, &'static [u8]>(TableType::Normal, Some(header), 1);
    let mut encoded = InternalTableDefinition::as_bytes(&table);
    definition(&mut encoded);
    let master = leaf(false, false, &[(b"x", &encoded)]);
    image(Some(root(0, &master, 1)), &[(0, master), (1, data)])
}

#[test]
fn valid_empty_and_typed_images_and_capture_stability() {
    let empty = image(None, &[]);
    let db = ReadOnlyDatabase::open_with_backend(empty.clone(), CAPTURE_CEILING).unwrap();
    db.begin_read().unwrap().close().unwrap();
    drop(db);
    assert_eq!(empty.writes.load(Ordering::Relaxed), 0);

    let data = leaf(true, false, &[(&7u64.to_le_bytes(), b"evidence")]);
    let evidence = table_image(|_| {}, data);
    let before = evidence.bytes.lock().unwrap().clone();
    let db = ReadOnlyDatabase::open_with_backend(evidence.clone(), CAPTURE_CEILING).unwrap();
    // Mutating the original source after capture cannot swap bytes underneath
    // later validation or typed reads. This does not claim atomic capture.
    assert_eq!(*evidence.bytes.lock().unwrap(), before);
    evidence.bytes.lock().unwrap().fill(0xff);
    let txn = db.begin_read().unwrap();
    let table = txn.open_table(TableDefinition::<u64, &[u8]>::new("x")).unwrap();
    assert_eq!(table.get(7).unwrap().unwrap().value(), b"evidence");
    drop(table);
    txn.close().unwrap();
    drop(db);
    assert_eq!(evidence.writes.load(Ordering::Relaxed), 0);
}

#[test]
fn checksum_correct_node_tag_count_and_span_corruptions_refuse() {
    let valid = leaf(false, false, &[(b"a", b"b"), (b"c", b"d")]);
    for (offset, replacement) in [
        (0, vec![0xff]), (2, 0u16.to_le_bytes().to_vec()),
        (2, u16::MAX.to_le_bytes().to_vec()),
        (4, 0u32.to_le_bytes().to_vec()),
        (8, 1u32.to_le_bytes().to_vec()),
        (12, u32::MAX.to_le_bytes().to_vec()),
    ] {
        let mut data = valid.clone();
        data[offset..offset + replacement.len()].copy_from_slice(&replacement);
        refused(image(Some(root(0, &data, 2)), &[(0, data)]));
    }
}

#[test]
fn checksum_correct_table_metadata_and_fixed_width_corruptions_refuse() {
    let valid = leaf(true, false, &[(&7u64.to_le_bytes(), b"v")]);
    for (offset, replacement) in [
        (0, vec![0xff]), (9, vec![2]), (42, vec![2]), (47, vec![2]),
        (43, u32::MAX.to_le_bytes().to_vec()),
        (52, 0u32.to_le_bytes().to_vec()),
        (60, u32::MAX.to_le_bytes().to_vec()), (64, vec![0xff]),
        (65, vec![0xff]), (1, u64::MAX.to_le_bytes().to_vec()),
    ] {
        refused(table_image(|data| {
            data[offset..offset + replacement.len()].copy_from_slice(&replacement);
        }, valid.clone()));
    }
    for len in [0, 1, 9, 42, 63, 64, 65] {
        refused(table_image(|data| data.truncate(len), valid.clone()));
    }
}

#[test]
fn out_of_region_order_overlap_cycle_and_false_cardinality_refuse() {
    let definition = InternalTableDefinition::new::<u64, u64>(TableType::Normal, None, 0);
    let encoded = InternalTableDefinition::as_bytes(&definition);
    let data = leaf(false, false, &[(b"x", &encoded)]);
    for number in [PageNumber { region: 1, page_index: 0, page_order: 0 },
        PageNumber { region: 0, page_index: 0, page_order: 31 },
        PageNumber { region: 0, page_index: 1, page_order: 0 }] {
        let header = BtreeHeader::new(number, xxh3_checksum(&data), 1);
        refused(image(Some(header), &[(0, data.clone())]));
    }
    refused(image(Some(root(0, &data, u64::MAX)), &[(0, data.clone())]));
    // Branch child points to itself: the page is claimed again before its
    // supplied child checksum can trigger a recursive read.
    let cycle = branch(&[root(0, &[], 1), root(1, &data, 1)]);
    refused(image(Some(root(0, &cycle, 2)), &[(0, cycle), (1, data.clone())]));
    let repeated = branch(&[root(1, &data, 1), root(1, &data, 1)]);
    refused(image(Some(root(0, &repeated, 2)), &[(0, repeated), (1, data.clone())]));
    // A larger-order parent aliases a base-page child. Exact PageNumber sets
    // would miss this overlap (and PageNumber::Ord itself can assert on it).
    let parent = branch(&[root(1, &data, 1), root(1, &data, 1)]);
    let overlapping = BtreeHeader::new(PageNumber::new(0, 0, 1), xxh3_checksum(&parent), 2);
    refused(image(Some(overlapping), &[(0, parent), (1, data)]));
}

#[test]
fn multimap_inline_and_subtree_controls_use_checked_envelopes() {
    let values = leaf(true, true, &[(&9u64.to_le_bytes(), b"")]);
    let mut inline = vec![1];
    inline.extend_from_slice(&values);
    let mut subtree = vec![3];
    subtree.extend_from_slice(&root(2, &values, 1).to_le_bytes());
    let mut bad_inline = inline.clone();
    bad_inline[1] = BRANCH;
    let mut short_subtree = subtree.clone();
    short_subtree.pop();
    let mut bad_offset = inline.clone();
    bad_offset[3..5].copy_from_slice(&u16::MAX.to_le_bytes());
    for (collection, valid, has_subtree) in [
        (inline, true, false), (subtree, true, true),
        (vec![], false, false), (vec![0xff], false, false),
        (bad_inline, false, false), (short_subtree, false, false),
        (bad_offset, false, false),
    ] {
        let data = leaf(true, false, &[(&7u64.to_le_bytes(), &collection)]);
        let definition = InternalTableDefinition::new::<u64, u64>(TableType::Multimap, Some(root(1, &data, 1)), 1);
        let encoded = InternalTableDefinition::as_bytes(&definition);
        let master = leaf(false, false, &[(b"multi", &encoded)]);
        let mut pages = vec![(0, master.clone()), (1, data)];
        if has_subtree { pages.push((2, values.clone())); }
        let evidence = image(Some(root(0, &master, 1)), &pages);
        if valid {
            let db = ReadOnlyDatabase::open_with_backend(evidence.clone(), CAPTURE_CEILING).unwrap();
            let txn = db.begin_read().unwrap();
            let table = txn.open_multimap_table(crate::MultimapTableDefinition::<u64, u64>::new("multi")).unwrap();
            assert_eq!(table.get(7).unwrap().next().unwrap().unwrap().value(), 9);
            drop(table);
            txn.close().unwrap();
            drop(db);
            assert_eq!(evidence.writes.load(Ordering::Relaxed), 0);
        } else {
            refused(evidence);
        }
    }
}

#[test]
fn invalid_utf8_in_application_string_keys_refuses_before_typed_comparison() {
    let data = leaf(false, false, &[(b"\xff", b"v")]);
    let definition = InternalTableDefinition::new::<&'static str, &'static [u8]>(
        TableType::Normal, Some(root(1, &data, 1)), 1,
    );
    let encoded = InternalTableDefinition::as_bytes(&definition);
    let master = leaf(false, false, &[(b"strings", &encoded)]);
    refused(image(Some(root(0, &master, 1)), &[(0, master), (1, data)]));
}

#[test]
fn selected_system_and_freed_roots_are_not_skipped() {
    for system in [false, true] {
        let bad = vec![0xff; 4];
        let evidence = image(None, &[(0, bad.clone())]);
        {
            let mut bytes = evidence.bytes.lock().unwrap();
            let (mut header, _) = DatabaseHeader::from_bytes(&bytes[..DB_HEADER_SIZE]).unwrap();
            header.swap_primary_slot();
            if system { header.secondary_slot_mut().system_root = Some(root(0, &bad, 1)); }
            else { header.secondary_slot_mut().freed_root = Some(root(0, &bad, 1)); }
            header.swap_primary_slot();
            bytes[..DB_HEADER_SIZE].copy_from_slice(&header.to_bytes(true));
        }
        refused(evidence);
    }
}

#[test]
fn checksum_correct_selected_transaction_flags_refuse_non_boolean_encodings() {
    const SLOT_BYTES: usize = 128;
    const FIRST_SLOT: usize = 64;
    const SLOT_CHECKSUM: usize = SLOT_BYTES - size_of::<u128>();
    for flag in 1..=3 {
        let evidence = image(None, &[]);
        {
            let mut bytes = evidence.bytes.lock().unwrap();
            // image() selects slot 1; each root-present byte must be boolean.
            let selected = FIRST_SLOT + SLOT_BYTES;
            bytes[selected + flag] = 2;
            let checksum = xxh3_checksum(&bytes[selected..selected + SLOT_CHECKSUM]);
            bytes[selected + SLOT_CHECKSUM..selected + SLOT_BYTES].copy_from_slice(&checksum.to_le_bytes());
        }
        refused(evidence);
    }
}

#[test]
fn partial_image_with_maximum_region_capacity_still_opens() {
    let layout = DatabaseLayout::new(0,
        RegionLayout::new(super::base::MAX_PAGE_INDEX + 1, 1, PAGE_SIZE as u32),
        Some(RegionLayout::new(1, 1, PAGE_SIZE as u32)));
    let mut header = DatabaseHeader::new(layout, TransactionId::new(0), FILE_FORMAT_VERSION2, number(0));
    header.recovery_required = false;
    let mut bytes = vec![0; layout.len() as usize];
    bytes[..DB_HEADER_SIZE].copy_from_slice(&header.to_bytes(true));
    let evidence = Evidence { bytes: Arc::new(Mutex::new(bytes)), writes: Arc::new(AtomicU64::new(0)) };
    let db = ReadOnlyDatabase::open_with_backend(evidence.clone(), CAPTURE_CEILING).unwrap();
    db.begin_read().unwrap().close().unwrap();
    drop(db);
    assert_eq!(evidence.writes.load(Ordering::Relaxed), 0);
}

#[test]
fn balanced_multilevel_master_is_valid_and_deep_chain_refuses() {
    // Empty table definitions are safe leaves, so the positive control crosses
    // actual multi-level traversal rather than failing on unrelated metadata.
    let table = InternalTableDefinition::new::<u64, u64>(TableType::Normal, None, 0);
    let encoded = InternalTableDefinition::as_bytes(&table);
    let a = leaf(false, false, &[(b"a", &encoded)]);
    let z = leaf(false, false, &[(b"z", &encoded)]);
    let parent = branch(&[root(1, &a, 1), root(2, &z, 1)]);
    let valid = image(Some(root(0, &parent, 2)), &[(0, parent), (1, a.clone()), (2, z.clone())]);
    ReadOnlyDatabase::open_with_backend(valid, CAPTURE_CEILING).unwrap().begin_read().unwrap().close().unwrap();

    let middle = leaf(false, false, &[(b"m", &encoded)]);
    let lower = branch(&[root(3, &a, 1), root(4, &middle, 1)]);
    let uneven = branch(&[root(1, &lower, 2), root(2, &z, 1)]);
    refused(image(Some(root(0, &uneven, 3)), &[
        (0, uneven), (1, lower), (2, z.clone()), (3, a.clone()), (4, middle),
    ]));

    let mut pages = vec![(1, a), (2, z)];
    let mut child = root(1, &pages[0].1, 1);
    // More levels than log2(the fixture's base pages), without recursion in
    // either fixture construction or the validator. Depth is format-derived.
    for index in 3..19 {
        let node = branch(&[child, root(2, &pages[1].1, 1)]);
        child = root(index, &node, child.length + 1);
        pages.push((index, node));
    }
    refused(image(Some(child), &pages));
}

/// A sparse image: `len` reports an APPARENT length the source cannot serve, and
/// every read is counted. Nothing is stored, so an apparent length of 4 EiB
/// costs nothing until something reserves it.
#[derive(Debug, Clone)]
struct Sparse {
    apparent_len: u64,
    reads: Arc<AtomicU64>,
}

impl StorageBackend for Sparse {
    fn len(&self) -> io::Result<u64> { Ok(self.apparent_len) }
    fn read(&self, _: u64, _: usize) -> io::Result<Vec<u8>> {
        self.reads.fetch_add(1, Ordering::Relaxed);
        Err(io::ErrorKind::UnexpectedEof.into())
    }
    fn set_len(&self, _: u64) -> io::Result<()> { Err(io::ErrorKind::PermissionDenied.into()) }
    fn write(&self, _: u64, _: &[u8]) -> io::Result<()> { Err(io::ErrorKind::PermissionDenied.into()) }
    fn sync_data(&self, _: bool) -> io::Result<()> { Ok(()) }
}

#[test]
fn apparent_length_above_the_capture_ceiling_refuses_before_reserving_it() {
    // 4 EiB of apparent length: a reservation for it MUST fail, so the error
    // names which refusal came first. If the ceiling check moves after
    // `try_reserve_exact`, this asserts the allocation arm instead.
    let sparse = Sparse { apparent_len: 1 << 62, reads: Arc::new(AtomicU64::new(0)) };
    let error = ReadOnlyDatabase::open_with_backend(sparse.clone(), 1 << 20)
        .err()
        .expect("an over-ceiling image must refuse");
    assert!(
        matches!(&error, crate::DatabaseError::Storage(crate::StorageError::Io(io))
            if io.to_string() == "read-only image exceeds capture ceiling"),
        "expected the capture ceiling arm, got {error}"
    );
    assert_eq!(sparse.reads.load(Ordering::Relaxed), 0, "capture read the source");

    // One byte over the ceiling is over it — and still refused before any read.
    let over = Sparse { apparent_len: (1 << 20) + 1, reads: Arc::new(AtomicU64::new(0)) };
    let error = ReadOnlyDatabase::open_with_backend(over.clone(), 1 << 20)
        .err()
        .expect("one byte over the ceiling must refuse");
    assert!(
        error.to_string().contains("read-only image exceeds capture ceiling"),
        "expected the capture ceiling arm, got {error}"
    );
    assert_eq!(over.reads.load(Ordering::Relaxed), 0, "capture read the source");
}
