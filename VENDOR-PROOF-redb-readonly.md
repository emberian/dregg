# vendor/redb-readonly: provenance and delta

`vendor/redb-readonly` is redb 2.6.3 from crates.io with one added entry
point, `ReadOnlyDatabase`: a non-repairing, read-only open of a clean
file-format-v2 image. The copied-store reader in
`persist/src/copied_store_admission.rs` uses it to audit a byte copy of a
`dregg.redb` store without a writable fd, without the writer lock, and without
the writable open/drop protocol (which repairs a dirty file and flushes
allocator state on drop). `Database` and `Builder` are unchanged.

## Source

- Archive: `redb-2.6.3.crate` from crates.io. Its SHA-256 is
  `8eca1e9d98d5a7e9002d0013e18d5a9b000aee942eb134883a82f06ebffb6c01`, equal to
  the `cksum` of the 2.6.3 entry in the sparse index
  (`https://index.crates.io/re/db/redb`).
- Upstream VCS commit (from the crate's `.cargo_vcs_info.json`):
  `f4e3eb69dc2a4b4e01fefff0b9e039c6c7ab98f6`.

## Delta from the archive

`diff -rq` between a fresh extraction of that archive and this directory:

| path | change |
|---|---|
| `Cargo.lock` | omitted (the crate's own `.gitignore` excludes it) |
| `Cargo.toml.orig` | omitted (packaging metadata) |
| `.cargo-ok` | added: cargo's 7-byte extraction marker `{"v":1}`, not crate content |
| `src/tree_store/page_store/read_only_tests.rs` | added: unit tests for the read-only open (392 lines) |
| `src/lib.rs` | +1 -1: export `ReadOnlyDatabase` |
| `src/db.rs` | +125: the `ReadOnlyDatabase` handle |
| `src/tree_store/page_store/page_manager.rs` | +138 -15: read-only mode of `TransactionalMemory` |
| `src/tree_store/page_store/header.rs` | +44: read-only header and layout checks |
| `src/tree_store/page_store/region.rs` | +9: an empty allocator set for read-only mode |
| `src/tree_store/page_store/mod.rs` | +2: register the test module |
| `src/tree_store/btree_base.rs` | +57: checked node accessors |
| `src/tree_store/btree.rs` | +88: B-tree validation walk |
| `src/tree_store/table_tree_base.rs` | +95: checked table-definition decode |
| `src/tree_store/table_tree.rs` | +30: validate every live tree before typed reads |

All other files are byte-identical to the archive. Every change outside
`page_manager.rs` is an addition; no upstream line in those files is removed or
edited.

To reproduce:

    sha256sum redb-2.6.3.crate
    mkdir pristine && tar -xzf redb-2.6.3.crate -C pristine
    diff -rq pristine/redb-2.6.3 vendor/redb-readonly

## What the additions do

- `ReadOnlyDatabase::open` / `open_with_backend` (`db.rs`) take a read-only
  `File` or a caller's `StorageBackend` plus a capture ceiling in bytes. An
  image whose apparent length exceeds the ceiling is refused before anything is
  reserved, so a sparse file cannot size the allocation. Otherwise the image is
  captured once into memory with fallible reservation and page-sized reads;
  short reads and a length that changes during capture refuse. Later reads are
  served from the captured bytes only. The handle registers the committed
  transaction id (no write transaction can start, so a committed id of
  `u64::MAX` does not wrap) and offers only `begin_read`.
- `TransactionalMemory::new_read_only` (`page_manager.rs`) never initializes
  and refuses, instead of repairing: an invalid magic number or corrupt primary
  slot, a non-v2 commit slot, a non-matching page size, the recovery-required
  bit, a layout length that differs from the file length, and a file length
  that moves between measurements. The repair branch has a second guard of its
  own. Allocator region headers are not parsed in this mode (`region.rs`
  supplies an empty allocator set), and `Drop` writes nothing. Every page
  request is range-checked (order, region, index, span, address arithmetic)
  before any cache or backend allocation.
- `header.rs` refuses empty region sets, zero capacity, capacity beyond the
  20-bit page index, a trailing region larger than capacity, overflowing region
  counts or lengths, and non-boolean root flags, before the infallible layout
  helpers run.
- `btree_base.rs`, `btree.rs`, `table_tree_base.rs`, `table_tree.rs`: before a
  read transaction is handed out, the user and system master trees, every
  described table (normal and multimap) and the freed tree are walked
  iteratively. Node tags, counts, offset tables and spans are checked before the
  checksum and before any upstream accessor runs; one interval map over all
  live trees refuses repeated pages, overlaps and cycles; leaf depth must be
  uniform and below log2 of the file's page count. Table definitions and
  string keys/values are decoded through checked paths.

The one change to the writable path: `get_page_extended` turns a page length
that does not fit in `usize` into `StorageError::Corrupted` where upstream
panicked on `try_into().unwrap()`. With a valid layout that branch is
unreachable.

## Limits

- The capture is not an atomic filesystem snapshot. A writer racing the
  capture can produce an inconsistent image; the checks above are structural
  and do not authenticate content. The copied-store reader still runs its
  externally anchored hybrid-signature audit on top.
- Memory and work are bounded by the file length and the capture ceiling, not
  by a process memory limit.
- Allocator, savepoint and freed-list payloads are not interpreted in
  read-only mode, so they are neither validated nor used.
- Typed access is checked for the codecs the copied-store reader uses (`u64`
  and `&str` keys, byte values). Other `Key`/`Value` codecs are not made
  fallible by the structural walk.
