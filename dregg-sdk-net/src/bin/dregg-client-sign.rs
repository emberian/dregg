//! `dregg-client-sign` — the SDK-side reference CLIENT-SIGN tool.
//!
//! One small binary that lets any subprocess-capable harness commit a REAL
//! client-signed turn to a dregg node without linking the SDK itself: load a
//! named `~/.dregg/profiles/` identity, build a single-action `EmitEvent`
//! turn carrying an opaque payload, hybrid-sign it (Ed25519 + ML-DSA-65 over
//! the same turn bytes — the deployed `require_pq` posture), and POST the
//! postcard `SignedTurn` to the node's client-signed ingress `/turns/submit`.
//!
//! Why a bin HERE and not a `dregg turn` verb: the CLI crate is deliberately
//! SDK-free ("Lean-free and cross-platform clean", cli/Cargo.toml) and its own
//! turn module documents that the signed-envelope path belongs to the SDK.
//! `dregg-sdk-net` IS the networked SDK layer — every dependency this tool
//! needs is already in the crate's graph, so the whole surface is this file.
//!
//! Verbs (stdout = exactly one JSON object; progress on stderr):
//!
//!   join   ensure the profile exists (create on first use) and its canonical
//!          agent cell is faucet-materialized and funded to the requested floor.
//!   send   commit ONE client-signed turn AS the profile's own cell: an
//!          `EmitEvent` on the cell (topic = `symbol(--topic)`, data = the
//!          payload packed 8 bytes/word into the u64-safe low lane) with the
//!          full payload string as the turn memo (length-prefixed into
//!          `Turn::hash`, so the signature binds it). Exit 0 only when the
//!          node has receipted the turn.
//!   head / prepare / submit  the same send in two steps. `prepare` signs the
//!          send turn from a node-reported head and writes the exact
//!          `SignedTurn` bytes to a file, printing the turn hash; `submit`
//!          posts those bytes later. A caller binds the hash into its own
//!          record between the two, and a retry posts the same bytes.
//!   keygen / pubkey / sign-bytes / verify-bytes  the identity's keys and
//!          domain-tagged signatures over application bytes, on the SDK's own
//!          key path (`dregg_sdk::domain_sig`). `--domain` is required, and a
//!          signature made here is not a turn signature, nor the reverse.
//!   transfer  move `--amount` computrons from the profile's own cell to
//!          `--to`. The signer is the SOURCE: `Effect::Transfer { from: own
//!          cell, to, amount }` on an action whose target is that same cell,
//!          so the executor gates the withdrawal on `Send` over the signed
//!          action. Exit 0 only when a receipt for EXACTLY this turn hash is
//!          on the node's chain at an accepted finality.
//!
//! Env (flags win): DREGG_NODE_URL (default http://127.0.0.1:8899); the bearer
//! for the protected ingress from `--token-file` / DREGG_API_TOKEN_FILE (a file
//! holding it) or DREGG_API_TOKEN, else the node passphrase to unlock with, from
//! `--passphrase-fd N`, `--passphrase-file F` or DREGG_NODE_PASSPHRASE_FILE.
//! DREGG_NODE_PASSPHRASE still works and is deprecated: a variable in this
//! process's environment is readable from `/proc/<pid>/environ` by every
//! process of the same user (and root) for as long as the process lives, and
//! is inherited by every child. No secret is taken from argv. DREGG_PROFILE /
//! the profiles `ACTIVE` file (the SDK's own active-profile convention) when
//! `--profile` is not given.

use dregg_sdk::AgentCipherclerk;
use dregg_sdk::profiles;
use dregg_sdk_net::NodeHttpClient;
use dregg_sdk_net::client_sign::{
    Head, TURN_VALID_FOR_HEIGHTS, WitnessFacts, chat_fee, check_anchor_discloses, check_witness,
    decode_signed_turn, prepare_send,
};
use dregg_turn::action::Effect;
use dregg_turn::{ComputronCosts, Turn, TurnExecutor};

#[cfg(unix)]
#[path = "client_sign_daemon/mod.rs"]
mod signer_daemon;

type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;

fn err(msg: String) -> Box<dyn std::error::Error> {
    msg.into()
}

/// The node accepts at most 10,000 computrons in one funded faucet request.
const FAUCET_MAX_GRANT: u64 = 10_000;
/// One refill must cover a bounded burst inside the faucet's 60-second per-cell window.
const SEND_FUNDING_HORIZON: u64 = 6;
/// The exit status when this build's linked archive does not export the
/// verified ML-DSA sign or keygen core, so no turn can be signed or identity
/// created. Distinct from `1` (a refusal or UNKNOWN) and `2` (usage).
const EXIT_NO_VERIFIED_PQ_CORE: i32 = 3;

/// Parse a 32-byte cell id in the 64-character lowercase hex every dregg
/// surface spells cells with. A short, long, odd-length or non-hex value is a
/// hard error: a signer never guesses at the destination of value.
fn parse_cell_hex(what: &str, value: &str) -> Result<dregg_sdk::CellId> {
    let trimmed = value.trim();
    let bytes = hex::decode(trimmed).map_err(|e| {
        err(format!(
            "{what} must be 64 hex characters (a 32-byte cell id): {e}"
        ))
    })?;
    let id: [u8; 32] = bytes.as_slice().try_into().map_err(|_| {
        err(format!(
            "{what} must be 64 hex characters (a 32-byte cell id); got {} bytes",
            bytes.len()
        ))
    })?;
    Ok(dregg_sdk::CellId(id))
}

/// Parse a 32-byte hash in 64 hex characters.
fn parse_hash_hex(what: &str, value: &str) -> Result<[u8; 32]> {
    let bytes = hex::decode(value.trim())
        .map_err(|e| err(format!("{what} must be 64 hex characters: {e}")))?;
    bytes.as_slice().try_into().map_err(|_| {
        err(format!(
            "{what} must be 64 hex characters; got {} bytes",
            bytes.len()
        ))
    })
}

/// Resolve a transfer's destination against the signer's own cell, returning
/// the canonical lowercase hex.
///
/// BOTH REFUSALS HERE ARE USABILITY REFUSALS, NOT THE AUTHORIZATION STORY, and
/// reading them as authorization would be a mistake. The authority to move
/// value OUT of the source is decided at its owning layer: the executor
/// requires `Send` on the action target for an `Effect::Transfer` whose `from`
/// is that target, and it requires the destination's `Receive` not to be
/// `AuthRequired::Impossible`. The client presents a signature and the executor
/// decides. What this function refuses is a caller mistake the executor would
/// happily commit: a transfer to the signer's OWN cell moves nothing and still
/// burns the fee.
fn resolve_destination(to: &str, own_cell_hex: &str, profile: &str) -> Result<String> {
    let dest = hex::encode(parse_cell_hex("--to", to)?.as_bytes());
    if dest.eq_ignore_ascii_case(own_cell_hex) {
        return Err(err(format!(
            "--to {dest} is profile '{profile}'s own cell: a self-transfer moves \
             nothing and still burns the turn fee"
        )));
    }
    Ok(dest)
}

/// Build the single-action TRANSFER turn: `Effect::Transfer { from, to, amount }`
/// on an action whose target IS `from`, hybrid-signed by the source's own key.
///
/// `Turn::hash` binds this effect: the effect's `from`, `to` and `amount` are
/// absorbed by `Effect::hash`, which the action hash absorbs, which the call
/// forest hash absorbs, which `dregg-turn-v3` absorbs alongside the agent, the
/// nonce and the fee. That chain is why a receipt matching this exact turn hash
/// is a statement about THIS transfer's recipient and amount, and not merely
/// about some turn of ours that committed.
fn build_transfer_turn(
    clerk: &AgentCipherclerk,
    from: dregg_sdk::CellId,
    to: dregg_sdk::CellId,
    amount: u64,
    federation_id: &[u8; 32],
    nonce: u64,
    valid_until: i64,
) -> Turn {
    let effect = Effect::Transfer { from, to, amount };
    let action = clerk.sign_action_hybrid(
        dregg_sdk::raw::unsigned_action_named(from, "transfer", vec![effect]),
        federation_id,
        nonce,
    );
    let mut turn = clerk.make_turn_with_actions(vec![action]);
    turn.agent = from;
    turn.nonce = nonce;
    turn.memo = None;
    turn.valid_until = Some(valid_until);
    turn
}

/// The cost model the CLIENT estimates its declared `turn.fee` against: the
/// node's own, read from `/status` (`coordination_fee_exempt`,
/// `coordination_exempt_ceiling`).
///
/// `send` builds a single-action `EmitEvent` on the signer's own cell
/// ([`build_chat_turn`]), which is dregg's COORDINATION class
/// ([`Turn::is_coordination`]). On a node that admits the class,
/// [`TurnExecutor::estimate_cost`] returns 0 for it (within the ceiling) and
/// the client declares `fee = 0`; on a node that does not, the same estimate is
/// the full computron cost. The client asks the node which it is instead of
/// reading a switch of its own, so the two cannot disagree: an unreadable
/// answer is an error, never a guess.
async fn fee_cost_model(node: &NodeHttpClient) -> Result<ComputronCosts> {
    let class = node
        .fetch_coordination_class()
        .await
        .map_err(|e| err(format!("read the node's coordination class: {e}")))?;
    Ok(class.cost_model())
}

/// The two finality words `ReceiptInfo` can carry, lowercased. `Final` is a
/// BFT quorum; `Tentative`
/// is one node in solo mode, safe only under a no-Byzantine assumption and
/// awaiting quorum validation on rejoin. A genesis-less single-operator devnet
/// downgrades EVERY committed receipt to `Tentative`, which is why accepting it
/// has to be the caller's explicit decision rather than this tool's default.
const FINALITY_FINAL: &str = "final";
const FINALITY_TENTATIVE: &str = "tentative";

/// What the node's own receipt chain says about EXACTLY ONE turn hash.
///
/// The distinction this type exists to keep is the one a consumer cannot make
/// for itself: a hash is not a commitment. The client-signed ingress returns a
/// `turn_hash` on REFUSAL as well as on success, and `accepted` is the node
/// saying it took the turn, not that the turn moved anything. Only a receipt
/// on the chain is the node's statement that the transfer committed, because
/// only a commit appends one.
#[derive(Debug, PartialEq, Eq)]
enum Commitment {
    /// A receipt for exactly this turn hash, at a finality the caller accepts.
    Committed {
        receipt_hash: String,
        chain_index: u64,
        finality: String,
    },
    /// No receipt for this hash yet. NOT a refusal — the turn may still commit.
    Pending,
    /// A receipt exists but its finality is below what the caller accepts.
    /// Also not a refusal: finality can rise.
    BelowFinality { finality: String },
    /// The node answered in a shape this reader cannot read. Never a
    /// commitment, and never a refusal either — it is UNKNOWN, and the caller
    /// is owed the reason rather than a verdict built on a guess.
    Unreadable(String),
}

/// Is a verified ML-DSA core the PRODUCER for this process, for both the
/// operations a transfer performs?
///
/// INSTALL IS ONCE PER PROCESS, so the SECOND call and every one after it
/// answers `AlreadyInstalled` — which the outcome's own documentation calls
/// healthy: "a core was already installed this process, crate still out of
/// TCB". Treating only `Installed` as healthy therefore meant that on a good
/// archive the FIRST arm ran and every later one silently skipped, reporting a
/// missing export that was not missing. At most one composed control could
/// ever execute, and a probe running first could skip them all.
///
/// Only `ExportAbsent` is unhealthy, and it is the one state that makes
/// signing abort.
fn cores_are_healthy(
    sign: dregg_sdk::MlDsaSignCoreRealInstall,
    keygen: dregg_sdk::MlDsaKeygenCoreRealInstall,
) -> bool {
    use dregg_sdk::{MlDsaKeygenCoreRealInstall as K, MlDsaSignCoreRealInstall as S};
    matches!(sign, S::Installed | S::AlreadyInstalled)
        && matches!(keygen, K::Installed | K::AlreadyInstalled)
}

/// Which verb's turn went out, for the one thing a blind resubmission repeats.
#[derive(Clone, Copy, Debug)]
enum Submitted {
    /// A transfer: a resubmission moves `amount` a second time.
    Transfer { amount: u64 },
    /// A send: it moves no value, but a resubmission posts the event again and
    /// pays its fee again.
    Send,
    /// Prepared bytes. Posting THE SAME bytes again is safe: they bind one
    /// nonce and one receipt head, so they commit at most once. What repeats
    /// the event is preparing it again.
    Prepared,
}

impl Submitted {
    fn word(self) -> &'static str {
        match self {
            Submitted::Transfer { .. } => "transfer",
            Submitted::Send => "send",
            Submitted::Prepared => "prepared turn",
        }
    }

    fn repeat(self) -> String {
        match self {
            Submitted::Transfer { amount } => format!("a second transfer moves {amount} again"),
            Submitted::Send => {
                "a second send posts the event again and pays its fee again".to_string()
            }
            Submitted::Prepared => {
                "a second prepare signs a new turn that posts the event again".to_string()
            }
        }
    }
}

/// EVERY EXIT AFTER THE SUBMISSION MAY HAVE REACHED THE NODE, in one shape,
/// for both verbs.
///
/// A nonzero exit is not proof of refusal. Once the POST has left this
/// process, an HTTP status, a body this reader cannot parse, a missing or
/// unbindable hash, a dropped connection, a failed receipt query and a
/// confirmation timeout all say the same thing: UNKNOWN. A caller that reads
/// any of them as a refusal resubmits, and a resubmission repeats the turn: a
/// transfer moves the amount a second time, a send pays a second fee.
///
/// A refusal DECIDED BEFORE THE SUBMISSION — bad flags, a self-transfer, a
/// source that cannot fund the turn — stays an ordinary error, because nothing
/// was attempted and there is nothing to be uncertain about.
fn unknown_after_submit(
    what: String,
    submitted: Submitted,
    confirm_url: &str,
) -> Box<dyn std::error::Error> {
    if let Submitted::Prepared = submitted {
        return err(format!(
            "{what}. This is UNKNOWN, not a refusal: the prepared turn may have committed. \
             Do NOT prepare it again — {}. Running `submit` again with the SAME prepared \
             file is safe: those bytes commit at most once, and `submit` reads the receipt \
             before it posts. Or re-read the node with `curl '{confirm_url}'`.",
            submitted.repeat()
        ));
    }
    err(format!(
        "{what}. This is UNKNOWN, not a refusal: the {} may have committed. \
         Do NOT resubmit — {}. Re-read the node with `curl '{confirm_url}'` and \
         decide from that.",
        submitted.word(),
        submitted.repeat()
    ))
}

/// What the node decided about bytes this process posted.
enum Posted {
    /// The node took this exact turn. Admission, never commitment.
    Took,
    /// The node executed this exact turn and refused it, with its reason.
    Refused(String),
}

/// POST signed-turn bytes to `/turns/submit` and bind the answer to
/// `turn_hash`, the hash THIS process computed from those bytes. The one
/// place any verb posts a turn.
///
/// `Ok` is a decided answer that names this turn. Every other outcome after
/// the bytes left is `unknown_after_submit`, except a 401/403 to a request
/// that carried no bearer, which is a definite non-admission.
async fn post_signed(
    http: &reqwest::Client,
    node_url: &str,
    bearer: &Option<String>,
    bytes: Vec<u8>,
    turn_hash: &str,
    submitted: Submitted,
    confirm_url: &str,
) -> Result<Posted> {
    let mut submit = http
        .post(format!("{node_url}/turns/submit"))
        .header("Content-Type", "application/octet-stream");
    if let Some(bearer) = bearer {
        submit = submit.header("Authorization", format!("Bearer {bearer}"));
    }
    // The bytes may have arrived and the ANSWER been lost. Ambiguous.
    let resp = submit.body(bytes).send().await.map_err(|e| {
        unknown_after_submit(format!("POST /turns/submit: {e}"), submitted, confirm_url)
    })?;
    let status = resp.status();
    if refused_for_want_of_bearer(bearer, status) {
        return Err(err(format!(
            "{NO_BEARER} (/turns/submit returned {status})"
        )));
    }
    if !status.is_success() {
        return Err(unknown_after_submit(
            format!("/turns/submit returned {status}"),
            submitted,
            confirm_url,
        ));
    }
    let verdict: serde_json::Value = resp.json().await.map_err(|e| {
        unknown_after_submit(
            format!("cannot parse the submit response: {e}"),
            submitted,
            confirm_url,
        )
    })?;
    // THE LOCAL HASH IS WHAT THE RESPONSE IS CHECKED AGAINST, never the other
    // way round. This is the only place a submit answer is read.
    match bind_admission(submitted.word(), turn_hash, &verdict) {
        Admission::Took => Ok(Posted::Took),
        Admission::Refused(why) => Ok(Posted::Refused(why)),
        Admission::Unknown(why) => Err(unknown_after_submit(why, submitted, confirm_url)),
    }
}

/// Poll the exact-hash receipt query until the receipt for `turn_hash` is on
/// the chain, for 30 seconds. Finality is reported, not decided: a solo-mode
/// node marks every committed receipt tentative, and an EmitEvent moves no
/// balance.
async fn await_receipt(
    http: &reqwest::Client,
    confirm_url: &str,
    turn_hash: &str,
    submitted: Submitted,
) -> Result<serde_json::Value> {
    for _ in 0..120 {
        let receipts = get_json(http, confirm_url)
            .await
            .map_err(|e| unknown_after_submit(format!("{e}"), submitted, confirm_url))?;
        let found = exact_receipt(turn_hash, &receipts).map_err(|why| {
            unknown_after_submit(
                format!("cannot tell whether turn {turn_hash} was receipted: {why}"),
                submitted,
                confirm_url,
            )
        })?;
        if let Some(row) = found {
            return Ok(row.clone());
        }
        tokio::time::sleep(std::time::Duration::from_millis(250)).await;
    }
    Err(unknown_after_submit(
        format!("turn {turn_hash} was admitted but not receipted within 30s"),
        submitted,
        confirm_url,
    ))
}

/// `valid_until` for a turn signed now: the node's `latest_height` plus
/// [`TURN_VALID_FOR_HEIGHTS`], read from `/status` just before signing, through the one
/// stamping helper `dregg_turn::valid_until_at`. (64, not
/// `DEFAULT_TURN_VALIDITY_HORIZON_BLOCKS`: this tool wants a short resend window.)
async fn turn_deadline(node: &NodeHttpClient) -> Result<i64> {
    let height = node.fetch_latest_height().await.map_err(|e| {
        err(format!(
            "read the node's latest height for the turn deadline: {e}"
        ))
    })?;
    Ok(dregg_turn::valid_until_at(height, TURN_VALID_FOR_HEIGHTS))
}

/// What a submit response says about the turn THIS process signed.
#[derive(Debug, PartialEq, Eq)]
enum Admission {
    /// The node took this exact turn. Admission, never commitment.
    Took,
    /// The node executed it and rejected it. Nothing moved, nothing to re-read.
    Refused(String),
    /// Anything else. The bytes may have been applied and this process cannot
    /// say, so it is UNKNOWN and the caller must not resubmit on it.
    Unknown(String),
}

/// Bind a submit response to the LOCALLY COMPUTED hash of the turn this
/// process signed.
///
/// THE WANTED HASH IS AN INPUT, and that is the whole point of this function
/// existing. Taking the hash from the RESPONSE and then confirming a receipt
/// for it produces a WRONG-OPERATION SUCCESS: a faulty or hostile node names
/// some other turn, that turn has a perfectly valid receipt, and the client
/// prints it beside THIS transfer's recipient and amount. A value mover must
/// never do that, so identity comes from the bytes it signed and the response
/// is only ever checked AGAINST it.
///
/// `submitted` NAMES WHAT THIS CALLER SIGNED, because both verbs share this
/// function and a reason that calls a send a "transfer" tells the operator
/// about an operation that did not happen. The word is the caller's and never
/// this function's to assume.
fn bind_admission(submitted: &str, local_hash: &str, verdict: &serde_json::Value) -> Admission {
    // IDENTITY IS ESTABLISHED BEFORE THE ANSWER IS TRUSTED, AND THAT ORDER IS
    // THE WHOLE POINT — IN BOTH DIRECTIONS. Deciding the refusal first made a
    // reply carrying NO hash, or SOMEONE ELSE'S, an ordinary decided refusal:
    // the caller was told nothing moved, on the strength of an answer that
    // never named this turn. The node's own reject path fills `turn_hash`
    // before it decides, so a refusal that does name this turn is real
    // evidence about it and a hashless or foreign one is not that evidence.
    match verdict.get("turn_hash").and_then(|h| h.as_str()) {
        Some(reported) if reported.eq_ignore_ascii_case(local_hash) => {}
        Some(reported) => {
            return Admission::Unknown(format!(
                "the node answered about turn {reported}, which is not the \
                 {submitted} this process signed ({local_hash})"
            ));
        }
        None => {
            return Admission::Unknown(format!(
                "the submit response carries no turn_hash, so it cannot be \
                 bound to the {submitted} this process signed"
            ));
        }
    }
    match verdict.get("accepted").and_then(|a| a.as_bool()) {
        // The node took THIS turn. Admission, never commitment.
        Some(true) => Admission::Took,
        // The node executed THIS turn, rejected it, and appended no receipt,
        // so nothing moved and there is nothing for a caller to re-read.
        Some(false) => Admission::Refused(
            verdict
                .get("error")
                .and_then(|e| e.as_str())
                .unwrap_or("no reason given")
                .to_string(),
        ),
        _ => {
            Admission::Unknown("the submit response says neither accepted nor refused".to_string())
        }
    }
}

fn json_kind(v: &serde_json::Value) -> &'static str {
    match v {
        serde_json::Value::Null => "null",
        serde_json::Value::Bool(_) => "a boolean",
        serde_json::Value::Number(_) => "a number",
        serde_json::Value::String(_) => "a string",
        serde_json::Value::Array(_) => "an array",
        serde_json::Value::Object(_) => "an object",
    }
}

fn is_hash_hex(value: &str) -> bool {
    value.len() == 64 && value.bytes().all(|b| b.is_ascii_hexdigit())
}

/// Read the node's EXACT-turn-hash receipt query into a [`Commitment`].
///
/// `body` is the answer to `GET /api/starbridge/receipts?turn_hash=<hex>`,
/// which filters the WHOLE receipt chain by exact turn hash. That is the
/// instrument this reader wants and `GET /api/receipts` is not: the latter
/// serves only the newest 50 receipts, so on a busy node a committed turn falls
/// out of the window and a reader scanning it concludes "not receipted" about a
/// transfer that DID move the money — the one wrong answer that invites a
/// double spend.
///
/// EVERY FIELD READ HERE IS ONE WHOSE VALUE IS THE ANSWER, so a field the node
/// SENT in a shape this reader cannot read makes the answer UNREADABLE rather
/// than absent. There is no next source to fall through to: this is the single
/// authoritative statement about whether the transfer committed, and treating a
/// malformed one as "not yet" would turn a broken answer into a silent Pending
/// that eventually times out as UNKNOWN with the wrong reason attached.
/// THE EXACT-HASH LOOKUP, shared by every verb that has to know whether ITS
/// OWN turn reached the chain: `Ok(Some(row))` is the node's receipt for this
/// exact turn, `Ok(None)` is "not yet" and is never a refusal, and `Err` is a
/// shape this reader cannot read, which is UNKNOWN in both directions.
fn exact_receipt<'a>(
    want_turn_hash: &str,
    body: &'a serde_json::Value,
) -> std::result::Result<Option<&'a serde_json::Value>, String> {
    let Some(rows) = body.as_array() else {
        return Err(format!(
            "the exact-hash receipt query answered with {} instead of an array",
            json_kind(body)
        ));
    };
    if rows.is_empty() {
        return Ok(None);
    }
    if rows.len() > 1 {
        // A turn hash binds the agent and the nonce, so the chain cannot hold
        // two receipts for one hash. More than one row means the filter is not
        // the exact-match filter this reader assumes, and every conclusion
        // below it would be drawn from a row picked arbitrarily.
        return Err(format!(
            "the exact-hash receipt query answered with {} rows for one turn hash",
            rows.len()
        ));
    }
    let row = &rows[0];
    let Some(got_hash) = row.get("turn_hash").and_then(|v| v.as_str()) else {
        return Err(
            "the receipt row carries no string turn_hash, so it cannot be bound to this turn"
                .to_string(),
        );
    };
    if !got_hash.eq_ignore_ascii_case(want_turn_hash) {
        return Err(format!(
            "the exact-hash receipt query for {want_turn_hash} answered with turn {got_hash}"
        ));
    }
    Ok(Some(row))
}

fn classify_commitment(
    want_turn_hash: &str,
    body: &serde_json::Value,
    accept_tentative: bool,
) -> Commitment {
    let row = match exact_receipt(want_turn_hash, body) {
        Err(why) => return Commitment::Unreadable(why),
        Ok(None) => return Commitment::Pending,
        Ok(Some(row)) => row,
    };

    let Some(raw_finality) = row.get("finality").and_then(|v| v.as_str()) else {
        return Commitment::Unreadable(
            "the receipt row carries no string finality, so how final this transfer is is unknown"
                .to_string(),
        );
    };
    let finality = raw_finality.trim().to_ascii_lowercase();
    match finality.as_str() {
        FINALITY_FINAL => {}
        FINALITY_TENTATIVE if accept_tentative => {}
        FINALITY_TENTATIVE => return Commitment::BelowFinality { finality },
        other => {
            // A finality word this reader does not know is UNKNOWN in both
            // directions. Accepting it would let a future weaker level pass as
            // commitment; refusing it would report a stronger one as a failure.
            return Commitment::Unreadable(format!(
                "the receipt row reports finality '{other}', which this reader does not know: \
                 it is neither accepted nor refused"
            ));
        }
    }

    let Some(receipt_hash) = row.get("receipt_hash").and_then(|v| v.as_str()) else {
        return Commitment::Unreadable(
            "the receipt row carries no string receipt_hash".to_string(),
        );
    };
    if !is_hash_hex(receipt_hash) {
        return Commitment::Unreadable(format!(
            "the receipt row's receipt_hash '{receipt_hash}' is not 64 hex characters"
        ));
    }
    let Some(chain_index) = row.get("chain_index").and_then(|v| v.as_u64()) else {
        return Commitment::Unreadable(
            "the receipt row carries no unsigned chain_index".to_string(),
        );
    };

    Commitment::Committed {
        receipt_hash: receipt_hash.to_ascii_lowercase(),
        chain_index,
        finality,
    }
}

fn env(name: &str) -> Option<String> {
    std::env::var(name).ok().filter(|v| !v.is_empty())
}

fn node_url_default() -> String {
    env("DREGG_NODE_URL").unwrap_or_else(|| "http://127.0.0.1:8899".to_string())
}

async fn get_json(http: &reqwest::Client, url: &str) -> Result<serde_json::Value> {
    let resp = http
        .get(url)
        .send()
        .await
        .map_err(|e| err(format!("GET {url}: {e}")))?;
    let status = resp.status();
    if !status.is_success() {
        return Err(err(format!("GET {url} returned {status}")));
    }
    resp.json()
        .await
        .map_err(|e| err(format!("parse {url}: {e}")))
}

/// Read a bearer from `path`: the file's contents, trimmed. An unreadable or
/// empty file is an error, never a fall-through to another source.
fn read_token_file(path: &str) -> Result<String> {
    let raw = std::fs::read_to_string(path)
        .map_err(|e| err(format!("read the bearer token file {path}: {e}")))?;
    let token = raw.trim();
    if token.is_empty() {
        return Err(err(format!("the bearer token file {path} is empty")));
    }
    Ok(token.to_string())
}

/// What a send or transfer says when the node wants a bearer this process was
/// not given: the remedy the old refusal named before it ever reached the node.
const NO_BEARER: &str = "the node's /turns/submit is bearer-protected: pass --token-file, or set \
     DREGG_API_TOKEN_FILE or DREGG_API_TOKEN, or give the node passphrase to unlock with \
     (--passphrase-fd, --passphrase-file or DREGG_NODE_PASSPHRASE_FILE)";

/// Where this run may take its bearer, or the passphrase that unlocks one,
/// from the command line. None of these is the secret itself.
#[derive(Clone, Copy, Debug, Default)]
struct BearerFlags<'a> {
    /// `--token-file`: a file holding the bearer.
    token_file: Option<&'a str>,
    /// `--passphrase-fd`: an open descriptor the passphrase is read from.
    passphrase_fd: Option<u32>,
    /// `--passphrase-file`: a file holding the passphrase.
    passphrase_file: Option<&'a str>,
}

/// A passphrase as read: one trailing newline removed, nothing else. Inner
/// and leading whitespace are part of a passphrase. Empty is an error, never a
/// fall-through to another source.
fn passphrase_from(what: &str, raw: Vec<u8>) -> Result<zeroize::Zeroizing<String>> {
    let mut text = zeroize::Zeroizing::new(
        String::from_utf8(raw)
            .map_err(|_| err(format!("the passphrase read from {what} is not UTF-8")))?,
    );
    if text.ends_with('\n') {
        text.pop();
        if text.ends_with('\r') {
            text.pop();
        }
    }
    if text.is_empty() {
        return Err(err(format!("the passphrase read from {what} is empty")));
    }
    Ok(text)
}

/// Read the passphrase from an inherited descriptor, to end of file, once.
///
/// The parent opens a pipe (or a file), passes its number, writes the
/// passphrase and closes its end. Nothing about the secret is in this
/// process's argv or environment. Read through `/dev/fd/N`, which Linux and
/// macOS both provide, so this needs no `unsafe` descriptor adoption.
fn read_passphrase_fd(fd: u32) -> Result<zeroize::Zeroizing<String>> {
    let what = format!("descriptor {fd}");
    let raw = std::fs::read(format!("/dev/fd/{fd}"))
        .map_err(|e| err(format!("read the passphrase from {what}: {e}")))?;
    passphrase_from(&what, raw)
}

fn read_passphrase_file(path: &str) -> Result<zeroize::Zeroizing<String>> {
    let raw =
        std::fs::read(path).map_err(|e| err(format!("read the passphrase file {path}: {e}")))?;
    passphrase_from(&format!("the file {path}"), raw)
}

/// The node passphrase, from the first source that is configured:
/// `--passphrase-fd`, `--passphrase-file`, `DREGG_NODE_PASSPHRASE_FILE`, then
/// the deprecated `DREGG_NODE_PASSPHRASE`. A configured source that cannot be
/// read is an error; it never falls through to the next.
fn node_passphrase(flags: BearerFlags<'_>) -> Result<Option<zeroize::Zeroizing<String>>> {
    if let Some(fd) = flags.passphrase_fd {
        return read_passphrase_fd(fd).map(Some);
    }
    if let Some(path) = flags.passphrase_file {
        return read_passphrase_file(path).map(Some);
    }
    if let Some(path) = env("DREGG_NODE_PASSPHRASE_FILE") {
        return read_passphrase_file(&path).map(Some);
    }
    if let Some(passphrase) = env("DREGG_NODE_PASSPHRASE") {
        eprintln!("[client-sign] warning: {PASSPHRASE_ENV_DEPRECATED}");
        return Ok(Some(zeroize::Zeroizing::new(passphrase)));
    }
    Ok(None)
}

/// The deprecation `--help` and the runtime warning both carry.
const PASSPHRASE_ENV_DEPRECATED: &str = "DREGG_NODE_PASSPHRASE is deprecated: the environment \
     of this process is readable in /proc/<pid>/environ by the same user and root, and is \
     inherited by children. Use --passphrase-fd N, --passphrase-file F or \
     DREGG_NODE_PASSPHRASE_FILE";

/// The bearer for the node's protected write surface. No secret comes from
/// argv, where `ps`, `/proc/*/cmdline` and shell history would show it.
///
/// Flags win over the environment. In order: the file named by `--token-file`;
/// an unlock with the passphrase from `--passphrase-fd` or `--passphrase-file`;
/// the file named by `DREGG_API_TOKEN_FILE`; `DREGG_API_TOKEN`; an unlock with
/// the passphrase from `DREGG_NODE_PASSPHRASE_FILE` or, deprecated,
/// `DREGG_NODE_PASSPHRASE`. `--token-file` together with a passphrase flag is
/// refused: the caller named two different credentials.
///
/// The unlock is `POST /api/cipherclerk/unlock` (never a blind `.json()`: the
/// node's rate-limited 429 carries an empty body).
///
/// With no source set there is no bearer, and the submit goes without one: a
/// node with no passphrase admits a loopback caller unauthenticated
/// (`--dev-unlock`, `require_auth`'s no-bearer branch), and a locked node answers
/// 401/403, which the caller turns into [`NO_BEARER`]. Demanding a bearer
/// before asking made the node's own documented dev-unlock flow unusable from
/// this client.
async fn ensure_token(
    http: &reqwest::Client,
    node_url: &str,
    flags: BearerFlags<'_>,
) -> Result<Option<String>> {
    let passphrase_flag = flags.passphrase_fd.is_some() || flags.passphrase_file.is_some();
    if flags.passphrase_fd.is_some() && flags.passphrase_file.is_some() {
        return Err(err(
            "give --passphrase-fd or --passphrase-file, not both".to_string()
        ));
    }
    if flags.token_file.is_some() && passphrase_flag {
        return Err(err(
            "give --token-file or a passphrase flag, not both: they are different credentials"
                .to_string(),
        ));
    }
    if let Some(path) = flags.token_file {
        return read_token_file(path).map(Some);
    }
    if !passphrase_flag {
        if let Some(path) = env("DREGG_API_TOKEN_FILE") {
            return read_token_file(&path).map(Some);
        }
        if let Some(t) = env("DREGG_API_TOKEN") {
            return Ok(Some(t));
        }
    }
    let Some(passphrase) = node_passphrase(flags)? else {
        return Ok(None);
    };
    let raw = http
        .post(format!("{node_url}/api/cipherclerk/unlock"))
        .json(&serde_json::json!({ "passphrase": passphrase.as_str() }))
        .send()
        .await
        .map_err(|e| err(format!("POST /api/cipherclerk/unlock: {e}")))?;
    let status = raw.status();
    let body = raw
        .text()
        .await
        .map_err(|e| err(format!("read unlock response: {e}")))?;
    if !status.is_success() {
        return Err(err(format!("unlock returned {status}: {body}")));
    }
    let resp: serde_json::Value = serde_json::from_str(&body)
        .map_err(|e| err(format!("parse unlock response (HTTP {status}): {e}")))?;
    resp.get("bearer_token")
        .and_then(|t| t.as_str())
        .map(|t| Some(String::from(t)))
        .ok_or_else(|| err(format!("unlock returned no bearer_token: {resp}")))
}

/// A submit answered 401/403 to a request that carried no bearer: definitely
/// not admitted, and the remedy is to supply one.
fn refused_for_want_of_bearer(bearer: &Option<String>, status: reqwest::StatusCode) -> bool {
    bearer.is_none()
        && (status == reqwest::StatusCode::UNAUTHORIZED || status == reqwest::StatusCode::FORBIDDEN)
}

#[derive(Debug)]
struct FundingOutcome {
    /// The cell was absent and this call's faucet request created it.
    materialized: bool,
    topped_up: bool,
    joined_in_flight: bool,
    balance: u64,
}

fn observed_balance(cell: &serde_json::Value) -> Result<Option<u64>> {
    if cell.get("found").and_then(|f| f.as_bool()) != Some(true) {
        return Ok(None);
    }
    let balance = cell
        .get("balance")
        .and_then(|b| b.as_i64())
        .ok_or_else(|| err(format!("cell response has no signed balance: {cell}")))?;
    if balance < 0 {
        return Err(err(format!(
            "agent cell has negative balance {balance}; refusing to hide an issuer-well state"
        )));
    }
    Ok(Some(balance as u64))
}

/// Return whether the cell is absent (so the faucet request below must
/// materialize it) and how many computrons are required to make it spendable. `minimum_balance` is the next turn's actual fee; only a
/// balance below that threshold opens the faucet. When it does, replenish to
/// `target_balance` so rapid subsequent sends do not hit the 1/min faucet limit.
fn funding_shortfall(
    cell: &serde_json::Value,
    minimum_balance: u64,
    target_balance: u64,
) -> Result<(bool, u64)> {
    if target_balance < minimum_balance {
        return Err(err(format!(
            "funding target {target_balance} is below required minimum {minimum_balance}"
        )));
    }
    match observed_balance(cell)? {
        Some(balance) if balance >= minimum_balance => Ok((false, 0)),
        Some(balance) => Ok((false, target_balance.saturating_sub(balance))),
        None => Ok((true, target_balance)),
    }
}

async fn wait_for_balance(
    http: &reqwest::Client,
    cell_url: &str,
    target_balance: u64,
) -> Result<Option<u64>> {
    for _ in 0..40 {
        let current = get_json(http, cell_url).await?;
        if let Some(balance) = observed_balance(&current)?
            && balance >= target_balance
        {
            return Ok(Some(balance));
        }
        tokio::time::sleep(std::time::Duration::from_millis(250)).await;
    }
    Ok(None)
}

/// The `POST /api/faucet` body. It never carries `public_key`.
///
/// Without it the node leaves a zero-pk stub in the default asset, and this
/// signer's first hybrid turn claims it with the envelope's own identity. A
/// funded grant lands as a stub either way. Measured on both node lines: an
/// init-minted node and a genesis-less solo node from before the claim
/// existed each commit a stub's first send.
///
/// With `public_key`, a solo node's zero-amount arm mints a hosted cell bound
/// to the Ed25519 key and carrying no ML-DSA anchor. A node built from this
/// tree anchors it on the first hybrid turn (`claimed_actor_cell`, #91; node
/// test `either_zero_amount_faucet_shape_takes_a_fee_zero_first_turn`), but a
/// node built before that fix refuses it as not enrolled forever, so the stub
/// is the shape to ask for.
fn faucet_request(cell_hex: &str, amount: u64) -> serde_json::Value {
    serde_json::json!({ "recipient": cell_hex, "amount": amount })
}

/// Ensure the profile's canonical cell exists and is spendable at
/// `minimum_balance`. An existing depleted cell is not "done": request enough
/// from the owner faucet to reach `target_balance`, require a committed faucet
/// turn for a positive top-up, then poll until the authoritative balance rises.
/// A rate-limit refusal can mean another owner already submitted the identical
/// full-mode grant; in that case join the in-flight authority by polling rather
/// than issuing a duplicate or failing before finalization lands.
async fn ensure_cell(
    http: &reqwest::Client,
    node_url: &str,
    cell_hex: &str,
    minimum_balance: u64,
    target_balance: u64,
) -> Result<FundingOutcome> {
    let cell_url = format!("{node_url}/api/cell/{cell_hex}");
    let initial = get_json(http, &cell_url).await?;
    let (needs_materializing, shortfall) =
        funding_shortfall(&initial, minimum_balance, target_balance)?;
    if !needs_materializing && shortfall == 0 {
        return Ok(FundingOutcome {
            materialized: false,
            topped_up: false,
            joined_in_flight: false,
            balance: observed_balance(&initial)?.expect("existing cell has a balance"),
        });
    }

    let raw = http
        .post(format!("{node_url}/api/faucet"))
        .json(&faucet_request(cell_hex, shortfall))
        .send()
        .await
        .map_err(|e| err(format!("POST /api/faucet: {e}")))?;
    let status = raw.status();
    let body = raw
        .text()
        .await
        .map_err(|e| err(format!("read faucet response: {e}")))?;
    if !status.is_success() {
        return Err(err(format!("POST /api/faucet returned {status}: {body}")));
    }
    let resp: serde_json::Value = serde_json::from_str(&body)
        .map_err(|e| err(format!("parse faucet response (HTTP {status}): {e}")))?;
    if resp.get("success").and_then(|s| s.as_bool()) != Some(true) {
        let reason = resp
            .get("error")
            .and_then(|e| e.as_str())
            .unwrap_or_default();
        if shortfall > 0 && reason.starts_with("rate limited") {
            if let Some(balance) = wait_for_balance(http, &cell_url, target_balance).await? {
                eprintln!(
                    "[client-sign] joined an in-flight faucet grant; balance reached {balance}"
                );
                return Ok(FundingOutcome {
                    materialized: false,
                    topped_up: false,
                    joined_in_flight: true,
                    balance,
                });
            }
            return Err(err(format!(
                "faucet grant was already in flight but cell {cell_hex} did not reach {target_balance} computrons within 10s: {resp}"
            )));
        }
        return Err(err(format!("faucet refused funding: {resp}")));
    }
    if shortfall > 0 && resp.get("turn_hash").and_then(|h| h.as_str()).is_none() {
        return Err(err(format!(
            "faucet reported success for +{shortfall} computrons without a committed turn_hash: {resp}"
        )));
    }

    let action = if needs_materializing {
        "materialized"
    } else {
        "topped up"
    };
    eprintln!("[client-sign] faucet {action} cell (+{shortfall} computrons)");
    if let Some(balance) = wait_for_balance(http, &cell_url, target_balance).await? {
        return Ok(FundingOutcome {
            materialized: needs_materializing,
            topped_up: !needs_materializing && shortfall > 0,
            joined_in_flight: false,
            balance,
        });
    }
    Err(err(format!(
        "cell {cell_hex} did not reach the {target_balance}-computron funding target within 10s after faucet accept"
    )))
}

/// `--profile` flag → `DREGG_PROFILE` / `ACTIVE` (the SDK's own convention).
/// A SIGNER never guesses further: no profile configured is a hard error.
fn resolve_clerk(profile_flag: Option<&str>, create: bool) -> Result<(String, AgentCipherclerk)> {
    let name = match profile_flag {
        Some(p) => p.to_string(),
        None => profiles::active_name().ok_or_else(|| {
            err("no identity: pass --profile, or set DREGG_PROFILE / `dregg id use`".to_string())
        })?,
    };
    let exists = profiles::list()
        .map(|ps| ps.iter().any(|p| p.name == name))
        .unwrap_or(false);
    if !exists {
        if !create {
            return Err(err(format!(
                "profile '{name}' not found in {} — run `join` (or `dregg id create`) first",
                profiles::profiles_dir().display()
            )));
        }
        let info =
            profiles::create(&name).map_err(|e| err(format!("create profile '{name}': {e}")))?;
        eprintln!(
            "[client-sign] created identity '{name}' (pubkey {})",
            info.public_key_hex
        );
    }
    let clerk = profiles::load(&name).map_err(|e| err(format!("load profile '{name}': {e}")))?;
    Ok((name, clerk))
}

#[derive(Clone)]
struct Flags {
    node_url: String,
    profile: Option<String>,
    /// A file holding the bearer (`--token-file`). The bearer itself is never
    /// taken from argv.
    token_file: Option<String>,
    topic: String,
    to: Option<String>,
    fund: u64,
    amount: Option<u64>,
    accept_tentative: bool,
    /// `--payload-file`: the payload read from a file instead of argv.
    payload_file: Option<String>,
    /// `send --witness-out`: where the signed turn bytes are written.
    witness_out: Option<String>,
    /// `verify-anchor --witness`: the signed turn bytes to check.
    witness: Option<String>,
    /// `verify-anchor --turn-hash`: the hash the auditor already holds.
    turn_hash: Option<String>,
    /// `verify-anchor --committee`: a roster file the auditor trusts.
    committee: Option<String>,
    require_committee: bool,
    offline: bool,
    /// `prepare --head`: a head file, so prepare touches no network.
    head_file: Option<String>,
    /// `prepare --out`: where the signed turn bytes are written.
    out: Option<String>,
    /// `submit --prepared`: the signed turn bytes to post.
    prepared: Option<String>,
    /// `--passphrase-fd`: a descriptor the node passphrase is read from.
    passphrase_fd: Option<u32>,
    /// `--passphrase-file`: a file holding the node passphrase.
    passphrase_file: Option<String>,
    /// `sign-bytes` / `verify-bytes --domain`: the required domain tag.
    domain: Option<String>,
    /// `sign-bytes` / `verify-bytes --in`: the message file (stdin without it).
    input: Option<String>,
    /// `verify-bytes --sig`: the JSON `sign-bytes` printed.
    sig: Option<String>,
    /// `verify-bytes --public-key`: the Ed25519 key the verifier expects.
    public_key: Option<String>,
    /// `verify-bytes --ml-dsa-public-key`: the ML-DSA-65 key the verifier expects.
    ml_dsa_public_key: Option<String>,
    merkle_proof: Option<String>,
    socket: Option<String>,
    batch_window_ms: u64,
    max_batch: usize,
    expires: Option<u64>,
    agent: Option<String>,
    rest: Vec<String>,
}

impl Flags {
    fn bearer_flags(&self) -> BearerFlags<'_> {
        BearerFlags {
            token_file: self.token_file.as_deref(),
            passphrase_fd: self.passphrase_fd,
            passphrase_file: self.passphrase_file.as_deref(),
        }
    }

    fn defaults() -> Self {
        Flags {
            node_url: node_url_default(),
            profile: None,
            token_file: None,
            topic: "client-sign".to_string(),
            to: None,
            fund: 5000,
            amount: None,
            accept_tentative: false,
            payload_file: None,
            witness_out: None,
            witness: None,
            turn_hash: None,
            committee: None,
            require_committee: false,
            offline: false,
            head_file: None,
            out: None,
            prepared: None,
            passphrase_fd: None,
            passphrase_file: None,
            domain: None,
            input: None,
            sig: None,
            public_key: None,
            ml_dsa_public_key: None,
            merkle_proof: None,
            socket: None,
            batch_window_ms: 100,
            max_batch: 256,
            expires: None,
            agent: None,
            rest: Vec::new(),
        }
    }
}

/// The payload of a verb that carries one: the positional words joined by one
/// space, or the exact contents of `--payload-file`. Never both, never
/// neither. The payload is the turn memo, so it must be UTF-8.
fn payload_of(f: &Flags, verb: &str) -> Result<String> {
    match (&f.payload_file, f.rest.is_empty()) {
        (Some(_), false) => Err(err(format!(
            "{verb} takes the payload from --payload-file or from the command line, not both"
        ))),
        (Some(path), true) => std::fs::read_to_string(path)
            .map_err(|e| err(format!("read the payload file {path}: {e}"))),
        (None, false) => Ok(f.rest.join(" ")),
        (None, true) => Err(err(format!("{verb} requires a payload"))),
    }
}

/// A verb that takes no payload refuses stray words instead of ignoring them:
/// an unknown flag lands in the positionals, and a verb that silently dropped
/// it would run without the option the caller thought they gave.
fn no_positionals(f: &Flags, verb: &str) -> Result<()> {
    match f.rest.first() {
        None => Ok(()),
        Some(word) => Err(err(format!(
            "{verb} takes no positional argument; '{word}' is not one of its flags"
        ))),
    }
}

/// Write `bytes` to a file that must not exist yet. A witness or a prepared
/// turn is written once; overwriting one silently would let a retry replace
/// the bytes a caller already bound a hash to.
fn write_new_file(path: &str, bytes: &[u8]) -> Result<()> {
    use std::io::Write;
    let mut file = std::fs::OpenOptions::new()
        .write(true)
        .create_new(true)
        .open(path)
        .map_err(|e| err(format!("create {path} (it must not already exist): {e}")))?;
    file.write_all(bytes)
        .and_then(|()| file.sync_all())
        .map_err(|e| err(format!("write {path}: {e}")))
}

fn parse_flags(argv: Vec<String>) -> Result<Flags> {
    let mut f = Flags::defaults();
    let mut it = argv.into_iter();
    while let Some(flag) = it.next() {
        let mut val = |name: &str| {
            it.next()
                .ok_or_else(|| err(format!("{name} requires a value")))
        };
        match flag.as_str() {
            "--merkle-proof" => f.merkle_proof = Some(val("--merkle-proof")?),
            "--socket" => f.socket = Some(val("--socket")?),
            "--batch-window-ms" => f.batch_window_ms = val("--batch-window-ms")?.parse()?,
            "--max-batch" => f.max_batch = val("--max-batch")?.parse()?,
            "--agent" => f.agent = Some(val("--agent")?),
            "--expires" => f.expires = Some(val("--expires")?.parse()?),
            "--node-url" => f.node_url = val("--node-url")?,
            "--profile" => f.profile = Some(val("--profile")?),
            "--token-file" => f.token_file = Some(val("--token-file")?),
            // Refused rather than unknown: an unknown word joins `send`'s
            // payload, which would post the bearer on-chain. Its value is not
            // read, so it is not echoed.
            "--token" => {
                return Err(err(
                    "--token is not accepted: a bearer on argv is visible in ps and shell \
                     history. Use --token-file, DREGG_API_TOKEN_FILE or DREGG_API_TOKEN"
                        .to_string(),
                ));
            }
            // Refused for the reason `--token` is: a passphrase on argv is
            // visible in ps and history, and as an unknown word it would join
            // `send`'s payload and be posted on-chain.
            "--passphrase" => {
                return Err(err(
                    "--passphrase is not accepted: a passphrase on argv is visible in ps and \
                     shell history. Use --passphrase-fd N or --passphrase-file F"
                        .to_string(),
                ));
            }
            "--passphrase-fd" => {
                f.passphrase_fd = Some(val("--passphrase-fd")?.parse().map_err(|e| {
                    err(format!("--passphrase-fd must be a descriptor number: {e}"))
                })?)
            }
            "--passphrase-file" => f.passphrase_file = Some(val("--passphrase-file")?),
            "--topic" => f.topic = val("--topic")?,
            "--to" => f.to = Some(val("--to")?),
            "--fund" => {
                f.fund = val("--fund")?
                    .parse()
                    .map_err(|e| err(format!("--fund must be a u64: {e}")))?
            }
            "--amount" => {
                f.amount = Some(
                    val("--amount")?
                        .parse()
                        .map_err(|e| err(format!("--amount must be a u64: {e}")))?,
                )
            }
            "--accept-tentative" => f.accept_tentative = true,
            "--payload-file" => f.payload_file = Some(val("--payload-file")?),
            "--witness-out" => f.witness_out = Some(val("--witness-out")?),
            "--witness" => f.witness = Some(val("--witness")?),
            "--turn-hash" => f.turn_hash = Some(val("--turn-hash")?),
            "--committee" => f.committee = Some(val("--committee")?),
            "--require-committee" => f.require_committee = true,
            "--offline" => f.offline = true,
            "--head" => f.head_file = Some(val("--head")?),
            "--out" => f.out = Some(val("--out")?),
            "--prepared" => f.prepared = Some(val("--prepared")?),
            "--domain" => f.domain = Some(val("--domain")?),
            "--in" => f.input = Some(val("--in")?),
            "--sig" => f.sig = Some(val("--sig")?),
            "--public-key" => f.public_key = Some(val("--public-key")?),
            "--ml-dsa-public-key" => f.ml_dsa_public_key = Some(val("--ml-dsa-public-key")?),
            "--help" | "-h" => {
                eprintln!("{USAGE}");
                std::process::exit(0);
            }
            "--" => {
                f.rest.extend(it.by_ref());
                break;
            }
            // An unknown option is refused: as a payload word it would be
            // signed and posted on-chain, and `--token=VALUE` carries a secret.
            // Only the option's name is echoed, never what follows it.
            other if other.starts_with("--") => {
                let name: String = other
                    .chars()
                    .take_while(|c| c.is_ascii_lowercase() || *c == '-')
                    .collect();
                return Err(err(format!(
                    "unknown option {name}. An option's value is the next word; put -- before \
                     payload words that begin with --, or use --payload-file"
                )));
            }
            other => f.rest.push(other.to_string()),
        }
    }
    f.node_url = f.node_url.trim_end_matches('/').to_string();
    Ok(f)
}

const USAGE: &str = "dregg-client-sign: commit CLIENT-SIGNED turns to a dregg node as a named profile\n\n\
  join [--profile P] [--node-url U] [--fund N]\n\
       ensure the profile identity + a cell funded to at least N computrons\n\
  send [--profile P] [--node-url U] [--token-file F] [--fund N] [--topic S]\n\
       [--witness-out FILE] (PAYLOAD... | --payload-file FILE)\n\
       ensure at least N computrons, then commit ONE hybrid-signed EmitEvent; payload\n\
       rides in the signed turn (memo + event data words). --witness-out writes the\n\
       signed turn bytes (FILE must not exist): the witness verify-anchor checks.\n\
       An unknown --option is refused; every word after -- is payload\n\
  daemon --socket PATH --batch-window-ms N [--max-batch K] [--profile P] [--topic S]\n\
       accept JSON lines {id, topic, digest} (digest hex32); journal retries by id\n\
  mint-bearer --expires UNIX [--agent HEX | --profile P] [--topic S] [--token-file F]\n\
       mint an ingress-only macaroon using the full operator bearer\n\
  head [--profile P] [--node-url U]\n\
       print the head a send turn of this profile is built from (nonce, the node's\n\
       height, this agent's receipt head, federation id, fee class). GETs only\n\
  prepare --out FILE [--profile P] [--topic S] [--head FILE | --node-url U]\n\
       (PAYLOAD... | --payload-file FILE)\n\
       sign the send turn and write its SignedTurn bytes to FILE (which must not\n\
       exist), submitting nothing. Prints `turn_hash`. With --head FILE (the `head`\n\
       output) it uses no network and is a function of the profile, that head, the\n\
       topic and the payload. FILE is also the witness verify-anchor checks. Does\n\
       not fund the cell: on a node that charges for a send, `join --fund N` first\n\
  submit --prepared FILE [--turn-hash HEX] [--node-url U] [--token-file F]\n\
       post prepared bytes and wait for their receipt. Exit 0 only when a receipt\n\
       for exactly the file's turn hash is on the chain; a refusal names that hash.\n\
       Safe to run again with the same file: an already-receipted turn is reported\n\
       and not posted, and the same bytes commit at most once\n\
  verify-anchor --witness FILE [--merkle-proof FILE] [--topic S] [--turn-hash HEX] [--node-url U | --offline]\n\
       [--committee FILE] [--require-committee] (PAYLOAD... | --payload-file FILE)\n\
       check that a finalized turn anchored this topic and payload. The witness alone\n\
       binds them to a turn hash (`binds`); the node's receipt for that hash is the\n\
       node's word (`finalized: node-asserted`); a turn anchor verified against the\n\
       roster in --committee is the committee's (`finalized: committee-verified`).\n\
       --committee FILE is {\"federation_id\": hex, \"threshold\": n, \"ed25519\": [hex]}\n\
  keygen --profile NAME\n\
       create a profile with a fresh seed; print its public keys. Never replaces one\n\
  pubkey [--profile P]\n\
       print the profile's Ed25519 and ML-DSA-65 public keys and its cell\n\
  sign-bytes --domain TAG [--profile P] [--in FILE]\n\
       sign a message (FILE, or stdin) under a REQUIRED domain tag, Ed25519 and\n\
       ML-DSA-65, with the profile's identity keys. Prints the signature JSON. The\n\
       signed bytes are \"dregg-domain-sig-v1:\" + len(TAG) + TAG + BLAKE3(message),\n\
       never 32 bytes, so the result is not a turn signature and a turn signature\n\
       is not a result. TAG is 1..255 printable non-space ASCII bytes\n\
  verify-bytes --domain TAG --sig FILE --public-key HEX [--ml-dsa-public-key HEX]\n\
       [--in FILE]\n\
       check a sign-bytes signature over a message against the Ed25519 key the\n\
       caller expects. --ml-dsa-public-key pins the ML-DSA half too (`pq_key:\n\
       pinned`); without it that half is checked against the key in FILE (`carried`)\n\
  transfer --to CELL_HEX --amount N [--profile P] [--node-url U] [--token-file F]\n\
           [--fund N] [--accept-tentative]\n\
       move N computrons from the profile's own cell to another cell. Exit 0 only\n\
       when a receipt for EXACTLY this turn hash is on the node's chain; the\n\
       printed `committed` is true only then. A solo-mode devnet marks every\n\
       receipt `tentative`, so accepting that level needs --accept-tentative\n\n\
credentials for a bearer-protected node (send, transfer, submit), flags first:\n\
  --token-file F         a file holding the bearer\n\
  --passphrase-fd N      read the node passphrase from open descriptor N and unlock\n\
                         (e.g. `--passphrase-fd 3 3<secret-file`, or a pipe from the parent)\n\
  --passphrase-file F    read the node passphrase from F and unlock\n\
  then env: DREGG_API_TOKEN_FILE, DREGG_API_TOKEN, DREGG_NODE_PASSPHRASE_FILE.\n\
  DREGG_NODE_PASSPHRASE still works and is DEPRECATED: a process's environment is\n\
  readable in /proc/<pid>/environ by the same user and root, and children inherit it.\n\
env (flags win): DREGG_NODE_URL, DREGG_PROFILE (the SDK's active-profile convention).\n\
Every turn is valid until the node's latest_height + 64.";

async fn cmd_join(f: Flags) -> Result<()> {
    let http = reqwest::Client::new();
    let (name, clerk) = resolve_clerk(f.profile.as_deref(), true)?;
    let cell_hex = hex::encode(clerk.cell_id("default").as_bytes());
    let pk_hex = hex::encode(clerk.public_key().0);

    // COORDINATION-EXEMPT JOIN: when the node admits the coordination class
    // (`/status.coordination_fee_exempt`), materializing the cell requires the amount=0 path
    // (cell creation, free) and NEVER a faucet-funded grant. A faucet grant
    // bricks the nonce on devnet after ~1 successful call and drains the cell
    // on every failed retry — an exempt join that still routes through the
    // faucet is the whole reason every seat has been DEGRADED|join_failed
    // since the fleet reboot. The signer's own docs promised this class was
    // free four months before any deployment turned it on.
    //
    // Non-exempt join is unchanged: `--fund N` (default 5000) calls the faucet.
    // BOTH BOUNDS GO TO ZERO, not just the minimum. `ensure_cell` computes
    // `funding_shortfall(initial, minimum_balance, target_balance)` and only
    // returns early on `!needs_materializing && shortfall == 0`. An ABSENT cell
    // `needs_materializing`, so it always POSTs — with `amount: shortfall`, derived
    // from TARGET. Leaving target at `f.fund` therefore still requested a
    // FUNDED grant on the exact path an exempt join must never take: first
    // join, cell does not exist yet. Measured live 2026-07-28 — the exempt
    // banner printed and the very next line was
    // `faucet refused funding: ... Ed25519 (classical) signature half failed`.
    //
    // With both at 0 the shortfall is 0, so the POST carries amount=0: the
    // free materialization path, which returns success before any Transfer is
    // built and needs no faucet signature at all.
    let costs = fee_cost_model(&NodeHttpClient::new(&f.node_url)).await?;
    let (minimum_balance, target_balance) = if costs.coordination_exempt {
        eprintln!(
            "[client-sign] coordination-exempt join — materializing cell {cell_hex} (free, no faucet grant)"
        );
        (0u64, 0u64)
    } else {
        (f.fund, f.fund)
    };
    let funding = ensure_cell(
        &http,
        &f.node_url,
        &cell_hex,
        minimum_balance,
        target_balance,
    )
    .await?;
    println!(
        "{}",
        serde_json::json!({
            "joined": true,
            "node": f.node_url,
            "profile": name,
            "public_key": pk_hex,
            "cell": cell_hex,
            "materialized": funding.materialized,
            "topped_up": funding.topped_up,
            "joined_in_flight": funding.joined_in_flight,
            "balance": funding.balance,
        })
    );
    Ok(())
}

async fn cmd_send(f: Flags) -> Result<()> {
    let payload = payload_of(&f, "send")?;
    let http = reqwest::Client::new();
    let node = NodeHttpClient::new(&f.node_url);
    let (name, clerk) = resolve_clerk(f.profile.as_deref(), false)?;
    let cell = clerk.cell_id("default");
    let cell_hex = hex::encode(cell.as_bytes());

    // `send` has no destination: it always acts as the profile's own cell (the
    // node derives agent == the signer's cell). `--to` belongs to `transfer`,
    // and the flag parser is shared, so a `--to` here is a caller mistake.
    if f.to.is_some() {
        return Err(err(
            "send takes no --to: it always posts on the profile's own cell".to_string(),
        ));
    }

    // Materialize first without consuming the funded faucet bucket. The zero-
    // amount path is explicitly outside the per-cell 1/min limit, so a brand-new
    // profile can immediately receive the fee-sized positive top-up below.
    let presence = ensure_cell(&http, &f.node_url, &cell_hex, 0, 0).await?;

    // The fee depends on neither the nonce nor any signature byte (see
    // `chat_fee`), so it is sized here without signing. The one signed build
    // happens below, from the head fetched after funding.
    let costs = fee_cost_model(&node).await?;
    let fee = chat_fee(&clerk, costs, cell, &f.topic, &payload);

    // Funding is SEND correctness, not a one-time join convenience. One grant
    // reserves a bounded six-send burst inside the faucet's 60-second window;
    // cap the requested delta to the node's 10,000-computron per-request law.
    let desired = f.fund.max(fee.saturating_mul(SEND_FUNDING_HORIZON));
    let target = desired.min(presence.balance.saturating_add(FAUCET_MAX_GRANT));
    if target < fee {
        return Err(err(format!(
            "turn fee {} exceeds the current balance {} plus the faucet's {}-computron grant cap",
            fee, presence.balance, FAUCET_MAX_GRANT
        )));
    }
    let funding = ensure_cell(&http, &f.node_url, &cell_hex, fee, target).await?;

    // Funding can wait up to 10s and another same-profile sender can commit in
    // that window. The head (nonce, deadline height, this agent's own receipt
    // head) is read immediately before signing, because the signatures bind it.
    // From here the turn is `prepare_send`'s: the same function `prepare` runs.
    let head = Head::fetch(&node, &cell).await.map_err(err)?;
    let prepared = prepare_send(&clerk, &head, &f.topic, &payload).map_err(err)?;
    if prepared.fee > funding.balance {
        return Err(err(format!(
            "final turn fee {} exceeds the observed funded balance {}",
            prepared.fee, funding.balance
        )));
    }
    let bearer = ensure_token(&http, &f.node_url, f.bearer_flags()).await?;

    // THE OPERATION'S IDENTITY IS COMPUTED HERE, FROM THE TURN THIS PROCESS
    // SIGNED, and never taken from the answer — the same rule the transfer
    // verb follows, applied to its sibling.
    //
    // WIDENING THE LOOKUP IS WHAT MADE THIS URGENT. Binding to the hash the
    // SERVER reported was always a trust defect, and the old fifty-receipt
    // window hid most of it: a response naming some historical turn B could
    // not be confirmed, because B's receipt had long since fallen out of that
    // window. Searching the WHOLE chain finds B, so the same wrong answer now
    // prints `sent: true` beside THIS turn's topic and payload. A cure for one
    // defect made another reachable, which is the cost of fixing an instance
    // and leaving its sibling.
    let turn_hash = hex::encode(prepared.turn_hash);
    let confirm_url = format!(
        "{}/api/starbridge/receipts?limit=2&turn_hash={turn_hash}",
        f.node_url
    );

    // THE WITNESS IS WRITTEN BEFORE THE SUBMISSION, so a caller whose process
    // dies between the POST and the receipt still holds the bytes that prove
    // what the turn carried. They are the bytes about to be submitted.
    if let Some(path) = &f.witness_out {
        write_new_file(path, &prepared.bytes)?;
    }
    let bytes = prepared.bytes;

    // EVERY EXIT FROM HERE ON IS UNKNOWN except a refusal that names this turn,
    // as in `cmd_transfer`. A send moves no value, but it pays a fee, so a blind
    // resend pays twice.
    match post_signed(
        &http,
        &f.node_url,
        &bearer,
        bytes,
        &turn_hash,
        Submitted::Send,
        &confirm_url,
    )
    .await?
    {
        Posted::Took => {}
        Posted::Refused(why) => return Err(err(format!("node refused the turn: {why}"))),
    }
    eprintln!("[client-sign] turn accepted: {turn_hash}; awaiting receipt...");

    // Receipt resolution across the consensus-finality window (~2s typical).
    // Fail-closed after 30s: exit 0 means RECEIPTED, never merely accepted.
    //
    // THE LOOKUP IS BY EXACT TURN HASH OVER THE WHOLE CHAIN. Scanning
    // `/api/receipts` could not answer this question: that route serves only
    // the newest fifty receipts, so once fifty land inside the thirty-second
    // window the receipt for this send is no longer in the response and the
    // client reports a turn that DID commit as unreceipted. The exact-hash
    // query filters the whole chain, and an answer it cannot read is UNKNOWN
    // rather than a silent "not yet" that times out with the wrong reason.
    let r = await_receipt(&http, &confirm_url, &turn_hash, Submitted::Send).await?;
    println!(
        "{}",
        serde_json::json!({
            "sent": true,
            "node": f.node_url,
            "profile": name,
            "agent_cell": cell_hex,
            "to": cell_hex,
            "materialized": presence.materialized,
            "topped_up": funding.topped_up,
            "joined_in_flight": funding.joined_in_flight,
            "balance_before_send": funding.balance,
            "topic": f.topic,
            "payload": payload,
            "turn_hash": turn_hash,
            "receipt_hash": r.get("receipt_hash"),
            "chain_index": r.get("chain_index"),
            "finality": r.get("finality"),
            "witness": f.witness_out,
        })
    );
    Ok(())
}

/// Keep one profile warm and serialize its batched nonce stream.
async fn cmd_daemon(f: Flags) -> Result<()> {
    #[cfg(unix)]
    {
        signer_daemon::run(f).await
    }
    #[cfg(not(unix))]
    {
        let _ = f;
        Err(err("daemon requires Unix domain sockets".into()))
    }
}

fn mint_agent(f: &Flags) -> Result<[u8; 32]> {
    if let Some(agent) = &f.agent {
        if f.profile.is_some() {
            return Err(err(
                "mint-bearer takes --agent or --profile, not both".into()
            ));
        }
        parse_hash_hex("--agent", agent)
    } else {
        let (_, clerk) = resolve_clerk(f.profile.as_deref(), false)?;
        Ok(*clerk.cell_id("default").as_bytes())
    }
}

async fn cmd_mint_bearer(f: Flags) -> Result<()> {
    no_positionals(&f, "mint-bearer")?;
    let agent = mint_agent(&f)?;
    let http = reqwest::Client::new();
    let token = ensure_token(&http, &f.node_url, f.bearer_flags())
        .await?
        .ok_or_else(|| err("mint-bearer requires full bearer".into()))?;
    let expires = f
        .expires
        .ok_or_else(|| err("mint-bearer requires --expires UNIX".into()))?;
    let response = http
        .post(format!("{}/api/auth/mint-ingress", f.node_url))
        .bearer_auth(token)
        .json(&serde_json::json!({
            "agent": hex::encode(agent),
            "topic": f.topic, "expires": expires,
        }))
        .send()
        .await?
        .error_for_status()?
        .json::<serde_json::Value>()
        .await?;
    println!("{response}");
    Ok(())
}

/// `head` — print what a send turn of this profile takes from the node.
async fn cmd_head(f: Flags) -> Result<()> {
    no_positionals(&f, "head")?;
    let (name, clerk) = resolve_clerk(f.profile.as_deref(), false)?;
    let cell = clerk.cell_id("default");
    let head = Head::fetch(&NodeHttpClient::new(&f.node_url), &cell)
        .await
        .map_err(err)?;
    let mut out = head.to_json();
    out["node"] = f.node_url.clone().into();
    out["profile"] = name.into();
    out["agent_cell"] = hex::encode(cell.as_bytes()).into();
    println!("{out}");
    Ok(())
}

/// `prepare` — sign the send turn and write its exact bytes, submitting
/// nothing.
///
/// With `--head FILE` (the `head` verb's output) this touches no network at
/// all, and the result is a function of the profile, that head, the topic and
/// the payload. Without it the head is read from the node (GETs only) and
/// printed, so the inputs are on record either way.
///
/// It does not fund the cell: funding is a turn of its own. On a node that
/// charges a fee for a send, `join --fund N` first.
async fn cmd_prepare(f: Flags) -> Result<()> {
    let payload = payload_of(&f, "prepare")?;
    let out_path = f
        .out
        .as_deref()
        .ok_or_else(|| err("prepare requires --out FILE for the signed turn bytes".to_string()))?;
    let (name, clerk) = resolve_clerk(f.profile.as_deref(), false)?;
    let cell = clerk.cell_id("default");
    let head = match &f.head_file {
        Some(path) => {
            let raw = std::fs::read_to_string(path)
                .map_err(|e| err(format!("read the head file {path}: {e}")))?;
            let v: serde_json::Value = serde_json::from_str(&raw)
                .map_err(|e| err(format!("parse the head file {path}: {e}")))?;
            Head::from_json(&v).map_err(err)?
        }
        None => Head::fetch(&NodeHttpClient::new(&f.node_url), &cell)
            .await
            .map_err(err)?,
    };
    let prepared = prepare_send(&clerk, &head, &f.topic, &payload).map_err(err)?;
    write_new_file(out_path, &prepared.bytes)?;
    println!(
        "{}",
        serde_json::json!({
            "prepared": true,
            "turn_hash": hex::encode(prepared.turn_hash),
            "out": out_path,
            "signed_turn_len": prepared.bytes.len(),
            "signed_turn_blake3": blake3::hash(&prepared.bytes).to_hex().to_string(),
            "profile": name,
            "public_key": hex::encode(clerk.public_key().0),
            "agent_cell": hex::encode(cell.as_bytes()),
            "topic": f.topic,
            "payload": payload,
            "nonce": prepared.nonce,
            "fee": prepared.fee,
            "valid_until": prepared.valid_until,
            "head": head.to_json(),
        })
    );
    Ok(())
}

/// `submit` — post prepared bytes and wait for their receipt.
///
/// THE TURN HASH IS COMPUTED FROM THE FILE, and `--turn-hash` (the hash the
/// caller bound into its own record) must equal it before anything is sent.
///
/// IDEMPOTENT ON THE BYTES. The receipt is read first: a turn that already
/// committed is reported committed and nothing is posted. Otherwise the bytes
/// are posted; a refusal is re-read against the chain once, because a retry
/// whose first attempt DID commit is refused for its spent nonce, and that
/// refusal must not be reported as "nothing happened". Exit 0 means a receipt
/// for exactly this turn hash is on the chain. A refusal names the turn hash.
async fn cmd_submit(f: Flags) -> Result<()> {
    let out = submit_prepared(&f).await?;
    println!("{out}");
    Ok(())
}

async fn submit_prepared(f: &Flags) -> Result<serde_json::Value> {
    no_positionals(f, "submit")?;
    let path = f.prepared.as_deref().ok_or_else(|| {
        err("submit requires --prepared FILE (the file `prepare --out` wrote)".to_string())
    })?;
    let bytes =
        std::fs::read(path).map_err(|e| err(format!("read the prepared file {path}: {e}")))?;
    let signed = decode_signed_turn(&bytes).map_err(|why| {
        err(format!(
            "the prepared file {path} is not a signed turn: {why}"
        ))
    })?;
    let turn_hash = hex::encode(signed.turn.hash());
    if let Some(expected) = &f.turn_hash {
        let expected = hex::encode(parse_hash_hex("--turn-hash", expected)?);
        if expected != turn_hash {
            return Err(err(format!(
                "the prepared file {path} is turn {turn_hash}, not the expected turn {expected}; \
                 nothing was submitted"
            )));
        }
    }
    let http = reqwest::Client::new();
    let confirm_url = format!(
        "{}/api/starbridge/receipts?limit=2&turn_hash={turn_hash}",
        f.node_url
    );
    let report = |row: &serde_json::Value, posted: bool, already: bool| {
        serde_json::json!({
            "submitted": true,
            "posted": posted,
            "already_committed": already,
            "node": f.node_url,
            "agent_cell": hex::encode(signed.turn.agent.as_bytes()),
            "turn_hash": turn_hash,
            "receipt_hash": row.get("receipt_hash"),
            "chain_index": row.get("chain_index"),
            "finality": row.get("finality"),
        })
    };

    // Nothing has been sent yet, so a failed read here is an ordinary error.
    let before = get_json(&http, &confirm_url).await?;
    if let Some(row) = exact_receipt(&turn_hash, &before).map_err(|why| {
        err(format!(
            "cannot tell whether turn {turn_hash} is already receipted: {why}"
        ))
    })? {
        return Ok(report(row, false, true));
    }

    let bearer = ensure_token(&http, &f.node_url, f.bearer_flags()).await?;
    match post_signed(
        &http,
        &f.node_url,
        &bearer,
        bytes,
        &turn_hash,
        Submitted::Prepared,
        &confirm_url,
    )
    .await?
    {
        Posted::Took => {
            eprintln!("[client-sign] turn accepted: {turn_hash}; awaiting receipt...");
            let row = await_receipt(&http, &confirm_url, &turn_hash, Submitted::Prepared).await?;
            Ok(report(&row, true, false))
        }
        Posted::Refused(why) => {
            // A concurrent submit of the same bytes may have committed between
            // the read above and this post; the node then refuses this one for
            // its spent nonce. The chain decides which it was.
            let after = get_json(&http, &confirm_url).await.map_err(|e| {
                unknown_after_submit(format!("{e}"), Submitted::Prepared, &confirm_url)
            })?;
            match exact_receipt(&turn_hash, &after) {
                Ok(Some(row)) => Ok(report(row, true, true)),
                Ok(None) => Err(err(format!("node refused turn {turn_hash}: {why}"))),
                Err(unreadable) => Err(unknown_after_submit(
                    format!(
                        "node refused turn {turn_hash} ({why}), and the receipt re-read is \
                         unreadable: {unreadable}"
                    ),
                    Submitted::Prepared,
                    &confirm_url,
                )),
            }
        }
    }
}

/// `transfer` — move computrons from the profile's own cell to another cell.
///
/// The signer is the SOURCE. `Effect::Transfer { from: own cell, to, amount }`
/// rides an action whose target is that same cell, so the executor's
/// permission check gates the withdrawal on `Send` over the signed action, and
/// the destination is gated on its own `Receive`. Nothing here asserts the
/// authority; the signature is presented and the owning layer decides.
///
/// NOT COORDINATION-EXEMPT, unlike `send`. `Turn::is_coordination` requires
/// every effect to be an own-cell `EmitEvent` and no `balance_change`, so a
/// Transfer leaves the class whatever the node's flag says, and
/// `estimate_cost` returns the real computron cost. The source must therefore
/// hold `amount + fee`, not `amount`.
async fn cmd_transfer(f: Flags) -> Result<()> {
    let amount = f
        .amount
        .ok_or_else(|| err("transfer requires --amount N (computrons)".to_string()))?;
    if amount == 0 {
        return Err(err(
            "transfer requires a positive --amount: a zero transfer moves nothing \
             and still burns the turn fee"
                .to_string(),
        ));
    }
    let to_flag =
        f.to.clone()
            .ok_or_else(|| err("transfer requires --to CELL_HEX".to_string()))?;

    let http = reqwest::Client::new();
    let node = NodeHttpClient::new(&f.node_url);
    let (name, clerk) = resolve_clerk(f.profile.as_deref(), false)?;
    let from = clerk.cell_id("default");
    let from_hex = hex::encode(from.as_bytes());
    let to_hex = resolve_destination(&to_flag, &from_hex, &name)?;
    let to = parse_cell_hex("--to", &to_hex)?;

    // Materialize the source without consuming the funded faucet bucket, the
    // same zero-amount path `send` opens with.
    let presence = ensure_cell(&http, &f.node_url, &from_hex, 0, 0).await?;

    let federation_id = node
        .fetch_executor_federation_id()
        .await
        .map_err(|e| err(format!("fetch executor federation id: {e}")))?;
    let estimate_nonce = node
        .fetch_cell_nonce(&from)
        .await
        .map_err(|e| err(format!("fetch own-cell nonce for fee estimate: {e}")))?;
    // The deadline is fixed per signed build; the estimate ignores it.
    let mut turn = build_transfer_turn(&clerk, from, to, amount, &federation_id, estimate_nonce, 0);
    let costs = fee_cost_model(&node).await?;
    turn.fee = TurnExecutor::new(costs.clone()).estimate_cost(&turn);

    // The source must cover the MOVED VALUE AND the fee. `send`'s funding math
    // covers the fee alone because an EmitEvent moves nothing.
    let needed = amount.checked_add(turn.fee).ok_or_else(|| {
        err(format!(
            "amount {amount} plus fee {} overflows u64",
            turn.fee
        ))
    })?;
    let desired = f.fund.max(needed);
    let target = desired.min(presence.balance.saturating_add(FAUCET_MAX_GRANT));
    if target < needed {
        return Err(err(format!(
            "transfer of {amount} plus fee {} needs {needed} computrons; the source holds {} \
             and the faucet grants at most {FAUCET_MAX_GRANT} per request",
            turn.fee, presence.balance
        )));
    }
    let funding = ensure_cell(&http, &f.node_url, &from_hex, needed, target).await?;

    // Funding can wait up to 10s and another sender on this profile can commit
    // in that window. Refetch the nonce immediately before signing, then
    // rebuild: `dregg-action-sig-v3` binds the nonce.
    let nonce = node
        .fetch_cell_nonce(&from)
        .await
        .map_err(|e| err(format!("refetch own-cell nonce after funding: {e}")))?;
    let valid_until = turn_deadline(&node).await?;
    turn = build_transfer_turn(&clerk, from, to, amount, &federation_id, nonce, valid_until);
    turn.fee = TurnExecutor::new(costs).estimate_cost(&turn);
    let needed = amount.checked_add(turn.fee).ok_or_else(|| {
        err(format!(
            "amount {amount} plus fee {} overflows u64",
            turn.fee
        ))
    })?;
    if needed > funding.balance {
        return Err(err(format!(
            "final transfer of {amount} plus fee {} exceeds the observed funded balance {}",
            turn.fee, funding.balance
        )));
    }
    // The source's OWN receipt head, for the reason `cmd_send` gives.
    turn.previous_receipt_hash = node
        .fetch_agent_receipt_head(&from)
        .await
        .map_err(|e| err(format!("fetch source-cell receipt head after funding: {e}")))?;
    let bearer = ensure_token(&http, &f.node_url, f.bearer_flags()).await?;

    let signed = clerk.sign_turn(&turn);
    let bytes =
        postcard::to_stdvec(&signed).map_err(|e| err(format!("serialize SignedTurn: {e}")))?;

    // THE OPERATION'S IDENTITY IS COMPUTED HERE, FROM THE TURN THIS PROCESS
    // SIGNED, and never taken from the answer. `Turn::hash` absorbs the call
    // forest, which absorbs this Transfer's from, to and amount, so this hex
    // IS this transfer. Confirming against a hash the SERVER chose would let a
    // faulty or hostile answer point the confirmation at some other committed
    // turn and have its receipt printed beside THIS transfer's recipient and
    // amount — a wrong-operation success, which is the one outcome a value
    // mover must never produce.
    let turn_hash = hex::encode(signed.turn.hash());
    let confirm_url = format!(
        "{}/api/starbridge/receipts?limit=2&turn_hash={turn_hash}",
        f.node_url
    );

    match post_signed(
        &http,
        &f.node_url,
        &bearer,
        bytes,
        &turn_hash,
        Submitted::Transfer { amount },
        &confirm_url,
    )
    .await?
    {
        Posted::Took => {}
        Posted::Refused(why) => return Err(err(format!("node refused the transfer: {why}"))),
    }
    eprintln!("[client-sign] transfer admitted: {turn_hash}; confirming commitment...");

    // COMMITMENT IS CONFIRMED AGAINST THE CHAIN, BY EXACT HASH. Only a commit
    // appends a receipt, and the turn hash binds this transfer's source,
    // destination and amount, so a receipt at this hash is the node's own
    // statement that THIS transfer moved. The exact-hash query filters the
    // whole chain; `/api/receipts` serves only the newest 50 and would report
    // a committed transfer as unreceipted on a busy node.
    let mut last_below: Option<String> = None;
    for _ in 0..120 {
        let body = get_json(&http, &confirm_url).await.map_err(|e| {
            unknown_after_submit(format!("{e}"), Submitted::Transfer { amount }, &confirm_url)
        })?;
        match classify_commitment(&turn_hash, &body, f.accept_tentative) {
            Commitment::Committed {
                receipt_hash,
                chain_index,
                finality,
            } => {
                println!(
                    "{}",
                    serde_json::json!({
                        "transferred": true,
                        "committed": true,
                        "node": f.node_url,
                        "profile": name,
                        "from": from_hex,
                        "to": to_hex,
                        "amount": amount,
                        "fee": turn.fee,
                        "materialized": presence.materialized,
                        "topped_up": funding.topped_up,
                        "joined_in_flight": funding.joined_in_flight,
                        "balance_before_transfer": funding.balance,
                        "turn_hash": turn_hash,
                        "receipt_hash": receipt_hash,
                        "chain_index": chain_index,
                        "finality": finality,
                        "finality_required": if f.accept_tentative {
                            "tentative-or-final"
                        } else {
                            FINALITY_FINAL
                        },
                    })
                );
                return Ok(());
            }
            Commitment::Pending => {}
            Commitment::BelowFinality { finality } => last_below = Some(finality),
            Commitment::Unreadable(why) => {
                return Err(unknown_after_submit(
                    format!(
                        "cannot tell whether transfer {turn_hash} \
                             committed: {why}"
                    ),
                    Submitted::Transfer { amount },
                    &confirm_url,
                ));
            }
        }
        tokio::time::sleep(std::time::Duration::from_millis(250)).await;
    }
    let seen = match last_below {
        Some(finality) => format!(
            " A receipt for it IS on the chain at finality '{finality}', below the \
             level this call required"
        ),
        None => String::new(),
    };
    Err(unknown_after_submit(
        format!(
            "transfer {turn_hash} was admitted but not confirmed committed \
                 within 30s.{seen}"
        ),
        Submitted::Transfer { amount },
        &confirm_url,
    ))
}

/// How strongly `verify-anchor` established that the witnessed turn finalized.
#[derive(Debug, PartialEq, Eq)]
enum Finalized {
    /// `--offline`: no node was asked. The witness binds the payload to the
    /// turn hash and nothing is said about finality.
    NotChecked,
    /// A node served a receipt row for exactly this turn hash. The node's word.
    NodeAsserted,
    /// A `TurnAnchorV1` verified against a committee roster, and the receipt
    /// the committee signed lists the event.
    CommitteeVerified,
}

impl Finalized {
    fn word(&self) -> &'static str {
        match self {
            Finalized::NotChecked => "not-checked",
            Finalized::NodeAsserted => "node-asserted",
            Finalized::CommitteeVerified => "committee-verified",
        }
    }
}

/// Read a committee roster file: `{"federation_id": hex, "threshold": n,
/// "ed25519": [hex, ...], "ml_dsa": [hex, ...]}` (`ml_dsa` optional, aligned
/// with `ed25519` when present). This is the auditor's trust root, so every
/// field is read strictly.
fn read_committee(path: &str) -> Result<dregg_federation::turn_anchor::AnchorCommittee> {
    let raw = std::fs::read_to_string(path)
        .map_err(|e| err(format!("read the committee file {path}: {e}")))?;
    let v: serde_json::Value = serde_json::from_str(&raw)
        .map_err(|e| err(format!("parse the committee file {path}: {e}")))?;
    let key32 = |what: &str, value: &serde_json::Value| -> Result<[u8; 32]> {
        let text = value
            .as_str()
            .ok_or_else(|| err(format!("committee {what} is not a hex string")))?;
        let bytes = hex::decode(text).map_err(|e| err(format!("committee {what}: {e}")))?;
        bytes
            .as_slice()
            .try_into()
            .map_err(|_| err(format!("committee {what} is {} bytes, not 32", bytes.len())))
    };
    let federation_id = key32(
        "federation_id",
        v.get("federation_id").unwrap_or(&serde_json::Value::Null),
    )?;
    let threshold = v
        .get("threshold")
        .and_then(|t| t.as_u64())
        .ok_or_else(|| err("committee threshold is not an unsigned integer".to_string()))?
        as usize;
    let ed25519 = v
        .get("ed25519")
        .and_then(|k| k.as_array())
        .ok_or_else(|| err("committee ed25519 is not an array".to_string()))?
        .iter()
        .map(|k| key32("ed25519 key", k).map(dregg_sdk::PublicKey))
        .collect::<Result<Vec<_>>>()?;
    let ml_dsa = match v.get("ml_dsa") {
        None | Some(serde_json::Value::Null) => Vec::new(),
        Some(keys) => keys
            .as_array()
            .ok_or_else(|| err("committee ml_dsa is not an array".to_string()))?
            .iter()
            .map(|k| {
                k.as_str()
                    .ok_or_else(|| err("committee ml_dsa key is not a hex string".to_string()))
                    .and_then(|t| {
                        hex::decode(t).map_err(|e| err(format!("committee ml_dsa key: {e}")))
                    })
            })
            .collect::<Result<Vec<_>>>()?,
    };
    if ed25519.is_empty() || threshold == 0 || threshold > ed25519.len() {
        return Err(err(format!(
            "committee file {path} names {} members with threshold {threshold}: not a quorum",
            ed25519.len()
        )));
    }
    Ok(dregg_federation::turn_anchor::AnchorCommittee {
        ed25519,
        ml_dsa,
        threshold,
        federation_id: dregg_federation::FederationId(federation_id),
    })
}

/// What `GET /api/turn/{hash}/anchor` answered.
enum AnchorAnswer {
    /// The node served an anchor to verify.
    Served(Box<dregg_federation::turn_anchor::TurnAnchorV1>),
    /// The node has no anchor for this turn, and why. Not evidence either way.
    Unavailable(String),
}

async fn fetch_anchor(
    http: &reqwest::Client,
    node_url: &str,
    turn_hash: &str,
) -> Result<AnchorAnswer> {
    let url = format!("{node_url}/api/turn/{turn_hash}/anchor");
    let resp = http
        .get(&url)
        .send()
        .await
        .map_err(|e| err(format!("GET {url}: {e}")))?;
    let status = resp.status();
    let body: serde_json::Value = match resp.json().await {
        Ok(body) => body,
        Err(e) => {
            return Ok(AnchorAnswer::Unavailable(format!(
                "{url} answered {status} with a body that is not JSON: {e}"
            )));
        }
    };
    let Some(anchor_hex) = body.get("anchor_hex").and_then(|a| a.as_str()) else {
        let said = body
            .get("anchor_status")
            .and_then(|a| a.as_str())
            .unwrap_or("no anchor_status");
        return Ok(AnchorAnswer::Unavailable(format!(
            "the node serves no anchor for this turn ({status}, {said})"
        )));
    };
    // AN ANCHOR THAT WAS SERVED AND CANNOT BE READ IS AN ERROR, not an absence:
    // falling back to the node's word here would let a node that serves a
    // broken anchor be reported exactly like one that serves none.
    let bytes = hex::decode(anchor_hex)
        .map_err(|e| err(format!("the served anchor_hex is not hex: {e}")))?;
    match postcard::take_from_bytes::<dregg_federation::turn_anchor::TurnAnchorV1>(&bytes) {
        Ok((anchor, [])) => Ok(AnchorAnswer::Served(Box::new(anchor))),
        Ok((_, rest)) => Err(err(format!(
            "the served anchor has {} trailing bytes",
            rest.len()
        ))),
        Err(e) => Err(err(format!("the served anchor does not decode: {e}"))),
    }
}

/// `verify-anchor` — check that a finalized turn anchored `(topic, payload)`.
///
/// Three questions, kept apart in the output:
///
/// 1. Does the witness bind this topic and payload to a turn hash? Decided
///    offline by `check_witness`, from the signed turn bytes alone.
/// 2. Does a node hold a receipt for exactly that turn hash? The node's word.
/// 3. Does a committee-signed receipt for that turn hash list the event?
///    Decided by `TurnAnchorV1::verify` against a roster. Only a roster the
///    caller supplied (`--committee`) makes this independent of the node;
///    with the roster the node served, the node names its own judges and the
///    output says so.
///
/// Exit 0 means 1 held, and 2 held unless `--offline`, and 3 held when an
/// anchor was served or `--require-committee` was given. `finalized` says
/// which of the three strengths was reached.
async fn cmd_verify_anchor(f: Flags) -> Result<()> {
    let out = verify_anchor(&f).await?;
    println!("{out}");
    Ok(())
}

async fn verify_anchor(f: &Flags) -> Result<serde_json::Value> {
    let (payload, merkle_proof) = if let Some(path) = &f.merkle_proof {
        no_positionals(f, "verify-anchor --merkle-proof")?;
        if f.payload_file.is_some() {
            return Err(err("proof and payload are mutually exclusive".into()));
        }
        let proof: dregg_sdk_net::merkle_anchor::Proof =
            serde_json::from_slice(&std::fs::read(path)?)?;
        proof
            .verify()
            .map_err(|e| err(format!("merkle-proof:{e}")))?;
        (hex::encode(proof.root), Some(proof))
    } else {
        (payload_of(f, "verify-anchor")?, None)
    };
    let witness_path = f
        .witness
        .as_deref()
        .ok_or_else(|| err("verify-anchor requires --witness FILE".to_string()))?;
    if f.require_committee && f.committee.is_none() {
        return Err(err(
            "--require-committee needs --committee FILE: a roster the node serves is the node \
             naming its own judges"
                .to_string(),
        ));
    }
    if f.offline && (f.require_committee || f.committee.is_some()) {
        return Err(err(
            "--offline asks no node, so there is no anchor to check a committee against"
                .to_string(),
        ));
    }
    let expected = match &f.turn_hash {
        Some(hex_hash) => Some(parse_hash_hex("--turn-hash", hex_hash)?),
        None => None,
    };
    let committee = f.committee.as_deref().map(read_committee).transpose()?;
    let witness = std::fs::read(witness_path)
        .map_err(|e| err(format!("read the witness {witness_path}: {e}")))?;

    // 1. THE BINDING, offline.
    let facts: WitnessFacts = check_witness(&witness, &f.topic, &payload, expected.as_ref())
        .map_err(|e| err(e.to_string()))?;
    let turn_hash = hex::encode(facts.turn_hash);
    let mut out = serde_json::json!({
        "binds": true,
        "turn_hash": turn_hash,
        "topic": f.topic,
        "payload": payload,
        "signer": hex::encode(facts.signer),
        "agent_cell": hex::encode(facts.agent.as_bytes()),
        "nonce": facts.nonce,
    });
    if let Some(proof) = merkle_proof {
        out["merkle_proof"] = serde_json::to_value(proof)?;
    }
    if f.offline {
        out["finalized"] = Finalized::NotChecked.word().into();
        return Ok(out);
    }

    // 2. THE NODE'S RECEIPT, by exact turn hash over the whole chain.
    let http = reqwest::Client::new();
    let confirm_url = format!(
        "{}/api/starbridge/receipts?limit=2&turn_hash={turn_hash}",
        f.node_url
    );
    let receipts = get_json(&http, &confirm_url).await?;
    let row = exact_receipt(&turn_hash, &receipts)
        .map_err(|why| {
            err(format!(
                "cannot tell whether turn {turn_hash} was receipted: {why}"
            ))
        })?
        .ok_or_else(|| {
            err(format!(
                "the witness binds this payload to turn {turn_hash}, but node {} holds no \
                 receipt for that turn",
                f.node_url
            ))
        })?;
    out["node"] = f.node_url.clone().into();
    out["receipt_hash"] = row.get("receipt_hash").cloned().unwrap_or_default();
    out["chain_index"] = row.get("chain_index").cloned().unwrap_or_default();
    out["receipt_finality"] = row.get("finality").cloned().unwrap_or_default();
    let mut finalized = Finalized::NodeAsserted;

    // 3. THE COMMITTEE'S SIGNATURE over a receipt that lists the event.
    match fetch_anchor(&http, &f.node_url, &turn_hash).await? {
        AnchorAnswer::Unavailable(why) => {
            if f.require_committee {
                return Err(err(format!(
                    "--require-committee: {why}. The node's receipt row alone is the node's word"
                )));
            }
            out["committee"] = serde_json::json!({ "verified": false, "unavailable": why });
        }
        AnchorAnswer::Served(anchor) => {
            // A SERVED ANCHOR THAT FAILS IS A FAILURE, whichever roster judged
            // it: it is the node's own evidence contradicting its receipt row.
            let (roster, judged_by) = match &committee {
                Some(c) => (c, "the caller's committee file"),
                None => (anchor.served_committee(), "the roster the node served"),
            };
            let anchored = check_anchor_discloses(&anchor, roster, &facts).map_err(err)?;
            let anchored_receipt = hex::encode(anchored.receipt_hash);
            if let Some(row_receipt) = row.get("receipt_hash").and_then(|h| h.as_str())
                && !row_receipt.eq_ignore_ascii_case(&anchored_receipt)
            {
                return Err(err(format!(
                    "the node's receipt row names receipt {row_receipt}, but the receipt the \
                     committee signed for this turn hashes to {anchored_receipt}"
                )));
            }
            out["committee"] = serde_json::json!({
                "verified": true,
                "roster": judged_by,
                "signers": anchored.signers,
                "threshold": anchored.threshold,
                "height": anchored.height,
                "receipt_hash": anchored_receipt,
            });
            // Only a roster the caller brought moves the trust off the node.
            if committee.is_some() {
                finalized = Finalized::CommitteeVerified;
            }
        }
    }
    out["finalized"] = finalized.word().into();
    Ok(out)
}

/// The identity JSON `keygen` and `pubkey` print.
fn identity_json(name: &str, clerk: &AgentCipherclerk) -> serde_json::Value {
    serde_json::json!({
        "profile": name,
        "public_key": hex::encode(clerk.public_key().0),
        "ml_dsa_public_key": hex::encode(clerk.ml_dsa_public_bytes()),
        "agent_cell": hex::encode(clerk.cell_id("default").as_bytes()),
    })
}

/// `keygen` — create a named profile with a fresh seed and print its public
/// keys. Refuses a name that exists: this verb never replaces a key.
fn cmd_keygen(f: Flags) -> Result<()> {
    no_positionals(&f, "keygen")?;
    let name = f
        .profile
        .as_deref()
        .ok_or_else(|| err("keygen requires --profile NAME".to_string()))?;
    profiles::create(name).map_err(|e| err(format!("create profile '{name}': {e}")))?;
    let clerk = profiles::load(name).map_err(|e| err(format!("load profile '{name}': {e}")))?;
    let mut out = identity_json(name, &clerk);
    out["created"] = true.into();
    println!("{out}");
    Ok(())
}

/// `pubkey` — print an existing profile's public keys and cell.
fn cmd_pubkey(f: Flags) -> Result<()> {
    no_positionals(&f, "pubkey")?;
    let (name, clerk) = resolve_clerk(f.profile.as_deref(), false)?;
    println!("{}", identity_json(&name, &clerk));
    Ok(())
}

/// The message of `sign-bytes` / `verify-bytes`: the exact bytes of `--in`, or
/// of stdin when `--in` is not given.
fn read_message(f: &Flags) -> Result<Vec<u8>> {
    use std::io::Read;
    match &f.input {
        Some(path) => {
            std::fs::read(path).map_err(|e| err(format!("read the message file {path}: {e}")))
        }
        None => {
            let mut message = Vec::new();
            std::io::stdin()
                .read_to_end(&mut message)
                .map_err(|e| err(format!("read the message from stdin: {e}")))?;
            Ok(message)
        }
    }
}

fn required_domain<'a>(f: &'a Flags, verb: &str) -> Result<&'a str> {
    f.domain.as_deref().ok_or_else(|| {
        err(format!(
            "{verb} requires --domain TAG: a signature with no domain could be replayed as \
             a signature for any other purpose"
        ))
    })
}

/// `sign-bytes` — a domain-tagged hybrid signature over a message.
fn sign_bytes(f: &Flags, message: &[u8]) -> Result<serde_json::Value> {
    no_positionals(f, "sign-bytes")?;
    let domain = required_domain(f, "sign-bytes")?;
    let (name, clerk) = resolve_clerk(f.profile.as_deref(), false)?;
    let sig = clerk
        .sign_domain_tagged(domain, message)
        .map_err(|e| err(e.to_string()))?;
    Ok(serde_json::json!({
        "scheme": "dregg-domain-sig-v1",
        "domain": domain,
        "message_blake3": blake3::hash(message).to_hex().to_string(),
        "profile": name,
        "public_key": hex::encode(sig.public_key.0),
        "ml_dsa_public_key": hex::encode(&sig.ml_dsa_public_key),
        "signature": hex::encode(sig.ed25519.0),
        "ml_dsa_signature": hex::encode(&sig.ml_dsa),
    }))
}

/// `verify-bytes` — check a `sign-bytes` signature against keys the CALLER
/// names.
///
/// `--public-key` is required: the Ed25519 key in the signature file is the
/// signer's claim, not the verifier's expectation. `--ml-dsa-public-key` pins
/// the ML-DSA half the same way. Without it the ML-DSA half is checked against
/// the key carried in the file, so only the Ed25519 half is tied to a signer
/// the verifier expected; the output says which.
fn verify_bytes(f: &Flags, message: &[u8]) -> Result<serde_json::Value> {
    no_positionals(f, "verify-bytes")?;
    let domain = required_domain(f, "verify-bytes")?;
    let sig_path = f.sig.as_deref().ok_or_else(|| {
        err("verify-bytes requires --sig FILE (the JSON sign-bytes printed)".to_string())
    })?;
    let expected_pk = f.public_key.as_deref().ok_or_else(|| {
        err("verify-bytes requires --public-key HEX: the signer this verifier expects".to_string())
    })?;
    let public_key = dregg_sdk::PublicKey(parse_hash_hex("--public-key", expected_pk)?);
    let raw = std::fs::read_to_string(sig_path)
        .map_err(|e| err(format!("read the signature file {sig_path}: {e}")))?;
    let v: serde_json::Value = serde_json::from_str(&raw)
        .map_err(|e| err(format!("parse the signature file {sig_path}: {e}")))?;
    let field = |name: &str| -> Result<Vec<u8>> {
        let text = v
            .get(name)
            .and_then(|x| x.as_str())
            .ok_or_else(|| err(format!("the signature file has no string {name}")))?;
        hex::decode(text).map_err(|e| err(format!("the signature file's {name}: {e}")))
    };
    let ed25519: [u8; 64] = field("signature")?
        .as_slice()
        .try_into()
        .map_err(|_| err("the signature file's signature is not 64 bytes".to_string()))?;
    let ml_dsa = field("ml_dsa_signature")?;
    let (ml_dsa_public_key, pq_key) = match &f.ml_dsa_public_key {
        Some(pinned) => (
            hex::decode(pinned.trim())
                .map_err(|e| err(format!("--ml-dsa-public-key must be hex: {e}")))?,
            "pinned",
        ),
        None => (field("ml_dsa_public_key")?, "carried"),
    };
    dregg_sdk::domain_sig::verify_domain_tagged(
        domain,
        message,
        &public_key,
        &ml_dsa_public_key,
        &dregg_sdk::Signature(ed25519),
        &ml_dsa,
    )
    .map_err(|e| err(e.to_string()))?;
    Ok(serde_json::json!({
        "valid": true,
        "scheme": "dregg-domain-sig-v1",
        "domain": domain,
        "message_blake3": blake3::hash(message).to_hex().to_string(),
        "public_key": hex::encode(public_key.0),
        "pq_key": pq_key,
    }))
}

#[tokio::main]
async fn main() {
    // Route this process's ML-DSA through the Lean-verified cores exported by
    // the linked archive (once-per-process, the same install the node and the
    // SDK agent-runtime perform). Without it dregg-pq's audit gate ABORTS the
    // first hybrid sign rather than silently running the unaudited `fips204`
    // crate — the gate is right, the host must install.
    let sign_core = dregg_sdk::install_verified_mldsa_sign_core_real();
    let verify_core = dregg_sdk::install_verified_mldsa_verify_core();
    // THE KEYGEN CORE IS INSTALLED TOO, because `join` CREATES an identity on
    // first use and that is a keygen. Without it the audit gate aborts the
    // process with SIGABRT on exactly the documented first-use path: a brand
    // new profile could never be made by this binary, and the failure is a
    // signal rather than an error anyone could act on.
    let keygen_core = dregg_sdk::install_verified_mldsa_keygen_core_real();
    eprintln!(
        "[client-sign] verified ML-DSA cores: sign {sign_core:?}, verify \
         {verify_core:?}, keygen {keygen_core:?}"
    );

    let mut argv: Vec<String> = std::env::args().skip(1).collect();
    if argv.is_empty() {
        eprintln!("{USAGE}");
        std::process::exit(2);
    }
    let cmd = argv.remove(0);
    let run = async {
        let flags = parse_flags(argv)?;
        // EVERY VERB SIGNS OR CREATES A KEY, so a build whose archive does not
        // export the verified cores stops here with a named error instead of
        // dying on dregg-pq's audit-gate SIGABRT at the first sign or keygen.
        if !cores_are_healthy(sign_core, keygen_core) {
            eprintln!(
                "[client-sign] error: this build's linked Lean archive does not export \
                 the verified ML-DSA cores (sign {sign_core:?}, keygen {keygen_core:?}), \
                 so it can neither sign a turn nor create an identity. Rebuild against \
                 an archive that exports them (bash scripts/fetch-lean-seed.sh)."
            );
            std::process::exit(EXIT_NO_VERIFIED_PQ_CORE);
        }
        match cmd.as_str() {
            "join" => cmd_join(flags).await,
            "send" => cmd_send(flags).await,
            "transfer" => cmd_transfer(flags).await,
            "verify-anchor" => cmd_verify_anchor(flags).await,
            "daemon" => cmd_daemon(flags).await,
            "mint-bearer" => cmd_mint_bearer(flags).await,
            "head" => cmd_head(flags).await,
            "prepare" => cmd_prepare(flags).await,
            "submit" => cmd_submit(flags).await,
            "keygen" => cmd_keygen(flags),
            "pubkey" => cmd_pubkey(flags),
            "sign-bytes" => read_message(&flags)
                .and_then(|message| sign_bytes(&flags, &message))
                .map(|out| println!("{out}")),
            "verify-bytes" => read_message(&flags)
                .and_then(|message| verify_bytes(&flags, &message))
                .map(|out| println!("{out}")),
            _ => Err(err(format!("unknown verb '{cmd}' (try --help)"))),
        }
    };
    if let Err(e) = run.await {
        eprintln!("[client-sign] error: {e}");
        std::process::exit(1);
    }
}

#[cfg(test)]
mod tests {
    use dregg_cell::CellId;
    use dregg_sdk_net::client_sign::{build_chat_turn, pack_payload};
    use dregg_turn::action::{Event, symbol};
    use dregg_turn::{Action, Authorization, CallForest, DelegationMode, turn::Turn};

    use super::*;

    #[test]
    fn mint_bearer_explicit_agent_does_not_need_profile_keys() {
        let mut flags = parse_flags(vec!["--agent".into(), "ab".repeat(32)]).unwrap();
        assert_eq!(mint_agent(&flags).unwrap(), [0xab; 32]);
        flags.profile = Some("unused-profile".into());
        assert!(mint_agent(&flags).is_err());
        flags.profile = None;
        flags.agent = Some("not-a-cell".into());
        assert!(mint_agent(&flags).is_err());
    }

    #[tokio::test]
    async fn merkle_anchor_cli_checks_the_proof_before_loading_the_witness() {
        use dregg_sdk_net::merkle_anchor::{Leaf, proofs};
        let temp = tempfile::tempdir().unwrap();
        let path = temp.path().join("proof.json");
        let mut proof = proofs(&[Leaf {
            topic: "document".into(),
            digest: [1; 32],
        }])
        .unwrap()
        .remove(0);
        std::fs::write(&path, serde_json::to_vec(&proof).unwrap()).unwrap();
        let flags = parse_flags(vec![
            "--merkle-proof".into(),
            path.to_str().unwrap().into(),
            "--topic".into(),
            "anchors".into(),
        ])
        .unwrap();
        assert!(
            verify_anchor(&flags)
                .await
                .unwrap_err()
                .to_string()
                .contains("requires --witness")
        );
        proof.root[0] ^= 1;
        std::fs::write(&path, serde_json::to_vec(&proof).unwrap()).unwrap();
        assert!(
            verify_anchor(&flags)
                .await
                .unwrap_err()
                .to_string()
                .contains("merkle-proof:root")
        );
    }

    #[tokio::test(flavor = "multi_thread", worker_threads = 2)]
    async fn with_no_bearer_source_the_send_goes_on_without_one() {
        // Measured 2026-11-07: against a `--dev-unlock` node (which admits a
        // bearer-less loopback submit) `send` refused HERE, before the node was
        // ever asked. No source configured must mean no bearer, not a refusal.
        for k in [
            "DREGG_API_TOKEN_FILE",
            "DREGG_API_TOKEN",
            "DREGG_NODE_PASSPHRASE_FILE",
            "DREGG_NODE_PASSPHRASE",
        ] {
            assert!(
                env(k).is_none(),
                "{k} is set; this test needs none of the four"
            );
        }
        let http = reqwest::Client::new();
        // Port 9 (discard): with no source configured nothing may be contacted.
        let got = ensure_token(&http, "http://127.0.0.1:9", BearerFlags::default()).await;
        assert!(
            got.is_ok(),
            "no bearer source must mean no bearer, not a refusal"
        );
    }

    #[test]
    fn a_submit_without_a_bearer_is_refused_only_when_the_node_wants_one() {
        // A dev-unlocked node (no passphrase, loopback) admits the bearer-less
        // submit; only a 401/403 to a request that carried none names the remedy.
        use reqwest::StatusCode;
        assert!(refused_for_want_of_bearer(&None, StatusCode::UNAUTHORIZED));
        assert!(refused_for_want_of_bearer(&None, StatusCode::FORBIDDEN));
        assert!(!refused_for_want_of_bearer(&None, StatusCode::OK));
        assert!(!refused_for_want_of_bearer(
            &None,
            StatusCode::INTERNAL_SERVER_ERROR
        ));
        assert!(!refused_for_want_of_bearer(
            &Some("t".into()),
            StatusCode::UNAUTHORIZED
        ));
        assert!(NO_BEARER.contains("--passphrase-fd"));
        assert!(
            !NO_BEARER.contains("DREGG_NODE_PASSPHRASE,")
                && !NO_BEARER.contains("DREGG_NODE_PASSPHRASE "),
            "the remedy must not recommend the deprecated variable"
        );
        assert!(
            !NO_BEARER.contains("  "),
            "the continuation must not leave a run of spaces"
        );
    }

    fn real_chat_turn(agent: CellId, payload: &[u8]) -> Turn {
        let mut forest = CallForest::new();
        forest.add_root(Action {
            target: agent,
            method: *blake3::hash(b"helm.chat").as_bytes(),
            args: vec![],
            authorization: Authorization::Unchecked,
            preconditions: Default::default(),
            effects: vec![Effect::EmitEvent {
                cell: agent,
                event: Event {
                    topic: symbol("helm.chat"),
                    data: pack_payload(payload),
                },
            }],
            may_delegate: DelegationMode::None,
            commitment_mode: Default::default(),
            balance_change: None,
            witness_blobs: vec![],
        });
        let mut turn = Turn {
            agent,
            nonce: 0,
            fee: 0,
            memo: Some(String::from_utf8(payload.to_vec()).unwrap()),
            valid_until: Some(1_000_000),
            call_forest: forest,
            depends_on: vec![],
            previous_receipt_hash: None,
            conservation_proof: None,
            sovereign_witnesses: Default::default(),
            execution_proof: None,
            execution_proof_cell: None,
            execution_proof_new_commitment: None,
            custom_program_proofs: None,
            effect_binding_proofs: Vec::new(),
            cross_effect_dependencies: Vec::new(),
            effect_witness_index_map: Vec::new(),
        };
        turn.fee = TurnExecutor::new(ComputronCosts::default()).estimate_cost(&turn);
        turn
    }

    fn exempt_costs() -> ComputronCosts {
        let mut costs = ComputronCosts::default();
        costs.coordination_exempt = true;
        costs
    }

    /// The unsigned estimate must equal the fee of the REALLY signed turn, for
    /// both cost models, several payload sizes and any nonce. This is the
    /// equality that lets `cmd_send` skip the estimate-only signature.
    #[test]
    fn unsigned_fee_estimate_equals_the_signed_turns_fee() {
        let clerk = AgentCipherclerk::from_seed([7u8; 64]);
        let cell = clerk.cell_id("default");
        let federation_id = [9u8; 32];
        let long = "x".repeat(1_000);
        for costs in [ComputronCosts::default(), exempt_costs()] {
            for payload in [
                "",
                "hi",
                "a chat-sized payload of some words",
                long.as_str(),
            ] {
                let fee = chat_fee(&clerk, costs.clone(), cell, "helm.chat", payload);
                for nonce in [0u64, 1, 41] {
                    let signed = build_chat_turn(
                        &clerk,
                        cell,
                        "helm.chat",
                        payload,
                        &federation_id,
                        nonce,
                        70,
                    );
                    assert!(matches!(
                        signed.call_forest.roots[0].action.authorization,
                        Authorization::HybridSignature { .. }
                    ));
                    assert_eq!(
                        fee,
                        TurnExecutor::new(costs.clone()).estimate_cost(&signed),
                        "exempt={} payload_len={} nonce={nonce}",
                        costs.coordination_exempt,
                        payload.len()
                    );
                }
            }
        }
        let paid = chat_fee(&clerk, ComputronCosts::default(), cell, "helm.chat", "hi");
        assert!(paid > 0, "the non-exempt fee must stay a real fee");
        assert_eq!(chat_fee(&clerk, exempt_costs(), cell, "helm.chat", "hi"), 0);
    }

    /// For a fixed key, federation, nonce and payload, the turn the new flow
    /// signs and submits is byte-identical to the one the old flow (sign once
    /// to estimate, then rebuild and sign again) signed and submitted.
    #[test]
    fn one_signed_build_is_byte_identical_to_the_old_estimate_then_rebuild_flow() {
        let clerk = AgentCipherclerk::from_seed([3u8; 64]);
        let cell = clerk.cell_id("default");
        let federation_id = [5u8; 32];
        let payload = "the same chat post under both flows";
        let (estimate_nonce, nonce) = (11u64, 12u64); // another sender raced in between
        let costs = ComputronCosts::default();
        let head = Some([4u8; 32]);

        // OLD: sign at the estimate nonce, estimate, then rebuild at the fresh nonce.
        let deadline = 70;
        let mut old = build_chat_turn(
            &clerk,
            cell,
            "helm.chat",
            payload,
            &federation_id,
            estimate_nonce,
            deadline,
        );
        old.fee = TurnExecutor::new(costs.clone()).estimate_cost(&old);
        let old_funding_fee = old.fee;
        old = build_chat_turn(
            &clerk,
            cell,
            "helm.chat",
            payload,
            &federation_id,
            nonce,
            deadline,
        );
        old.fee = TurnExecutor::new(costs.clone()).estimate_cost(&old);
        old.previous_receipt_hash = head;
        let old_signed = postcard::to_stdvec(&clerk.sign_turn(&old)).unwrap();

        // NEW: unsigned estimate, then the one signed build at the fresh nonce.
        let new_funding_fee = chat_fee(&clerk, costs.clone(), cell, "helm.chat", payload);
        let mut new = build_chat_turn(
            &clerk,
            cell,
            "helm.chat",
            payload,
            &federation_id,
            nonce,
            deadline,
        );
        new.fee = TurnExecutor::new(costs).estimate_cost(&new);
        new.previous_receipt_hash = head;
        let new_signed = postcard::to_stdvec(&clerk.sign_turn(&new)).unwrap();

        assert_eq!(
            old_funding_fee, new_funding_fee,
            "funding is sized identically"
        );
        assert_eq!(
            old_signed, new_signed,
            "the submitted SignedTurn bytes are identical"
        );
        assert_eq!(new.nonce, nonce);
    }

    #[test]
    fn existing_low_balance_cell_requests_six_send_horizon() {
        let cell = serde_json::json!({"found": true, "balance": 90});
        assert_eq!(
            funding_shortfall(&cell, 1_510, 9_060).unwrap(),
            (false, 8_970)
        );
    }

    #[test]
    fn affordable_burst_send_does_not_reopen_rate_limited_faucet() {
        let cell = serde_json::json!({"found": true, "balance": 3_490});
        assert_eq!(funding_shortfall(&cell, 1_510, 9_060).unwrap(), (false, 0));
    }

    #[test]
    fn absent_cell_receives_the_full_funding_target() {
        let cell = serde_json::json!({"found": false, "balance": 0});
        assert_eq!(
            funding_shortfall(&cell, 1_510, 9_060).unwrap(),
            (true, 9_060)
        );
    }

    #[test]
    fn negative_agent_balance_refuses_instead_of_masking_an_issuer_well() {
        let cell = serde_json::json!({"found": true, "balance": -1});
        let error = funding_shortfall(&cell, 1_510, 9_060)
            .unwrap_err()
            .to_string();
        assert!(
            error.contains("negative balance -1"),
            "unexpected error: {error}"
        );
    }

    /// An existing cell holding less than one chat turn's fee is topped up over
    /// HTTP by a real node, and the exact metered chat turn it could not afford
    /// then commits against that node's ledger.
    #[cfg(feature = "test-support")]
    #[tokio::test(flavor = "multi_thread", worker_threads = 2)]
    async fn low_balance_http_top_up_commits_and_enables_real_chat_turn() {
        use dregg_sdk_net::test_support::TestNode;

        let (node, recipient) = TestNode::genesis([0x11; 32], [2; 32], 90);
        let spawned = node.spawn().await;
        let cell_hex = hex::encode(recipient.0);
        let payload = b"This chat-sized send must fail before funding and commit after the HTTP faucet top-up.";
        let turn = real_chat_turn(recipient, payload);
        assert!(turn.fee > 90 && turn.fee < 9_060);
        let mut depleted = spawned.lock().await.ledger().clone();
        // At height 1: the turn's deadline is a block height, and an executor without one refuses
        // it as `DeadlineWithoutHeight`, which would make this pre-check pass for the wrong reason.
        let pre = TurnExecutor::new(ComputronCosts::default())
            .at_block_height(1)
            .execute(&turn, &mut depleted);
        assert!(
            !pre.is_committed(),
            "must-fail-pre: the depleted real ledger must reject this exact chat turn: {pre:?}"
        );

        let http = reqwest::Client::new();
        let outcome = ensure_cell(&http, spawned.base_url(), &cell_hex, 1_510, 9_060)
            .await
            .expect("existing low-balance cell must top up");
        assert!(outcome.topped_up);
        assert_eq!(outcome.balance, 9_060);
        let node = spawned.lock().await;
        assert_eq!(
            node.faucet_requests().len(),
            1,
            "the product path must call the faucet once"
        );
        assert_eq!(
            node.ledger().get(&recipient).unwrap().state.balance(),
            9_060,
            "the HTTP top-up must raise the real ledger balance"
        );
        let mut funded = node.ledger().clone();
        let result = TurnExecutor::new(ComputronCosts::default())
            .at_block_height(1)
            .execute(&turn, &mut funded);
        assert!(
            result.is_committed(),
            "the exact next metered chat turn must commit: {result:?}"
        );
    }

    /// The body carries no `public_key` at any amount: a key in it makes the
    /// dead key-bound cell on a solo node (see [`faucet_request`]).
    #[test]
    fn a_stub_materialization_carries_no_public_key() {
        let cell = "ab".repeat(32);
        for amount in [0, 5_000] {
            let body = faucet_request(&cell, amount);
            assert_eq!(
                body,
                serde_json::json!({ "recipient": cell, "amount": amount })
            );
        }
    }

    /// THE WIRING, against a real-executor node, with no committee and with a
    /// configured one: the materialization `ensure_cell` sends carries no
    /// `public_key`, and the cell the node is left holding is the zero-pk stub
    /// a first turn claims.
    /// `TestNode` mints the key-bound hosted cell when a key arrives, as a solo
    /// node does, so a key that reaches the wire fails the stub assertion too.
    #[cfg(feature = "test-support")]
    #[tokio::test(flavor = "multi_thread", worker_threads = 2)]
    async fn every_node_shape_receives_a_keyless_materialization() {
        use dregg_sdk_net::test_support::TestNode;

        let clerk = AgentCipherclerk::from_seed([0x5A; 64]);
        let cell = clerk.cell_id("default");
        let cell_hex = hex::encode(cell.as_bytes());
        for configured in [false, true] {
            let (node, _agent) = TestNode::genesis([0x11; 32], [0x22; 32], 0);
            let node = if configured {
                node.with_configured_committee([0x33; 32])
            } else {
                node
            };
            let spawned = node.spawn().await;
            let http = reqwest::Client::new();
            let outcome = ensure_cell(&http, spawned.base_url(), &cell_hex, 0, 0)
                .await
                .expect("materialize");
            assert!(outcome.materialized, "configured={configured}");
            let node = spawned.lock().await;
            assert_eq!(
                node.faucet_requests(),
                [serde_json::json!({ "recipient": cell_hex, "amount": 0 })],
                "configured={configured}: the node must receive exactly one keyless request"
            );
            assert_eq!(
                node.ledger().get(&cell).map(|c| *c.public_key()),
                Some([0u8; 32]),
                "configured={configured}: the node must hold a claimable zero-pk stub"
            );
        }
    }

    /// A rate-limited answer while this cell's grant is already in flight is not
    /// a failure: the client joins that grant by polling instead of asking twice.
    #[cfg(feature = "test-support")]
    #[tokio::test(flavor = "multi_thread", worker_threads = 2)]
    async fn rate_limited_duplicate_joins_in_flight_grant() {
        use dregg_sdk_net::test_support::{FaucetFault, TestNode};

        let (node, recipient) = TestNode::genesis([0x11; 32], [2; 32], 90);
        let spawned = node
            .with_faucet_fault(FaucetFault::RateLimitedWhileGrantInFlight)
            .spawn()
            .await;
        let cell_hex = hex::encode(recipient.0);
        let outcome = ensure_cell(
            &reqwest::Client::new(),
            spawned.base_url(),
            &cell_hex,
            1_510,
            9_060,
        )
        .await
        .expect("duplicate owner must join the in-flight grant");
        assert!(outcome.joined_in_flight);
        assert_eq!(outcome.balance, 9_060);
        assert_eq!(spawned.lock().await.faucet_requests().len(), 1);
    }

    // ── transfer: admission is not commitment ───────────────────────────────
    //
    // Every arm here drives `classify_commitment`, the one door `cmd_transfer`
    // asks "did THIS transfer commit?" through. They need no node: the fixtures
    // are the exact JSON shapes `GET /api/starbridge/receipts?turn_hash=..`
    // serves, whose fields come from `ReceiptInfo` with `#[serde(flatten)]`.

    const WANT: &str = "aa11bb22cc33dd44ee55ff6600778899aabbccddeeff00112233445566778899";
    const OTHER: &str = "ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff";
    const RECEIPT: &str = "1111111111111111111111111111111111111111111111111111111111111111";

    fn row(turn_hash: &str, finality: &str) -> serde_json::Value {
        serde_json::json!({
            "chain_index": 7,
            "chain_head": true,
            "receipt_hash": RECEIPT,
            "turn_hash": turn_hash,
            "agent": OTHER,
            "finality": finality,
            "effects_hash": RECEIPT,
        })
    }

    #[test]
    fn an_exact_receipt_at_final_is_the_commitment() {
        // UNCONDITIONAL POSITIVE, first: every refusal below must be a refusal
        // of something, not the behaviour of a reader that never says yes.
        assert_eq!(
            classify_commitment(WANT, &serde_json::json!([row(WANT, "final")]), false),
            Commitment::Committed {
                receipt_hash: RECEIPT.to_string(),
                chain_index: 7,
                finality: "final".to_string(),
            }
        );
    }

    #[test]
    fn an_admitted_turn_hash_with_no_receipt_is_never_commitment() {
        // The pole the whole verb exists for: the node handed back a turn hash
        // and nothing has committed. Pending, and Pending is not success.
        assert_eq!(
            classify_commitment(WANT, &serde_json::json!([]), true),
            Commitment::Pending
        );
    }

    #[test]
    fn a_tentative_receipt_commits_only_when_the_caller_accepted_that_level() {
        // Both directions in one arm, because the difference between them is
        // the caller's decision and nothing else about the input changes.
        assert_eq!(
            classify_commitment(WANT, &serde_json::json!([row(WANT, "tentative")]), false),
            Commitment::BelowFinality {
                finality: "tentative".to_string()
            }
        );
        assert_eq!(
            classify_commitment(WANT, &serde_json::json!([row(WANT, "tentative")]), true),
            Commitment::Committed {
                receipt_hash: RECEIPT.to_string(),
                chain_index: 7,
                finality: "tentative".to_string(),
            }
        );
    }

    #[test]
    fn a_receipt_for_another_turn_is_unreadable_not_pending() {
        // An exact-hash query that answers about a DIFFERENT turn is a broken
        // filter. Skipping the row would silently downgrade this reader to
        // "nothing committed yet" on a node that is not answering the question.
        let got = classify_commitment(WANT, &serde_json::json!([row(OTHER, "final")]), true);
        assert!(
            matches!(&got, Commitment::Unreadable(why) if why.contains(OTHER)),
            "{got:?}"
        );
    }

    #[test]
    fn a_finality_word_this_reader_does_not_know_is_unreadable_in_both_directions() {
        for word in ["provisional", "", "FINALIZED"] {
            let got = classify_commitment(WANT, &serde_json::json!([row(WANT, word)]), true);
            assert!(
                matches!(got, Commitment::Unreadable(_)),
                "finality '{word}' must be UNKNOWN, got {got:?}"
            );
        }
    }

    #[test]
    fn finality_is_read_case_and_space_insensitively() {
        assert_eq!(
            classify_commitment(WANT, &serde_json::json!([row(WANT, " Final ")]), false),
            Commitment::Committed {
                receipt_hash: RECEIPT.to_string(),
                chain_index: 7,
                finality: "final".to_string(),
            }
        );
    }

    #[test]
    fn an_uppercase_turn_hash_still_binds_to_this_transfer() {
        assert_eq!(
            classify_commitment(
                WANT,
                &serde_json::json!([row(&WANT.to_uppercase(), "final")]),
                false
            ),
            Commitment::Committed {
                receipt_hash: RECEIPT.to_string(),
                chain_index: 7,
                finality: "final".to_string(),
            }
        );
    }

    #[test]
    fn a_field_whose_value_is_the_answer_is_unreadable_when_malformed() {
        // Each of these is a field the node SENT in a shape this reader cannot
        // read, at a site with no next source to fall through to. Absent and
        // malformed are the same verdict here — UNKNOWN — and neither is
        // commitment.
        let cases: Vec<serde_json::Value> = vec![
            serde_json::json!([{"receipt_hash": RECEIPT, "chain_index": 7, "finality": "final"}]),
            serde_json::json!([{"turn_hash": 12, "receipt_hash": RECEIPT, "chain_index": 7, "finality": "final"}]),
            serde_json::json!([{"turn_hash": WANT, "receipt_hash": RECEIPT, "chain_index": 7}]),
            serde_json::json!([{"turn_hash": WANT, "receipt_hash": RECEIPT, "chain_index": 7, "finality": false}]),
            serde_json::json!([{"turn_hash": WANT, "chain_index": 7, "finality": "final"}]),
            serde_json::json!([{"turn_hash": WANT, "receipt_hash": "zz", "chain_index": 7, "finality": "final"}]),
            serde_json::json!([{"turn_hash": WANT, "receipt_hash": 1, "chain_index": 7, "finality": "final"}]),
            serde_json::json!([{"turn_hash": WANT, "receipt_hash": RECEIPT, "finality": "final"}]),
            serde_json::json!([{"turn_hash": WANT, "receipt_hash": RECEIPT, "chain_index": -1, "finality": "final"}]),
        ];
        for body in cases {
            let got = classify_commitment(WANT, &body, true);
            assert!(
                matches!(got, Commitment::Unreadable(_)),
                "{body} must be UNREADABLE, got {got:?}"
            );
        }
    }

    #[test]
    fn a_body_that_is_not_an_array_is_unreadable() {
        for body in [
            serde_json::json!({"error": "not found"}),
            serde_json::json!(null),
            serde_json::json!("[]"),
        ] {
            let got = classify_commitment(WANT, &body, true);
            assert!(
                matches!(got, Commitment::Unreadable(_)),
                "{body} must be UNREADABLE, got {got:?}"
            );
        }
    }

    #[test]
    fn two_rows_for_one_exact_hash_is_unreadable() {
        // A turn hash binds the agent and the nonce, so the chain cannot hold
        // two receipts for one. Taking the first would pick arbitrarily.
        let got = classify_commitment(
            WANT,
            &serde_json::json!([row(WANT, "final"), row(WANT, "final")]),
            true,
        );
        assert!(matches!(got, Commitment::Unreadable(_)), "{got:?}");
    }

    // ── transfer: the destination refusals ──────────────────────────────────

    #[test]
    fn a_destination_that_is_not_the_signers_own_cell_is_accepted() {
        assert_eq!(
            resolve_destination(&OTHER.to_uppercase(), WANT, "p").unwrap(),
            OTHER
        );
    }

    #[test]
    fn a_transfer_to_the_signers_own_cell_is_refused() {
        // `send`'s guard is the opposite shape and this is not its inverse:
        // both refuse a caller mistake, and neither decides authority.
        let e = resolve_destination(&WANT.to_uppercase(), WANT, "seat")
            .expect_err("a self-transfer must be refused");
        assert!(e.to_string().contains("own cell"), "{e}");
    }

    #[test]
    fn a_destination_that_is_not_a_32_byte_cell_is_refused() {
        for bad in ["", "aa", "nothex", &WANT[..62], &format!("{WANT}aa")] {
            assert!(
                resolve_destination(bad, OTHER, "seat").is_err(),
                "'{bad}' must be refused as a cell id"
            );
        }
    }

    // ── the exact-hash lookup `send` and `transfer` now share ───────────────
    //
    // `send` used to scan `GET /api/receipts`, which serves only the newest
    // FIFTY receipts, so a busy node pushed its own receipt out of the window
    // and the client reported a committed turn as unreceipted. That cap is the
    // NODE's (`receipt_infos_from_chain(&s, 50)`) and cannot be exercised from
    // this crate; what IS pinned here is the reader that replaced the scan.

    #[test]
    fn the_exact_receipt_for_this_turn_is_returned() {
        let body = serde_json::json!([row(WANT, "tentative")]);
        let got = exact_receipt(WANT, &body).expect("readable");
        assert_eq!(
            got.and_then(|r| r.get("turn_hash"))
                .and_then(|v| v.as_str()),
            Some(WANT)
        );
    }

    #[test]
    fn no_receipt_yet_is_not_an_error() {
        // The distinction the whole poll depends on: "not yet" must keep
        // waiting, and only a shape the reader cannot read may abort it.
        assert_eq!(exact_receipt(WANT, &serde_json::json!([])), Ok(None));
    }

    #[test]
    fn an_uppercase_turn_hash_is_still_this_turn() {
        let body = serde_json::json!([row(&WANT.to_uppercase(), "final")]);
        assert!(exact_receipt(WANT, &body).expect("readable").is_some());
    }

    #[test]
    fn an_unreadable_answer_is_an_error_and_never_not_yet() {
        // Each of these used to be indistinguishable from "no receipt yet",
        // which is how a broken answer became a thirty-second wait that ended
        // with the wrong reason attached.
        let cases: Vec<serde_json::Value> = vec![
            serde_json::json!([row(OTHER, "final")]),
            serde_json::json!([row(WANT, "final"), row(WANT, "final")]),
            serde_json::json!({"error": "not found"}),
            serde_json::json!(null),
            serde_json::json!([{"receipt_hash": RECEIPT, "finality": "final"}]),
            serde_json::json!([{"turn_hash": 12, "finality": "final"}]),
        ];
        for body in cases {
            assert!(
                exact_receipt(WANT, &body).is_err(),
                "{body} must be UNREADABLE, not Ok"
            );
        }
    }

    #[test]
    fn send_binds_its_confirmation_to_the_turn_IT_signed() {
        // THE DEFECT WIDENING THE LOOKUP MADE REACHABLE. Binding to the hash
        // the SERVER reported was always wrong; the old fifty-receipt window
        // hid most of it, because a response naming a HISTORICAL turn could
        // not be confirmed once that turn's receipt fell out of the window.
        // Searching the whole chain finds it, so the same wrong answer would
        // print success beside this turn's own topic and payload.
        //
        // `send` and `transfer` now ask the same question through the same
        // reader, so the sibling cannot drift from the cure again.
        assert_eq!(
            bind_admission(
                "transfer",
                WANT,
                &serde_json::json!({
                    "accepted": true, "turn_hash": WANT
                })
            ),
            Admission::Took
        );
        let got = bind_admission(
            "transfer",
            WANT,
            &serde_json::json!({
                "accepted": true, "turn_hash": OTHER
            }),
        );
        assert!(
            matches!(&got, Admission::Unknown(why)
                     if why.contains("is not the transfer this process signed")),
            "a historical or foreign turn hash must never confirm this send: {got:?}"
        );
        // And the receipt for that other turn is perfectly valid on its own,
        // which is exactly why the binding has to happen before the lookup.
        let body = serde_json::json!([row(OTHER, "tentative")]);
        assert!(exact_receipt(OTHER, &body).expect("readable").is_some());
        assert!(
            exact_receipt(WANT, &body).is_err(),
            "asking for THIS turn must not be answered by that one"
        );
    }

    #[test]
    fn the_reason_names_what_this_caller_signed() {
        // ONE READER SERVING TWO VERBS MUST NOT NAME ONLY ONE OF THEM. The
        // reason reaches the operator, and telling someone who ran `send`
        // that their TRANSFER was not bound describes an operation that did
        // not happen — a false lead at exactly the moment they are deciding
        // whether value moved.
        for (submitted, other) in [("send", "transfer"), ("transfer", "send")] {
            let foreign = bind_admission(
                submitted,
                WANT,
                &serde_json::json!({
                    "accepted": true, "turn_hash": OTHER
                }),
            );
            let hashless = bind_admission(
                submitted,
                WANT,
                &serde_json::json!({
                    "accepted": true
                }),
            );
            for got in [&foreign, &hashless] {
                let why = match got {
                    Admission::Unknown(why) => why,
                    _ => panic!("expected UNKNOWN, got {got:?}"),
                };
                assert!(
                    why.contains(submitted),
                    "the reason must name what THIS caller signed: {why}"
                );
                assert!(
                    !why.contains(other),
                    "and must not name the other verb: {why}"
                );
            }
        }
    }

    #[test]
    fn send_does_not_gate_on_finality_the_way_transfer_does() {
        // THE DELIBERATE ASYMMETRY, pinned so nobody "unifies" it later. An
        // EmitEvent moves no balance and a solo-mode node marks every receipt
        // tentative, so `send` reports finality and does not decide on it,
        // while `transfer` refuses tentative unless the caller asked for it.
        let tentative = serde_json::json!([row(WANT, "tentative")]);
        assert!(exact_receipt(WANT, &tentative).expect("readable").is_some());
        assert_eq!(
            classify_commitment(WANT, &tentative, false),
            Commitment::BelowFinality {
                finality: "tentative".to_string()
            }
        );
    }

    // ── the submit answer is bound to the hash THIS process signed ─────────

    #[test]
    fn the_node_taking_THIS_turn_is_admission() {
        // UNCONDITIONAL POSITIVE FIRST, and note what it is NOT: taking the
        // turn is the node saying it received it. Commitment is a receipt.
        assert_eq!(
            bind_admission(
                "transfer",
                WANT,
                &serde_json::json!({
                    "accepted": true, "turn_hash": WANT
                })
            ),
            Admission::Took
        );
        assert_eq!(
            bind_admission(
                "transfer",
                WANT,
                &serde_json::json!({
                    "accepted": true, "turn_hash": WANT.to_uppercase()
                })
            ),
            Admission::Took
        );
    }

    #[test]
    fn a_node_naming_ANOTHER_turn_is_UNKNOWN_never_admission() {
        // THE WRONG-OPERATION SUCCESS, at the line that decides it. Confirming
        // the hash the RESPONSE chose would find that other turn's perfectly
        // valid receipt and print it beside this transfer's amount.
        let got = bind_admission(
            "transfer",
            WANT,
            &serde_json::json!({
                "accepted": true, "turn_hash": OTHER
            }),
        );
        assert!(
            matches!(&got, Admission::Unknown(why)
                     if why.contains("is not the transfer this process signed")),
            "{got:?}"
        );
    }

    #[test]
    fn an_accepted_answer_with_no_binding_hash_is_UNKNOWN() {
        for verdict in [
            serde_json::json!({"accepted": true}),
            serde_json::json!({"accepted": true, "turn_hash": 12}),
            serde_json::json!({"accepted": true, "turn_hash": serde_json::Value::Null}),
        ] {
            assert!(
                matches!(
                    bind_admission("transfer", WANT, &verdict),
                    Admission::Unknown(_)
                ),
                "{verdict} must be UNKNOWN"
            );
        }
    }

    #[test]
    fn an_answer_that_decides_NEITHER_way_is_UNKNOWN_not_refusal() {
        // A missing or malformed `accepted` leaves this process unable to say
        // what the node did with bytes it may well have applied. Reading it as
        // a refusal is what invites the second transfer.
        for verdict in [
            serde_json::json!({}),
            serde_json::json!({"accepted": "yes", "turn_hash": WANT}),
            serde_json::json!({"turn_hash": WANT}),
        ] {
            assert!(
                matches!(
                    bind_admission("transfer", WANT, &verdict),
                    Admission::Unknown(_)
                ),
                "{verdict} must be UNKNOWN, never Refused"
            );
        }
    }

    #[test]
    fn a_refusal_THAT_NAMES_THIS_TURN_is_decided_and_carries_its_reason() {
        // MUST-MISS beside the UNKNOWN poles: this one the node DID decide
        // ABOUT THIS TURN, so it must not be reported as something that might
        // have committed. The node's reject path fills turn_hash before it
        // decides, so a real refusal names the turn it refused.
        assert_eq!(
            bind_admission(
                "transfer",
                WANT,
                &serde_json::json!({
                    "accepted": false, "turn_hash": WANT,
                    "error": "insufficient balance"
                })
            ),
            Admission::Refused("insufficient balance".to_string())
        );
        assert_eq!(
            bind_admission(
                "transfer",
                WANT,
                &serde_json::json!({
                    "accepted": false, "turn_hash": WANT.to_uppercase()
                })
            ),
            Admission::Refused("no reason given".to_string())
        );
    }

    #[test]
    fn a_refusal_that_names_NO_turn_or_ANOTHER_turn_is_UNKNOWN() {
        // THE NEGATIVE POLE OF THE IDENTITY RULE, and the oracle that used to
        // sit here asserted the opposite: a reply carrying no hash, or someone
        // else's, was reported as a decided refusal, so the caller was told
        // nothing moved on the strength of an answer that never named this
        // turn. Identity is established before the answer is trusted, in BOTH
        // directions.
        for verdict in [
            serde_json::json!({"accepted": false, "error": "insufficient balance"}),
            serde_json::json!({"accepted": false, "turn_hash": OTHER}),
            serde_json::json!({"accepted": false, "turn_hash": 12}),
        ] {
            assert!(
                matches!(
                    bind_admission("transfer", WANT, &verdict),
                    Admission::Unknown(_)
                ),
                "{verdict} names no evidence about this turn, so it is UNKNOWN"
            );
        }
    }

    #[test]
    fn a_healthy_repeat_install_is_not_a_missing_export() {
        // INSTALL IS ONCE PER PROCESS, so every call after the first answers
        // AlreadyInstalled — which the outcome's own docs call healthy. Reading
        // only Installed as healthy meant that on a GOOD archive the first arm
        // ran and every later one skipped with a missing-export reason that was
        // false, so at most one composed control could ever execute.
        use dregg_sdk::{MlDsaKeygenCoreRealInstall as K, MlDsaSignCoreRealInstall as S};
        for sign in [S::Installed, S::AlreadyInstalled] {
            for keygen in [K::Installed, K::AlreadyInstalled] {
                assert!(
                    cores_are_healthy(sign, keygen),
                    "{sign:?}/{keygen:?} is a healthy verified producer"
                );
            }
        }
        // MUST-MISS: only a genuinely absent export is unhealthy, and it must
        // be unhealthy whichever side is missing.
        for (sign, keygen) in [
            (S::ExportAbsent, K::Installed),
            (S::Installed, K::ExportAbsent),
            (S::ExportAbsent, K::ExportAbsent),
            (S::ExportAbsent, K::AlreadyInstalled),
        ] {
            assert!(
                !cores_are_healthy(sign, keygen),
                "{sign:?}/{keygen:?} cannot sign a turn"
            );
        }
    }

    #[test]
    fn every_post_submit_unknown_carries_the_reread_and_the_warning() {
        // The guidance is the product here: a nonzero exit that does not say
        // this is the exit a caller resubmits on.
        let url = "http://node/api/starbridge/receipts?turn_hash=abc";
        let e = unknown_after_submit(
            "the answer was lost".to_string(),
            Submitted::Transfer { amount: 100 },
            url,
        );
        let text = e.to_string();
        assert!(text.contains("UNKNOWN, not a refusal"), "{text}");
        assert!(text.contains("the transfer may have committed"), "{text}");
        assert!(text.contains("Do NOT resubmit"), "{text}");
        assert!(text.contains("moves 100 again"), "{text}");
        assert!(text.contains("starbridge/receipts?turn_hash=abc"), "{text}");
        // A send moves no value, and still must not be resent blind: it pays.
        let text = unknown_after_submit("the answer was lost".to_string(), Submitted::Send, url)
            .to_string();
        assert!(text.contains("the send may have committed"), "{text}");
        assert!(text.contains("Do NOT resubmit"), "{text}");
        assert!(text.contains("pays its fee again"), "{text}");
        assert!(text.contains("starbridge/receipts?turn_hash=abc"), "{text}");
    }

    #[test]
    fn the_passphrase_is_read_once_from_a_descriptor_or_a_file_minus_one_newline() {
        use std::os::fd::AsRawFd;
        let dir = tempfile::TempDir::new().expect("tempdir");
        let write = |name: &str, bytes: &[u8]| {
            let path = dir.path().join(name);
            std::fs::write(&path, bytes).unwrap();
            path.to_string_lossy().into_owned()
        };
        // One trailing newline goes; inner and leading spaces, and a second
        // newline, are the passphrase.
        let spaced = write("spaced", b" pass phrase \n");
        assert_eq!(
            read_passphrase_file(&spaced).unwrap().as_str(),
            " pass phrase "
        );
        assert_eq!(
            read_passphrase_file(&write("crlf", b"pw\r\n"))
                .unwrap()
                .as_str(),
            "pw"
        );
        assert_eq!(
            read_passphrase_file(&write("two", b"pw\n\n"))
                .unwrap()
                .as_str(),
            "pw\n"
        );
        assert_eq!(
            read_passphrase_file(&write("bare", b"pw"))
                .unwrap()
                .as_str(),
            "pw"
        );
        // Empty, newline-only, non-UTF-8 and absent are errors, never "no passphrase".
        for (name, bytes) in [
            ("empty", &b""[..]),
            ("newline", b"\n"),
            ("binary", b"\xff\xfe"),
        ] {
            assert!(read_passphrase_file(&write(name, bytes)).is_err(), "{name}");
        }
        assert!(read_passphrase_file(&dir.path().join("absent").to_string_lossy()).is_err());

        // The same bytes through an open descriptor.
        let open = std::fs::File::open(&spaced).unwrap();
        assert_eq!(
            read_passphrase_fd(open.as_raw_fd() as u32)
                .unwrap()
                .as_str(),
            " pass phrase "
        );
        drop(open);
        // A descriptor that is not open is an error.
        assert!(read_passphrase_fd(1_000_000).is_err());
    }

    #[test]
    fn a_passphrase_on_argv_is_refused_without_being_echoed() {
        let argv = ["--passphrase", "hunter2-secret", "hello"]
            .map(String::from)
            .to_vec();
        let e = match parse_flags(argv) {
            Ok(_) => panic!("--passphrase must be refused, not parsed"),
            Err(e) => e.to_string(),
        };
        assert!(e.contains("--passphrase-fd"), "{e}");
        assert!(
            !e.contains("hunter2-secret"),
            "the refusal must not echo the passphrase: {e}"
        );
        let ok = parse_flags(["--passphrase-fd", "3"].map(String::from).to_vec()).unwrap();
        assert_eq!(ok.passphrase_fd, Some(3));
        assert!(parse_flags(["--passphrase-fd", "x"].map(String::from).to_vec()).is_err());
        assert!(
            USAGE.contains("DEPRECATED"),
            "the help must carry the deprecation"
        );
        assert!(USAGE.contains("--passphrase-fd N"));
    }

    #[test]
    fn a_secret_joined_to_its_option_is_refused_without_being_echoed() {
        for word in ["--token=pineapple", "--passphrase=pineapple"] {
            let e = match parse_flags(["hello", word].map(String::from).to_vec()) {
                Ok(f) => panic!("refused, not payload: {} words", f.rest.len()),
                Err(e) => e.to_string(),
            };
            assert!(
                !e.contains("pineapple"),
                "the refusal echoed the value: {e}"
            );
        }
    }

    #[test]
    fn double_dash_ends_the_options() {
        let argv = ["--topic", "t", "--", "--verbose", "--token", "word"];
        let f = parse_flags(argv.map(String::from).to_vec()).unwrap();
        assert_eq!(f.topic, "t");
        assert_eq!(f.rest, ["--verbose", "--token", "word"]);
    }

    #[test]
    fn an_ordinary_payload_is_taken_as_written() {
        let argv = ["hello", "-", "a=b", "x--y"];
        let f = parse_flags(argv.map(String::from).to_vec()).unwrap();
        assert_eq!(f.rest, argv);
    }

    #[test]
    fn a_bearer_on_argv_is_refused_without_being_echoed() {
        let argv = ["send", "--token", "s3cret-bearer", "hello"]
            .map(String::from)
            .to_vec();
        let e = match parse_flags(argv[1..].to_vec()) {
            Ok(_) => panic!("--token must be refused, not parsed"),
            Err(e) => e.to_string(),
        };
        assert!(e.contains("--token-file"), "{e}");
        assert!(
            !e.contains("s3cret-bearer"),
            "the refusal must not echo the bearer: {e}"
        );
    }

    #[test]
    fn the_bearer_file_is_read_trimmed_and_an_empty_one_is_an_error() {
        let dir = tempfile::TempDir::new().expect("tempdir");
        let good = dir.path().join("bearer");
        std::fs::write(&good, "  abc123\n").unwrap();
        assert_eq!(read_token_file(good.to_str().unwrap()).unwrap(), "abc123");
        let empty = dir.path().join("empty");
        std::fs::write(&empty, "\n").unwrap();
        assert!(read_token_file(empty.to_str().unwrap()).is_err());
        assert!(read_token_file(dir.path().join("absent").to_str().unwrap()).is_err());
    }

    #[test]
    fn both_verbs_stamp_the_deadline_they_are_given() {
        let clerk = AgentCipherclerk::from_seed([9u8; 64]);
        let cell = clerk.cell_id("default");
        let chat = build_chat_turn(&clerk, cell, "t", "p", &[1u8; 32], 0, 1_064);
        assert_eq!(chat.valid_until, Some(1_064));
        let transfer =
            build_transfer_turn(&clerk, cell, CellId([7u8; 32]), 5, &[1u8; 32], 0, 1_064);
        assert_eq!(transfer.valid_until, Some(1_064));
    }

    // ── the composed transfer path, against a real-executor node ────────────
    //
    // The two roots below live in cmd_transfer's COMPOSITION and no helper
    // test can reach them: one is which hash the confirmation binds to, the
    // other is how an exit after the POST is reported. Both need a submission
    // and a poll, so these arms drive `cmd_transfer` against
    // `test_support::TestNode`, which executes the turn with the real executor
    // and serves the whole path (/status, the cell, the faucet, /turns/submit,
    // the exact-hash receipt query). A `SubmitFault` makes the node answer
    // wrongly in exactly one place; everything else stays the node's real
    // answer. DREGG_HOME points the profile loader at a temp identity so no
    // real key is touched.

    #[cfg(feature = "test-support")]
    mod composed {
        use dregg_sdk_net::test_support::{SubmitFault, TestNode};

        use super::*;

        const PROFILE: &str = "hc2-transfer-test";

        // DREGG_HOME AND DREGG_PROFILE ARE PROCESS-GLOBAL, so the composed arms
        // are serialized: cargo runs tests on threads, and two of them setting
        // the same variables would make each one read the other's identity.
        static ENV: std::sync::Mutex<()> = std::sync::Mutex::new(());

        /// A running `TestNode` holding the temp profile's funded cell, with
        /// the env seams held. Fields drop in order: the env is restored, the
        /// home removed, the lock released.
        struct World {
            spawned: dregg_sdk_net::test_support::SpawnedNode,
            token_file: std::path::PathBuf,
            clerk: AgentCipherclerk,
            _env: EnvRestore,
            home: tempfile::TempDir,
            _held: std::sync::MutexGuard<'static, ()>,
        }

        impl World {
            /// `None` only when the verified cores are absent and the Lean gate
            /// was explicitly disarmed, as `run_transfer` documents.
            async fn new(
                what: &str,
                configure: impl FnOnce(TestNode) -> TestNode,
            ) -> Option<World> {
                let held = ENV.lock().unwrap_or_else(|e| e.into_inner());
                let sign = dregg_sdk::install_verified_mldsa_sign_core_real();
                let keygen = dregg_sdk::install_verified_mldsa_keygen_core_real();
                dregg_sdk::install_verified_mldsa_verify_core();
                if !dregg_lean_ffi::demand_lean(cores_are_healthy(sign, keygen), what) {
                    return None;
                }
                let home = tempfile::TempDir::new().expect("temp DREGG_HOME");
                std::fs::create_dir_all(home.path().join("profiles")).expect("profiles dir");
                let env = EnvRestore::set(&[
                    ("DREGG_HOME", home.path().as_os_str()),
                    ("DREGG_PROFILE", std::ffi::OsStr::new(PROFILE)),
                ]);
                dregg_sdk::profiles::create(PROFILE).expect("create the temp profile");
                let token_file = home.path().join("bearer");
                std::fs::write(&token_file, "test-bearer\n").expect("write the bearer file");
                let clerk = dregg_sdk::profiles::load(PROFILE).expect("load the temp profile");
                let (mut node, _) = TestNode::genesis([0x11; 32], [0x22; 32], 0);
                node.seed_open_cell(clerk.public_key().0, 1_000_000);
                let spawned = configure(node).spawn().await;
                Some(World {
                    spawned,
                    token_file,
                    clerk,
                    _env: env,
                    home,
                    _held: held,
                })
            }

            fn flags(&self, topic: &str, payload: &str) -> Flags {
                Flags {
                    node_url: self.spawned.base_url().trim_end_matches('/').to_string(),
                    profile: Some(PROFILE.to_string()),
                    token_file: Some(self.token_file.to_string_lossy().into_owned()),
                    topic: topic.to_string(),
                    rest: vec![payload.to_string()],
                    ..Flags::defaults()
                }
            }

            fn path(&self, name: &str) -> String {
                self.home.path().join(name).to_string_lossy().into_owned()
            }

            /// `send` the payload, writing the witness; the witness path.
            async fn send_with_witness(&self, topic: &str, payload: &str, name: &str) -> String {
                let witness = self.path(name);
                let mut flags = self.flags(topic, payload);
                flags.witness_out = Some(witness.clone());
                cmd_send(flags).await.expect("the honest send commits");
                witness
            }

            fn verify_flags(&self, topic: &str, payload: &str, witness: &str) -> Flags {
                let mut flags = self.flags(topic, payload);
                flags.witness = Some(witness.to_string());
                flags
            }
        }

        /// Run on a host with the verified ML-DSA archive, with
        /// DREGG_TEST_REQUIRE_LEAN=1. This counts actual HTTP POSTs.
        #[cfg(unix)]
        #[tokio::test]
        async fn daemon_composed_one_post_proofs_exact_retry_and_interrupted_window() {
            use tokio::io::{AsyncBufReadExt, AsyncWriteExt};
            async fn connect(socket: &str) -> tokio::net::UnixStream {
                tokio::time::timeout(std::time::Duration::from_secs(10), async {
                    loop {
                        if let Ok(stream) = tokio::net::UnixStream::connect(socket).await {
                            return stream;
                        }
                        tokio::time::sleep(std::time::Duration::from_millis(10)).await;
                    }
                })
                .await
                .expect("daemon socket becomes available")
            }
            async fn rpc(socket: &str, id: &str) -> serde_json::Value {
                tokio::time::timeout(std::time::Duration::from_secs(40), async {
                    let mut stream = connect(socket).await;
                    let request =
                        serde_json::json!({"id":id,"topic":"document","digest":"11".repeat(32)});
                    stream
                        .write_all(format!("{request}\n").as_bytes())
                        .await
                        .unwrap();
                    let mut response = String::new();
                    tokio::io::BufReader::new(stream)
                        .read_line(&mut response)
                        .await
                        .unwrap();
                    serde_json::from_str(&response).unwrap()
                })
                .await
                .expect("daemon response")
            }
            fn start(flags: Flags) -> tokio::task::JoinHandle<std::result::Result<(), String>> {
                tokio::task::spawn_local(async move {
                    signer_daemon::run(flags).await.map_err(|e| e.to_string())
                })
            }
            let Some(world) = World::new("verified ML-DSA cores (daemon composed)", |n| n).await
            else {
                return skipped("daemon composed requires verified signing cores");
            };
            let socket = world.path("daemon.sock");
            let mut flags = world.flags("anchors", "");
            flags.rest.clear();
            flags.socket = Some(socket.clone());
            flags.max_batch = 2;
            flags.batch_window_ms = 500;
            tokio::task::LocalSet::new().run_until(async {
                let task = start(flags.clone());
                let (a,b) = tokio::join!(rpc(&socket,"first"),rpc(&socket,"second"));
                assert_eq!(a["outcome"],"receipted"); assert_eq!(b["outcome"],"receipted");
                assert_eq!(a["turn_hash"],b["turn_hash"]); assert_ne!(a["leaf_index"],b["leaf_index"]);
                {
                    let node = world.spawned.lock().await;
                    assert_eq!(node.submit_requests(),1); assert_eq!(node.receipts().len(),1);
                    assert_eq!(node.receipts()[0].emitted_events.len(),1);
                }
                for (i,response) in [&a,&b].into_iter().enumerate() {
                    let path = world.path(&format!("proof-{i}.json"));
                    std::fs::write(&path,serde_json::to_vec(&response["merkle_proof"]).unwrap()).unwrap();
                    let mut verify = world.verify_flags("anchors","",response["witness"].as_str().unwrap());
                    verify.rest.clear(); verify.merkle_proof = Some(path); verify.offline = true;
                    assert_eq!(verify_anchor(&verify).await.unwrap()["binds"],true);
                }
                assert_eq!(rpc(&socket,"first").await,a);
                assert_eq!(world.spawned.lock().await.submit_requests(),1);
                task.abort(); let _ = task.await;
                let mut pending_flags = flags.clone(); pending_flags.batch_window_ms = 60_000;
                let task = start(pending_flags);
                assert_eq!(rpc(&socket,"second").await,b);
                let mut pending = connect(&socket).await;
                let request = serde_json::json!({"id":"pending","topic":"document","digest":"11".repeat(32)});
                pending.write_all(format!("{request}\n").as_bytes()).await.unwrap();
                let journal = profiles::profiles_dir().join(format!("daemon-{}",hex::encode(world.clerk.public_key().0))).join("journal.json");
                tokio::time::timeout(std::time::Duration::from_secs(5), async {
                    loop {
                        let stored:serde_json::Value = serde_json::from_slice(&std::fs::read(&journal).unwrap()).unwrap();
                        if stored.get("pending").is_some() { break; }
                        tokio::time::sleep(std::time::Duration::from_millis(10)).await;
                    }
                }).await.expect("pending request reaches durable journal");
                task.abort(); let _ = task.await; drop(pending);
                let task = start(flags);
                assert_eq!(rpc(&socket,"pending").await["outcome"],"undecided");
                assert_eq!(rpc(&socket,"new-batch").await["error"],"profile-has-undecided-batch");
                assert_eq!(world.spawned.lock().await.submit_requests(),1);
                task.abort(); let _ = task.await;
            }).await;
            world.spawned.shutdown();
        }

        const COMMITTEE: [[u8; 32]; 2] = [[0xC1; 32], [0xC2; 32]];

        fn committee_file(
            world: &World,
            name: &str,
            seeds: &[[u8; 32]],
            federation: [u8; 32],
        ) -> String {
            let path = world.path(name);
            let keys: Vec<String> = seeds
                .iter()
                .map(|s| hex::encode(dregg_types::SigningKey::from_bytes(s).public_key().0))
                .collect();
            std::fs::write(
                &path,
                serde_json::json!({
                    "federation_id": hex::encode(federation),
                    "threshold": seeds.len(),
                    "ed25519": keys,
                })
                .to_string(),
            )
            .expect("write the committee file");
            path
        }

        #[tokio::test(flavor = "multi_thread", worker_threads = 2)]
        async fn a_sent_payload_is_verified_against_the_committee_by_a_third_party() {
            let Some(world) = World::new("the verified ML-DSA cores (verify-anchor)", |n| {
                n.with_anchor_committee(&COMMITTEE)
            })
            .await
            else {
                return skipped("the committee-verified anchor positive");
            };
            let witness = world
                .send_with_witness("helm.chat", "row digest 1", "w1")
                .await;
            let fed = world.spawned.fed_id();

            // THE POSITIVE, at full strength: the auditor's own roster.
            let mut flags = world.verify_flags("helm.chat", "row digest 1", &witness);
            flags.committee = Some(committee_file(&world, "committee", &COMMITTEE, fed));
            flags.require_committee = true;
            let out = verify_anchor(&flags)
                .await
                .expect("the honest anchor verifies");
            assert_eq!(out["binds"], true);
            assert_eq!(out["finalized"], "committee-verified");
            assert_eq!(out["committee"]["signers"], 2);
            let receipts = world.spawned.lock().await.receipts().to_vec();
            assert_eq!(receipts.len(), 1);
            assert_eq!(out["turn_hash"], hex::encode(receipts[0].turn_hash));
            assert_eq!(out["receipt_hash"], hex::encode(receipts[0].receipt_hash()));
            assert_eq!(out["committee"]["receipt_hash"], out["receipt_hash"]);

            // The auditor holding the turn hash from its row: same answer; a
            // different hash is refused before the node is asked.
            flags.turn_hash = Some(hex::encode(receipts[0].turn_hash));
            verify_anchor(&flags).await.expect("the held hash matches");
            flags.turn_hash = Some("ab".repeat(32));
            let e = verify_anchor(&flags).await.unwrap_err().to_string();
            assert!(e.contains("not the expected turn"), "{e}");
            flags.turn_hash = None;

            // WITHOUT A ROSTER OF ITS OWN the checker reports the node's word,
            // even though the served anchor verified against the served roster.
            let mut unrostered = world.verify_flags("helm.chat", "row digest 1", &witness);
            let out = verify_anchor(&unrostered).await.expect("verifies");
            assert_eq!(out["finalized"], "node-asserted");
            assert_eq!(out["committee"]["verified"], true);
            assert_eq!(out["committee"]["roster"], "the roster the node served");

            // ANOTHER PAYLOAD OR TOPIC under the same witness is refused offline.
            unrostered.rest = vec!["row digest 2".to_string()];
            let e = verify_anchor(&unrostered).await.unwrap_err().to_string();
            assert!(e.contains("no action of the witness turn emits"), "{e}");
            let other_topic = world.verify_flags("helm.chat2", "row digest 1", &witness);
            assert!(verify_anchor(&other_topic).await.is_err());

            // A ROSTER THE SIGNERS ARE NOT IN, or one for another federation.
            let mut strangers = world.verify_flags("helm.chat", "row digest 1", &witness);
            strangers.committee = Some(committee_file(
                &world,
                "strangers",
                &[[0xD1; 32], [0xD2; 32]],
                fed,
            ));
            let e = verify_anchor(&strangers).await.unwrap_err().to_string();
            assert!(e.contains("does not verify against the committee"), "{e}");
            strangers.committee = Some(committee_file(&world, "elsewhere", &COMMITTEE, [0xFE; 32]));
            let e = verify_anchor(&strangers).await.unwrap_err().to_string();
            assert!(e.contains("does not verify against the committee"), "{e}");

            // A WITNESS FOR A TURN THE NODE NEVER COMMITTED binds offline and
            // is not finalized.
            let head = Head::fetch(
                &NodeHttpClient::new(world.spawned.base_url()),
                &world.clerk.cell_id("default"),
            )
            .await
            .unwrap();
            let unsent = prepare_send(&world.clerk, &head, "helm.chat", "never sent").unwrap();
            let unsent_path = world.path("unsent");
            std::fs::write(&unsent_path, &unsent.bytes).unwrap();
            let mut never = world.verify_flags("helm.chat", "never sent", &unsent_path);
            let e = verify_anchor(&never).await.unwrap_err().to_string();
            assert!(e.contains("holds no receipt for that turn"), "{e}");
            never.offline = true;
            let out = verify_anchor(&never)
                .await
                .expect("the binding alone holds offline");
            assert_eq!(out["finalized"], "not-checked");
            assert_eq!(out["turn_hash"], hex::encode(unsent.turn_hash));
            world.spawned.shutdown();
        }

        #[tokio::test(flavor = "multi_thread", worker_threads = 2)]
        async fn a_node_that_attests_nothing_gives_only_its_word() {
            let Some(world) = World::new("the verified ML-DSA cores (verify-anchor)", |n| n).await
            else {
                return skipped("the node-asserted anchor level");
            };
            let witness = world
                .send_with_witness("helm.chat", "row digest 1", "w1")
                .await;
            let mut flags = world.verify_flags("helm.chat", "row digest 1", &witness);
            let out = verify_anchor(&flags)
                .await
                .expect("the receipt row is there");
            assert_eq!(out["finalized"], "node-asserted");
            assert_eq!(out["committee"]["verified"], false);
            assert!(
                out["committee"]["unavailable"]
                    .as_str()
                    .unwrap()
                    .contains("no_attestation"),
                "{out}"
            );
            // Asking for the committee's signature must not be satisfied by it.
            flags.committee = Some(committee_file(
                &world,
                "committee",
                &COMMITTEE,
                world.spawned.fed_id(),
            ));
            flags.require_committee = true;
            let e = verify_anchor(&flags).await.unwrap_err().to_string();
            assert!(e.contains("--require-committee"), "{e}");
            assert!(e.contains("the node's word"), "{e}");
            // The witness file is written once.
            let mut again = world.flags("helm.chat", "row digest 2");
            again.witness_out = Some(witness);
            let e = cmd_send(again).await.unwrap_err().to_string();
            assert!(e.contains("must not already exist"), "{e}");
            assert_eq!(
                world.spawned.lock().await.receipts().len(),
                1,
                "a send that cannot write its witness submits nothing"
            );
            world.spawned.shutdown();
        }

        fn transfer_flags(url: &str, to: &str, token_file: &std::path::Path) -> Flags {
            Flags {
                node_url: url.trim_end_matches('/').to_string(),
                profile: Some(PROFILE.to_string()),
                token_file: Some(token_file.to_string_lossy().into_owned()),
                topic: "client-sign".to_string(),
                to: Some(to.to_string()),
                fund: 5000,
                amount: Some(100),
                accept_tentative: true,
                ..Flags::defaults()
            }
        }

        /// The process-global env seams one composed arm sets, restored to what
        /// they were when the arm ends, however it ends.
        struct EnvRestore(Vec<(&'static str, Option<std::ffi::OsString>)>);

        impl EnvRestore {
            fn set(vars: &[(&'static str, &std::ffi::OsStr)]) -> Self {
                let saved = vars
                    .iter()
                    .map(|(k, _)| (*k, std::env::var_os(k)))
                    .collect();
                for (k, v) in vars {
                    // SAFETY: every arm that touches these variables holds `ENV`.
                    unsafe { std::env::set_var(k, v) };
                }
                EnvRestore(saved)
            }
        }

        impl EnvRestore {
            /// Remove `vars` for the guard's lifetime, restoring them after.
            fn unset(vars: &[&'static str]) -> Self {
                let saved = vars.iter().map(|k| (*k, std::env::var_os(k))).collect();
                for k in vars {
                    // SAFETY: every arm that touches these variables holds `ENV`.
                    unsafe { std::env::remove_var(k) };
                }
                EnvRestore(saved)
            }
        }

        impl Drop for EnvRestore {
            fn drop(&mut self) {
                for (k, v) in &self.0 {
                    // SAFETY: still under `ENV`; the guard drops before the lock.
                    unsafe {
                        match v {
                            Some(v) => std::env::set_var(k, v),
                            None => std::env::remove_var(k),
                        }
                    }
                }
            }
        }

        /// The whole composed run against a `TestNode` holding the profile's
        /// funded cell and an open destination, with the process-global env
        /// seams held for the duration. `None` only when the verified cores are
        /// absent AND the Lean gate was explicitly disarmed; armed (the
        /// default, or `DREGG_TEST_REQUIRE_LEAN=1`), an absent core PANICS,
        /// because an arm that returns early reports `ok` having run nothing.
        async fn run_transfer(fault: Option<SubmitFault>) -> Option<Result<()>> {
            let _held = ENV.lock().unwrap_or_else(|e| e.into_inner());
            // The same install `main` performs, keygen included: creating the
            // temp identity below IS a keygen.
            let sign = dregg_sdk::install_verified_mldsa_sign_core_real();
            let keygen = dregg_sdk::install_verified_mldsa_keygen_core_real();
            dregg_sdk::install_verified_mldsa_verify_core();
            if !dregg_lean_ffi::demand_lean(
                cores_are_healthy(sign, keygen),
                "the verified ML-DSA sign and keygen cores (the composed transfer arms sign a turn)",
            ) {
                return None;
            }
            // Declared before the env guard so the directory outlives the
            // restore and is removed when the arm ends.
            let home = tempfile::TempDir::new().expect("temp DREGG_HOME");
            std::fs::create_dir_all(home.path().join("profiles")).expect("profiles dir");
            let _env = EnvRestore::set(&[
                ("DREGG_HOME", home.path().as_os_str()),
                ("DREGG_PROFILE", std::ffi::OsStr::new(PROFILE)),
            ]);
            dregg_sdk::profiles::create(PROFILE).expect("create the temp profile");
            let token_file = home.path().join("bearer");
            std::fs::write(&token_file, "test-bearer\n").expect("write the bearer file");
            let clerk = dregg_sdk::profiles::load(PROFILE).expect("load the temp profile");

            let (mut node, _) = TestNode::genesis([0x11; 32], [0x22; 32], 0);
            node.seed_open_cell(clerk.public_key().0, 1_000_000);
            let to = node.seed_open_cell([0x55; 32], 0);
            let stranger = AgentCipherclerk::from_seed([0x5B; 64]);
            let stranger_cell = node.seed_open_cell(stranger.public_key().0, 1_000_000);
            let spawned = node.spawn().await;

            // A STRANGER COMMITS FIRST, so the node-wide tip is another agent's
            // receipt while this profile's own head is still `None`. TestNode
            // admits a turn only on its agent's own head, as the node does, so
            // a client that threads the tip (#87) is refused "receipt chain
            // mismatch" and the honest arm goes red.
            NodeHttpClient::new(spawned.base_url())
                .submit_turn(
                    &stranger,
                    stranger_cell,
                    "status",
                    vec![Effect::EmitEvent {
                        cell: stranger_cell,
                        event: Event {
                            topic: symbol("status"),
                            data: vec![],
                        },
                    }],
                    &spawned.fed_id(),
                )
                .await
                .expect("the stranger's own turn commits");
            {
                let node = spawned.lock().await;
                assert_eq!(
                    node.receipts().len(),
                    1,
                    "the tip is the stranger's receipt"
                );
                assert_eq!(
                    node.agent_receipt_head(&clerk.cell_id("default")),
                    None,
                    "the profile has committed nothing"
                );
            }
            if let Some(fault) = fault {
                spawned.shared().lock().await.set_submit_fault(fault);
            }
            let flags = transfer_flags(spawned.base_url(), &hex::encode(to.0), &token_file);
            let out = cmd_transfer(flags).await;
            spawned.shutdown();
            Some(out)
        }

        /// Reached only when the Lean gate was explicitly disarmed
        /// (`DREGG_TEST_ALLOW_MISSING_LEAN=1` or `DREGG_TEST_REQUIRE_LEAN=0`) on a
        /// build without the verified cores. Says which property went unexercised.
        fn skipped(what: &str) {
            eprintln!(
                "SKIPPED {what}: this build's linked archive exports no verified \
                 ML-DSA core and the Lean gate is disarmed, so this arm ran nothing. \
                 Its `ok` is not evidence."
            );
        }

        /// `prepare_send` straight to a file, for arms that need several
        /// prepared turns without going through the verb each time.
        fn prepared_file(
            world: &World,
            head: &Head,
            payload: &str,
            name: &str,
        ) -> (String, String) {
            let prepared = prepare_send(&world.clerk, head, "helm.chat", payload).unwrap();
            let path = world.path(name);
            std::fs::write(&path, &prepared.bytes).unwrap();
            (path, hex::encode(prepared.turn_hash))
        }

        async fn head_of(world: &World) -> Head {
            Head::fetch(
                &NodeHttpClient::new(world.spawned.base_url()),
                &world.clerk.cell_id("default"),
            )
            .await
            .expect("the node serves the head")
        }

        fn submit_flags(world: &World, prepared: &str) -> Flags {
            let mut flags = world.flags("unused", "unused");
            flags.rest.clear();
            flags.prepared = Some(prepared.to_string());
            flags
        }

        #[tokio::test(flavor = "multi_thread", worker_threads = 2)]
        async fn prepared_bytes_commit_as_the_prepared_turn_hash_and_at_most_once() {
            let Some(world) = World::new("the verified ML-DSA cores (prepare/submit)", |n| n).await
            else {
                return skipped("the prepare-then-submit positive");
            };
            let head = head_of(&world).await;
            let head_path = world.path("head.json");
            std::fs::write(&head_path, head.to_json().to_string()).unwrap();

            // PREPARE FROM A HEAD FILE USES NO NETWORK: the node URL is a dead
            // port, and the bytes are exactly the pure function's.
            let out_path = world.path("p1");
            let mut prepare = world.flags("helm.chat", "row digest 1");
            prepare.node_url = "http://127.0.0.1:9".to_string();
            prepare.head_file = Some(head_path);
            prepare.out = Some(out_path.clone());
            cmd_prepare(prepare.clone())
                .await
                .expect("prepare from a head file needs no node");
            let expected = prepare_send(&world.clerk, &head, "helm.chat", "row digest 1").unwrap();
            assert_eq!(std::fs::read(&out_path).unwrap(), expected.bytes);
            let turn_hash = hex::encode(expected.turn_hash);
            assert!(
                world.spawned.lock().await.receipts().is_empty(),
                "prepare submits nothing"
            );
            // A second prepare to the same file is refused: the bytes a caller
            // bound a hash to are not replaced.
            let e = cmd_prepare(prepare).await.unwrap_err().to_string();
            assert!(e.contains("must not already exist"), "{e}");

            // A HASH THE CALLER DID NOT BIND is refused before the node is asked.
            let mut wrong = submit_flags(&world, &out_path);
            wrong.node_url = "http://127.0.0.1:9".to_string();
            wrong.turn_hash = Some("ab".repeat(32));
            let e = submit_prepared(&wrong).await.unwrap_err().to_string();
            assert!(
                e.contains(&turn_hash) && e.contains("nothing was submitted"),
                "{e}"
            );

            // SUBMIT: the receipt is for exactly the prepared hash.
            let mut submit = submit_flags(&world, &out_path);
            submit.turn_hash = Some(turn_hash.clone());
            let out = submit_prepared(&submit)
                .await
                .expect("the prepared turn commits");
            assert_eq!(out["turn_hash"], turn_hash.as_str());
            assert_eq!(out["posted"], true);
            assert_eq!(out["already_committed"], false);
            {
                let node = world.spawned.lock().await;
                assert_eq!(node.receipts().len(), 1);
                assert_eq!(node.receipts()[0].turn_hash, expected.turn_hash);
                assert_eq!(
                    out["receipt_hash"],
                    hex::encode(node.receipts()[0].receipt_hash())
                );
            }

            // A RETRY reads the receipt and posts nothing.
            let again = submit_prepared(&submit)
                .await
                .expect("a retry reports the same commit");
            assert_eq!(again["turn_hash"], turn_hash.as_str());
            assert_eq!(again["posted"], false);
            assert_eq!(again["already_committed"], true);
            assert_eq!(again["receipt_hash"], out["receipt_hash"]);

            // AND THE NODE ITSELF takes the same bytes at most once: posted
            // again behind the client's back, they are refused by name and no
            // second receipt appears.
            let confirm_url = format!(
                "{}/api/starbridge/receipts?limit=2&turn_hash={turn_hash}",
                world.spawned.base_url()
            );
            let direct = post_signed(
                &reqwest::Client::new(),
                world.spawned.base_url(),
                &None,
                expected.bytes.clone(),
                &turn_hash,
                Submitted::Prepared,
                &confirm_url,
            )
            .await
            .expect("the node answers about this turn");
            assert!(
                matches!(direct, Posted::Refused(_)),
                "the same bytes must not be taken twice"
            );
            assert_eq!(world.spawned.lock().await.receipts().len(), 1);

            // The prepared file is the anchor witness.
            let mut verify = world.verify_flags("helm.chat", "row digest 1", &out_path);
            verify.turn_hash = Some(turn_hash.clone());
            let anchored = verify_anchor(&verify)
                .await
                .expect("the prepared file is the witness");
            assert_eq!(anchored["turn_hash"], turn_hash.as_str());
            world.spawned.shutdown();
        }

        #[tokio::test(flavor = "multi_thread", worker_threads = 2)]
        async fn a_prepared_turn_the_node_does_not_take_is_refused_by_its_hash() {
            let Some(world) = World::new("the verified ML-DSA cores (prepare/submit)", |n| n).await
            else {
                return skipped("the prepared-turn refusal poles");
            };
            // TWO TURNS FROM ONE HEAD: the first commits, and the second is
            // then stale (spent nonce, moved receipt head). The REAL executor
            // path refuses it, and the refusal names the second turn's hash.
            let head = head_of(&world).await;
            let (first, first_hash) = prepared_file(&world, &head, "row digest 1", "a");
            let (second, second_hash) = prepared_file(&world, &head, "row digest 2", "b");
            assert_ne!(first_hash, second_hash);
            submit_prepared(&submit_flags(&world, &first))
                .await
                .expect("the first commits");
            let e = submit_prepared(&submit_flags(&world, &second))
                .await
                .unwrap_err()
                .to_string();
            assert!(
                e.contains(&format!("node refused turn {second_hash}")),
                "{e}"
            );
            assert!(
                !e.contains("UNKNOWN"),
                "a decided refusal is not UNKNOWN: {e}"
            );
            assert_eq!(world.spawned.lock().await.receipts().len(), 1);

            // A file that is not exactly a signed turn never reaches the node.
            let bytes = std::fs::read(&second).unwrap();
            let truncated = world.path("truncated");
            std::fs::write(&truncated, &bytes[..bytes.len() - 1]).unwrap();
            let mut dead = submit_flags(&world, &truncated);
            dead.node_url = "http://127.0.0.1:9".to_string();
            let e = submit_prepared(&dead).await.unwrap_err().to_string();
            assert!(e.contains("is not a signed turn"), "{e}");

            // A turn altered after signing is refused by the node, under the
            // ALTERED turn's hash, which is not the hash the caller bound.
            let mut signed = decode_signed_turn(&bytes).unwrap();
            signed.turn.memo = Some("another payload".to_string());
            let altered = world.path("altered");
            std::fs::write(&altered, postcard::to_stdvec(&signed).unwrap()).unwrap();
            let altered_hash = hex::encode(signed.turn.hash());
            assert_ne!(altered_hash, second_hash);
            let e = submit_prepared(&submit_flags(&world, &altered))
                .await
                .unwrap_err()
                .to_string();
            assert!(
                e.contains(&format!("node refused turn {altered_hash}")),
                "{e}"
            );
            let mut bound = submit_flags(&world, &altered);
            bound.turn_hash = Some(second_hash.clone());
            let e = submit_prepared(&bound).await.unwrap_err().to_string();
            assert!(e.contains("nothing was submitted"), "{e}");

            // A FRESH TURN, and a node that answers without deciding: UNKNOWN,
            // and the guidance is the prepared one. Re-running submit with the
            // same file is safe; a blind "do not resubmit" would be wrong here.
            let head = head_of(&world).await;
            let (third, third_hash) = prepared_file(&world, &head, "row digest 3", "c");
            world
                .spawned
                .shared()
                .lock()
                .await
                .set_submit_fault(SubmitFault::HttpStatus(503));
            let e = submit_prepared(&submit_flags(&world, &third))
                .await
                .unwrap_err()
                .to_string();
            assert!(e.contains("UNKNOWN, not a refusal"), "{e}");
            assert!(e.contains("SAME prepared file is safe"), "{e}");
            assert!(!e.contains("Do NOT resubmit"), "{e}");
            // A refusal the node decides without executing still names the turn.
            world.spawned.shared().lock().await.set_submit_fault(
                SubmitFault::RefusesNamingTheTurn("insufficient balance".into()),
            );
            let e = submit_prepared(&submit_flags(&world, &third))
                .await
                .unwrap_err()
                .to_string();
            assert!(
                e.contains(&format!(
                    "node refused turn {third_hash}: insufficient balance"
                )),
                "{e}"
            );
            world.spawned.shutdown();
        }

        #[tokio::test(flavor = "multi_thread", worker_threads = 2)]
        async fn sign_bytes_needs_a_domain_and_its_signature_is_not_a_turn_signature() {
            let Some(world) = World::new("the verified ML-DSA cores (sign-bytes)", |n| n).await
            else {
                return skipped("the sign-bytes / verify-bytes arms");
            };
            let message = b"a chat row, canonical bytes";
            let mut sign = world.flags("unused", "unused");
            sign.rest.clear();

            // NO DOMAIN, NO SIGNATURE; and a stray word is not ignored.
            let e = sign_bytes(&sign, message).unwrap_err().to_string();
            assert!(e.contains("requires --domain"), "{e}");
            sign.domain = Some("fleet.chat-row.v1".to_string());
            let mut stray = sign.clone();
            stray.rest = vec!["--domian".to_string()];
            assert!(sign_bytes(&stray, message).is_err());

            let sig = sign_bytes(&sign, message).expect("signs under a domain");
            let pk = hex::encode(world.clerk.public_key().0);
            assert_eq!(sig["public_key"], pk.as_str());
            assert_eq!(
                sig["ml_dsa_public_key"],
                hex::encode(world.clerk.ml_dsa_public_bytes()).as_str()
            );
            // The identity verbs print the same keys.
            let identity = identity_json(PROFILE, &world.clerk);
            assert_eq!(identity["public_key"], sig["public_key"]);
            assert_eq!(identity["ml_dsa_public_key"], sig["ml_dsa_public_key"]);
            let sig_path = world.path("sig.json");
            std::fs::write(&sig_path, sig.to_string()).unwrap();

            let mut verify = world.flags("unused", "unused");
            verify.rest.clear();
            verify.domain = Some("fleet.chat-row.v1".to_string());
            verify.sig = Some(sig_path.clone());
            // The verifier must name the signer it expects.
            let e = verify_bytes(&verify, message).unwrap_err().to_string();
            assert!(e.contains("requires --public-key"), "{e}");
            verify.public_key = Some(pk.clone());
            let ok = verify_bytes(&verify, message).expect("the honest signature verifies");
            assert_eq!(ok["valid"], true);
            assert_eq!(ok["pq_key"], "carried");
            let mut pinned = verify.clone();
            pinned.ml_dsa_public_key = Some(hex::encode(world.clerk.ml_dsa_public_bytes()));
            assert_eq!(verify_bytes(&pinned, message).unwrap()["pq_key"], "pinned");

            // Another domain, message, expected signer or pinned PQ key: refused.
            let mut other_domain = verify.clone();
            other_domain.domain = Some("fleet.chat-row.v2".to_string());
            assert!(verify_bytes(&other_domain, message).is_err());
            assert!(verify_bytes(&verify, b"another row").is_err());
            let stranger = AgentCipherclerk::from_seed([0x5B; 64]);
            let mut other_signer = verify.clone();
            other_signer.public_key = Some(hex::encode(stranger.public_key().0));
            assert!(verify_bytes(&other_signer, message).is_err());
            let mut other_pq = verify.clone();
            other_pq.ml_dsa_public_key = Some(hex::encode(stranger.ml_dsa_public_bytes()));
            let e = verify_bytes(&other_pq, message).unwrap_err().to_string();
            assert!(e.contains("ML-DSA-65 half"), "{e}");
            let mut no_domain = verify.clone();
            no_domain.domain = None;
            assert!(verify_bytes(&no_domain, message).is_err());

            // A TURN'S ENVELOPE SIGNATURES, dressed as a sign-bytes file over the
            // turn hash: refused under any domain.
            let head = Head {
                federation_id: world.spawned.fed_id(),
                nonce: 0,
                latest_height: 0,
                previous_receipt_hash: None,
                coordination_exempt: false,
                coordination_exempt_ceiling: 0,
            };
            let prepared = prepare_send(&world.clerk, &head, "helm.chat", "row").unwrap();
            let signed = decode_signed_turn(&prepared.bytes).unwrap();
            let dressed = world.path("dressed.json");
            std::fs::write(
                &dressed,
                serde_json::json!({
                    "signature": hex::encode(signed.signature.0),
                    "ml_dsa_signature": hex::encode(&signed.pq_signature),
                    "ml_dsa_public_key": hex::encode(&signed.pq_signer),
                })
                .to_string(),
            )
            .unwrap();
            for domain in ["fleet.chat-row.v1", "dregg-turn-v3:"] {
                let mut replay = verify.clone();
                replay.domain = Some(domain.to_string());
                replay.sig = Some(dressed.clone());
                assert!(
                    verify_bytes(&replay, &prepared.turn_hash).is_err(),
                    "a turn signature must not verify as a sign-bytes signature"
                );
            }
            // AND THE OTHER WAY: a sign-bytes signature over the turn hash put in
            // the envelope does not make a turn the witness check accepts.
            let over_hash = world
                .clerk
                .sign_domain_tagged("fleet.chat-row.v1", &prepared.turn_hash)
                .unwrap();
            let mut forged = signed.clone();
            forged.signature = over_hash.ed25519;
            forged.pq_signature = over_hash.ml_dsa;
            assert!(
                check_witness(
                    &postcard::to_stdvec(&forged).unwrap(),
                    "helm.chat",
                    "row",
                    None
                )
                .is_err(),
                "a sign-bytes signature must not verify as a turn signature"
            );

            // keygen creates once and never replaces.
            let mut keygen = world.flags("unused", "unused");
            keygen.rest.clear();
            keygen.profile = Some("fresh-identity".to_string());
            cmd_keygen(keygen.clone()).expect("keygen creates a new profile");
            let e = cmd_keygen(keygen).unwrap_err().to_string();
            assert!(e.contains("fresh-identity"), "{e}");
            let mut nameless = world.flags("unused", "unused");
            nameless.rest.clear();
            nameless.profile = None;
            assert!(cmd_keygen(nameless).is_err());
            world.spawned.shutdown();
        }

        #[tokio::test(flavor = "multi_thread", worker_threads = 2)]
        async fn a_locked_node_is_unlocked_from_a_descriptor_or_a_file() {
            use std::os::fd::AsRawFd;
            let Some(world) = World::new("the verified ML-DSA cores (passphrase)", |n| {
                n.with_passphrase("open sesame, with spaces")
            })
            .await
            else {
                return skipped("the passphrase-fd composed arm");
            };
            let _none = EnvRestore::unset(&[
                "DREGG_API_TOKEN_FILE",
                "DREGG_API_TOKEN",
                "DREGG_NODE_PASSPHRASE_FILE",
                "DREGG_NODE_PASSPHRASE",
            ]);
            let receipts = || async { world.spawned.lock().await.receipts().len() };
            let bare = |payload: &str| {
                let mut flags = world.flags("helm.chat", payload);
                flags.token_file = None;
                flags
            };
            let good = world.path("passphrase");
            std::fs::write(&good, "open sesame, with spaces\n").unwrap();
            let bad = world.path("wrong-passphrase");
            std::fs::write(&bad, "open barley\n").unwrap();

            // NO CREDENTIAL: the locked node refuses, and the remedy is named.
            let e = cmd_send(bare("one")).await.unwrap_err().to_string();
            assert!(
                e.contains("bearer-protected") && e.contains("--passphrase-fd"),
                "{e}"
            );
            assert_eq!(receipts().await, 0);

            // FROM A FILE.
            let mut from_file = bare("two");
            from_file.passphrase_file = Some(good.clone());
            cmd_send(from_file)
                .await
                .expect("the passphrase file unlocks");
            assert_eq!(receipts().await, 1);

            // FROM AN OPEN DESCRIPTOR.
            let open = std::fs::File::open(&good).unwrap();
            let mut from_fd = bare("three");
            from_fd.passphrase_fd = Some(open.as_raw_fd() as u32);
            cmd_send(from_fd)
                .await
                .expect("the passphrase descriptor unlocks");
            assert_eq!(receipts().await, 2);

            // THE WRONG PASSPHRASE is the node's refusal, not a fall-through.
            let mut wrong = bare("four");
            wrong.passphrase_file = Some(bad.clone());
            let e = cmd_send(wrong).await.unwrap_err().to_string();
            assert!(e.contains("unlock returned 401"), "{e}");
            assert_eq!(receipts().await, 2);

            // A FLAG WINS OVER THE ENVIRONMENT: with a wrong passphrase in the
            // deprecated variable and the right one on a descriptor, the send
            // commits, so the variable was not what unlocked.
            {
                let _env = EnvRestore::set(&[(
                    "DREGG_NODE_PASSPHRASE",
                    std::ffi::OsStr::new("open barley"),
                )]);
                let open = std::fs::File::open(&good).unwrap();
                let mut flag_wins = bare("five");
                flag_wins.passphrase_fd = Some(open.as_raw_fd() as u32);
                cmd_send(flag_wins)
                    .await
                    .expect("the descriptor wins over the variable");
                assert_eq!(receipts().await, 3);
                // And the variable alone is used, and refused for being wrong.
                let e = cmd_send(bare("six")).await.unwrap_err().to_string();
                assert!(e.contains("unlock returned 401"), "{e}");
            }
            // THE DEPRECATED VARIABLE STILL WORKS, as does its file form.
            {
                let _env = EnvRestore::set(&[(
                    "DREGG_NODE_PASSPHRASE",
                    std::ffi::OsStr::new("open sesame, with spaces"),
                )]);
                cmd_send(bare("seven"))
                    .await
                    .expect("DREGG_NODE_PASSPHRASE still unlocks");
                assert_eq!(receipts().await, 4);
            }
            {
                let _env =
                    EnvRestore::set(&[("DREGG_NODE_PASSPHRASE_FILE", std::ffi::OsStr::new(&good))]);
                cmd_send(bare("eight"))
                    .await
                    .expect("DREGG_NODE_PASSPHRASE_FILE unlocks");
                assert_eq!(receipts().await, 5);
            }

            // Two different credentials on the command line are refused.
            let mut both = world.flags("helm.chat", "nine");
            both.passphrase_file = Some(good.clone());
            let e = cmd_send(both).await.unwrap_err().to_string();
            assert!(e.contains("not both"), "{e}");
            assert_eq!(receipts().await, 5);
            world.spawned.shutdown();
        }

        #[tokio::test(flavor = "multi_thread", worker_threads = 2)]
        async fn a_transfer_the_node_commits_reports_committed() {
            // UNCONDITIONAL POSITIVE FIRST, through the whole path: without it the
            // refusals below could all be satisfied by a verb that never succeeds.
            let Some(out) = run_transfer(None).await else {
                return skipped("the committed-transfer positive");
            };
            out.expect("an honest node's committed transfer must report success");
        }

        #[tokio::test(flavor = "multi_thread", worker_threads = 2)]
        async fn a_receipt_for_ANOTHER_turn_never_reports_THIS_transfer_committed() {
            // THE WRONG-OPERATION SUCCESS. The node accepts and names a different
            // turn; that other turn has a perfectly valid receipt. Binding the
            // confirmation to the hash the SERVER chose would confirm B and print
            // THIS transfer's recipient and amount beside it.
            let Some(out) = run_transfer(Some(SubmitFault::ReportsAnotherTurn)).await else {
                return skipped("the wrong-operation-success pole");
            };
            let e = out.expect_err("a foreign turn hash must never confirm this transfer");
            let text = e.to_string();
            assert!(
                text.contains("is not the transfer this process signed"),
                "{text}"
            );
            assert!(text.contains("Do NOT resubmit"), "{text}");
        }

        #[tokio::test(flavor = "multi_thread", worker_threads = 2)]
        async fn every_exit_after_the_post_says_UNKNOWN_and_do_not_resubmit() {
            // A nonzero exit is not proof of refusal. Each of these leaves the
            // bytes possibly delivered, so each must carry the same guidance.
            for fault in [SubmitFault::HttpStatus(503), SubmitFault::ReportsNoHash] {
                let Some(out) = run_transfer(Some(fault)).await else {
                    return skipped("the post-submit UNKNOWN poles");
                };
                let e = out.expect_err("must not succeed");
                let text = e.to_string();
                assert!(text.contains("UNKNOWN, not a refusal"), "{text}");
                assert!(text.contains("Do NOT resubmit"), "{text}");
                assert!(
                    text.contains("starbridge/receipts"),
                    "the caller is owed the exact re-read: {text}"
                );
            }
        }

        #[tokio::test(flavor = "multi_thread", worker_threads = 2)]
        async fn a_poll_that_fails_after_the_turn_landed_is_UNKNOWN() {
            // THE POLE THE REVIEW ASKED FOR: the submission reached the node and
            // the receipt query then failed, so this process cannot say whether
            // the transfer committed. Exiting on it without the warning is what
            // invites the caller to send again.
            let Some(out) = run_transfer(Some(SubmitFault::ReceiptQueryFails)).await else {
                return skipped("the uncertain-poll pole");
            };
            let e = out.expect_err("a failed poll must not report success");
            let text = e.to_string();
            assert!(text.contains("UNKNOWN, not a refusal"), "{text}");
            assert!(text.contains("Do NOT resubmit"), "{text}");
            assert!(text.contains("starbridge/receipts"), "{text}");
        }

        #[tokio::test(flavor = "multi_thread", worker_threads = 2)]
        async fn an_explicit_refusal_is_the_one_post_submit_answer_that_is_not_unknown() {
            // MUST-MISS beside the arm above: the node executed and rejected, so
            // nothing moved and there is nothing to re-read. Telling the caller
            // this might have committed would be its own false alarm.
            let Some(out) = run_transfer(Some(SubmitFault::RefusesNamingTheTurn(
                "insufficient balance".to_string(),
            )))
            .await
            else {
                return skipped("the decided-refusal must-miss");
            };
            let e = out.expect_err("a refused transfer must not succeed");
            let text = e.to_string();
            assert!(text.contains("node refused the transfer"), "{text}");
            assert!(
                !text.contains("UNKNOWN"),
                "a decided refusal is not UNKNOWN: {text}"
            );
        }
    }
}
