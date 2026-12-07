import ProvableZdr.Spec.Gate.Wire

/-! SPEC §§3–5, starting just after the session connection. A finite input may end
while waiting for data or a syscall. Only an observed EOF closes the stream. -/
namespace ProvableZdr.Spec.Gate

inductive TruncateResult
  | done | absent | retry

inductive Input
  | wire (bytes : ByteArray)
  | eof
  | draw (bytes : ByteArray)
  | nsm (raw : ByteArray)
  /-- Completion of create, or of writing a chunk (including close on the final chunk). -/
  | fileResult (ok : Bool)
  /-- Completion of an outbound frame. A short write or error gives false. -/
  | sent (complete : Bool)
  /-- Setup failed before fork. Use the measured monotonic time for its release deadline. -/
  | prepareFailed (ns : Nat)
  | forkResult (ok : Bool)
  | waitError
  | clockError
  | truncateResult (result : TruncateResult)
  | retryWake
  /-- The CLOCK_MONOTONIC sample T immediately before fork. -/
  | startTime (ns : Nat)
  /-- Successful return from an absolute sleep, at the observed monotonic time. -/
  | wake (ns : Nat)
  /-- wait4's status, the optional exec-status byte and all drained output. -/
  | engine (waitStatus : UInt32) (execError : Option UInt8) (output : ByteArray)
  /-- A fatal parent syscall error, including a transport error. -/
  | fatal

inductive Action
  | send (frame : Frame)
  | attest (request : ByteArray)
  | createModel
  | writeModel (j : Nat) (bytes : ByteArray) (closeAfter : Bool)
  | preparePipes (stdin : ByteArray)
  | launch (i : Nat)
  | sleepUntil (ns : Nat)
  | sleepFor (ms : Nat)
  | killWaitDrain
  | scrubCrypto
  | wipeRequest
  | closeRequestFds
  /-- Attempt open("/m", O_WRONLY|O_TRUNC|O_CLOEXEC) and close on success. -/
  | truncateModel
  | wipe
  | pause
  deriving BEq, Inhabited

inductive Phase
  | attest
  | drawing (challenge : ByteArray) (attempt : Nat)
  | nsm (sk : ByteArray)
  | load (sk : ByteArray)
  | creating (kw : ByteArray) (keys : Keys)
  | weights (kw : ByteArray) (keys : Keys) (j : Nat)
  | writing (kw : ByteArray) (keys : Keys) (j : Nat)
  | ready (keys : Keys) (i : Nat)
  | starting (keys : Keys) (i : Nat)
  | forking (keys : Keys) (i killAt replyAt : Nat)
  | waitingToKill (keys : Keys) (i killAt replyAt : Nat)
  | collecting (keys : Keys) (i replyAt : Nat)
  | waitingToReply (keys : Keys) (i replyAt : Nat) (frame : Frame)
  | sending (frame : Frame) (onSuccess : Phase)
  | truncating
  | retryTruncate
  | paused

structure Session where
  lifetimeMs : Nat := 500000
  phase : Phase := .attest
  pending : ByteArray := .empty
  actions : Array Action := #[]

private def emit (s : Session) (action : Action) := {s with actions := s.actions.push action}
private def pause (s : Session) :=
  {s with phase := .truncating, pending := .empty, actions := s.actions ++ (#[.closeRequestFds, .truncateModel] : Array Action)}

private def sendFrame (s : Session) (f : Frame) (next : Phase) :=
  emit {s with phase := .sending f next} (.send f)
private def rejectLoad (s : Session) := sendFrame s fail .paused

def lengthOk (p : Phase) (tag : UInt8) (n : Nat) : Bool :=
  match tag with
  | 1 => n == 32
  | 2 => n == 1048
  | 3 => match p with
    | .weights _ _ j => n == chunkSize j + 16
    | _ => n == chunkSize 0 + 16 || n == chunkSize (chunkCount-1) + 16
  | 4 => n == 97
  | 6 => n == 27
  | 0x81 => n ≤ 12288
  | 0x82 => n == 8 + frameSize + 16
  | 0x84 => n == 0
  | 0x85 => n == 21
  | _ => false

private def dispatch (s : Session) (f : Frame) : Session :=
  match s.phase, f.kind with
  | .attest, 1 => {s with phase := .drawing f.body 0}
  | .load sk, 4 =>
    let s := emit s .scrubCrypto
    match openLoad sk f.body with
    | none => rejectLoad s
    | some (kw, keys) => emit {s with phase := .creating kw keys} .createModel
  | .weights kw keys j, 3 =>
    let s := emit s .scrubCrypto
    match openChunk kw j f.body with
    | none => rejectLoad s
    | some plain => emit {s with phase := .writing kw keys j}
        (.writeModel j plain (j+1 == chunkCount))
  | .ready keys i, 2 =>
    let s := emit s .scrubCrypto
    match openReq keys i f with
    | none => sendFrame s fail s.phase
    | some plain => emit {s with phase := .starting keys i} (.preparePipes (lines plain))
  | .ready keys i, 6 => if validEnd keys i f then pause s else sendFrame s fail s.phase
  | _, _ => sendFrame s fail s.phase

private def reading : Phase → Bool
  | .attest | .load .. | .weights .. | .ready .. => true
  | _ => false

/-- At least eight bytes are consumed on each recursive call. Check the header before the body. -/
private def drain : Nat → Session → Session
  | 0, s => s
  | fuel+1, s => Id.run do
    let b := s.pending
    if !reading s.phase || b.size < 8 then return s
    let tag := b[3]!
    let n := Hpke.fromBE (b.extract 4 8)
    if b.extract 0 3 != "ZG1".toUTF8 || !lengthOk s.phase tag n then return pause s
    if b.size < 8+n then return s
    let next := dispatch {s with pending := b.extract (8+n) b.size} ⟨tag, b.extract 8 (8+n)⟩
    return drain fuel next

def observedEnding (status : UInt32) (execError : Option UInt8) : Ending :=
  if execError.isSome then .notStarted else
  let signal := status.toNat % 128
  if signal == 0 then .exited (UInt8.ofNat (status.toNat / 256))
  else .signaled signal

private def sealBeforeSleep (s : Session) (keys : Keys) (i replyAt : Nat)
    (ending : Ending) (out : ByteArray) : Session :=
  match sealRep keys i (frameOf ending out) with
  | none => pause s
  | some f => emit (emit {s with phase := .waitingToReply keys i replyAt f} .scrubCrypto) (.sleepUntil replyAt)

structure ReplyPlan where
  replyAt : Nat
  ending : Ending
  out : ByteArray
  deriving BEq

def parentFailurePlan (replyAt : Nat) : ReplyPlan := ⟨replyAt, .notStarted, .empty⟩

private def noChild (s : Session) (keys : Keys) (i replyAt : Nat) : Session :=
  let plan := parentFailurePlan replyAt
  sealBeforeSleep (emit s .closeRequestFds) keys i plan.replyAt plan.ending plan.out

/-- Largest absolute expiry the Linux timer can represent, in nanoseconds. -/
def ktimeMax : Nat := 2^63 - 1

/-- Compute both absolute deadlines at the original clock precision, before fork. -/
def requestDeadlines (startNs lifetimeMs : Nat) : Option (Nat × Nat) := do
  let killAt := startNs + (lifetimeMs - 300) * 1000000
  let replyAt := startNs + (lifetimeMs + 200) * 1000000
  guard (killAt ≤ ktimeMax && replyAt ≤ ktimeMax)
  return (killAt, replyAt)

private def advance (s : Session) (input : Input) : Session :=
  match s.phase, input with
  | .truncating, .truncateResult .done | .truncating, .truncateResult .absent =>
    emit (emit {s with phase := .paused} .wipe) .pause
  | .truncating, .truncateResult .retry => emit {s with phase := .retryTruncate} (.sleepFor 1000)
  | .retryTruncate, .retryWake => emit {s with phase := .truncating} .truncateModel
  | .truncating, _ | .retryTruncate, _ | .paused, _ => s
  | _, .clockError | _, .waitError => pause s
  | .sending f next, .sent true =>
    let s := if f.kind == 0x82 then emit s .wipeRequest else s
    match next with | .paused => pause s | _ => {s with phase := next}
  | .sending _ _, .sent false => pause s
  | _, .wire b => {s with pending := s.pending ++ b}
  | .drawing challenge attempt, .draw sk =>
    if sk.size != 32 then pause s else
    match Hpke.publicKey sk with
    | some pk => emit {s with phase := .nsm sk} (.attest (attestation challenge pk))
    | none => if attempt + 1 == 8 then pause s else {s with phase := .drawing challenge (attempt+1)}
  | .nsm sk, .nsm raw =>
    match document raw with
    | some doc => sendFrame s ⟨0x81, doc⟩ (.load sk)
    | none => pause s
  | .creating kw keys, .fileResult true => {s with phase := .weights kw keys 0}
  | .writing kw keys j, .fileResult true =>
    if j+1 < chunkCount then {s with phase := .weights kw keys (j+1)} else
    match sealReady keys with
    | some f => sendFrame s f (.ready keys 0)
    | none => rejectLoad s
  | .creating .., .fileResult false | .writing .., .fileResult false => rejectLoad s
  | .starting keys i, .startTime t =>
    match requestDeadlines t s.lifetimeMs with
    | some (killAt, replyAt) => emit {s with phase := .forking keys i killAt replyAt} (.launch i)
    | none => pause s
  | .starting keys i, .prepareFailed t =>
    match requestDeadlines t s.lifetimeMs with
    | some (_, replyAt) => noChild s keys i replyAt
    | none => pause s
  | .forking keys i _ replyAt, .forkResult false => noChild s keys i replyAt
  | .forking keys i killAt replyAt, .forkResult true =>
    emit {s with phase := .waitingToKill keys i killAt replyAt} (.sleepUntil killAt)
  | .waitingToKill keys i killAt replyAt, .wake now =>
    if now < killAt then s else emit {s with phase := .collecting keys i replyAt} .killWaitDrain
  | .collecting keys i replyAt, .engine status marker out =>
    sealBeforeSleep s keys i replyAt (observedEnding status marker) out
  | .waitingToReply keys i replyAt f, .wake now =>
    if now < replyAt then s else
    sendFrame s f (if i+1 == 2^64 then .paused else .ready keys (i+1))
  | _, .eof | _, .fatal => pause s
  | _, _ => s

def step (s : Session) (input : Input) : Session :=
  let next := advance s input
  drain (next.pending.size / 8 + 1) next

def reference (inputs : List Input) (lifetimeMs := 500000) : Session :=
  inputs.foldl step {lifetimeMs}

def Session.frames (s : Session) := s.actions.toList.filterMap fun
  | .send f => some f
  | _ => none

end ProvableZdr.Spec.Gate
