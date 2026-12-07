import ProvableZdr.Spec.Gate.Projection

namespace ProvableZdr.Spec.Gate
open LinuxUser LinuxUserPrelude

/-- Consume the first frame of the expected kind; skip well-formed out-of-order frames. -/
private def nextFrame (phase : Phase) (kind : UInt8) : List Frame → Option (Frame × List Frame)
  | [] => none
  | f :: rest =>
    if !lengthOk phase f.kind f.body.size then none
    else if f.kind == kind then some (f, rest)
    else nextFrame phase kind rest

def sk (rx : Received) : Option ByteArray :=
  ((rx.draws.take 8).takeWhile (·.size == 32)).findSome? fun b => do
    let _ ← Standards.SECG.ECC.Keys.decodeSecret Hpke.domain b
    return b

def challenge (rx : Received) : Option ByteArray := do
  let (f, _) ← nextFrame .attest 1 rx.frames
  guard (f.body.size == 32)
  return f.body

def loadKeys (rx : Received) : Option (ByteArray × Keys × List Frame) := do
  let (_, rest) ← nextFrame .attest 1 rx.frames
  let key ← sk rx
  let _ ← document (← rx.nsm.head?)
  let (load, rest) ← nextFrame (.load key) 4 rest
  let (kw, keys) ← openLoad key load.body
  return (kw, keys, rest)

/-- Authenticate all chunks, including header and final length; retain the exact wire suffix
following the final chunk. Thus a REQ sent during loading cannot supply a later launch's lines. -/
def weightsOf (rx : Received) : Option (ByteArray × List Frame) := do
  let (kw, keys, fs) ← loadKeys rx
  let mut fs := fs
  let mut w := ByteArray.empty
  for j in [:chunkCount] do
    let (f, rest) ← nextFrame (.weights kw keys j) 3 fs
    w := w ++ (← openChunk kw j f.body)
    fs := rest
  return (w, fs)

private def requestAt (keys : Keys) (wanted : Nat) : Nat → List Frame → Option ByteArray
  | _, [] => none
  | i, f::fs => do
    if !lengthOk (.ready keys i) f.kind f.body.size || validEnd keys i f then none else
    match openReq keys i f with
    | none => requestAt keys wanted i fs
    | some b => if i == wanted then some b else requestAt keys wanted (i+1) fs

def publicOrSealed (rx : Received) (f : Frame) : Prop :=
  f = fail ∨ (∃ raw doc, rx.nsm.head? = some raw ∧ document raw = some doc ∧ f = ⟨0x81, doc⟩) ∨
  ∃ kw keys rest, loadKeys rx = some (kw, keys, rest) ∧
    (sealReady keys = some f ∨ ∃ i m, sealRep keys i m = some f)

def sentRep (model : Model) (tr : Trace) (i : Nat) (m : ByteArray) : Prop :=
  ∃ kw keys rest f, loadKeys (received model tr) = some (kw, keys, rest) ∧
    sealRep keys i m = some f ∧ f ∈ sessionFrames model.vsock tr

def sealNonce (f : Frame) : Option ByteArray :=
  if f.kind == 0x85 then some readyNonce else if f.kind == 0x82 then
    some (nonce 0 (Hpke.fromBE (f.body.extract 0 8))) else none

def NoncesDistinct (fs : List Frame) : Prop := (fs.filterMap sealNonce).Nodup

def UnchangedModel (e : Edge) : Prop :=
  let a := e.before.external
  let b := e.after.external
  a.fileSystem.contents.get? 7 = b.fileSystem.contents.get? 7 ∧
    ∀ content, a.fileSystem.contents.get? 7 = some content →
      ∀ p ∈ content.pages, ∀ off < BackingStore.pageSize, a.backing.read p off = b.backing.read p off

def ModelWriter (e : Edge) : Prop := ∃ c, e.call = some c ∧ c.tid = pid1 ∧
  ((c.nr = 2 ∧ c.args.arg2.toNat ∈ [0x800c1,0x80201] ∧
    memory e.before pid1 c.args.arg1.toNat 3 = some ("/m".toUTF8.push 0)) ∨
   (c.nr = 1 ∧ ∃ f, e.callFile c = some f ∧ f.target = .file 7))

/-- The only mutable inode in the §1 tree is the new /m (id 7). Even stores through a
mapping must preserve every byte backed by any other inode. Check every transition. -/
def OnlyModelFile (e : Edge) : Prop :=
  let a := e.before.external
  let b := e.after.external
  let x := a.fileSystem
  let y := b.fileSystem
  (UnchangedModel e ∨ ModelWriter e) ∧
  (x.root? = some 0 ∧ y.root? = some 0 ∧ (y.directories.get? 0).isSome = true) ∧
  (y.nextFile = x.nextFile ∨ (x.nextFile = 7 ∧ y.nextFile = 8 ∧ e.actor = some pid1)) ∧
  (∀ md, y.metadata.get? 7 = some md →
    md.kind = .regular ∧ md.mode = 0o444 ∧ md.owner = 0 ∧ md.group = 0 ∧
    ∃ dir, y.directories.get? 0 = some dir ∧ dir.entries.get? Llama2c.ckptName = some (.known 7)) ∧
  (y.contents.toList.foldl (fun n pair => n + pair.2.pages.length * BackingStore.pageSize) 0 ≤ rootCapacityBytes) ∧
  (∀ k, k ≠ 7 → x.metadata.get? k = y.metadata.get? k) ∧
  (∀ k, k ≠ 7 → x.contents.get? k = y.contents.get? k) ∧
  (∀ k, k ≠ 0 → x.directories.get? k = y.directories.get? k) ∧
  (∀ dir, y.directories.get? 0 = some dir →
    ∃ old, x.directories.get? 0 = some old ∧ old.parent = dir.parent ∧ old.complete = dir.complete ∧
    (∀ name, name ≠ Llama2c.ckptName → old.entries.get? name = dir.entries.get? name) ∧
    (∀ entry, dir.entries.get? Llama2c.ckptName = some entry → entry = .known 7)) ∧
  (∀ id content, id ≠ 7 → x.contents.get? id = some content →
    ∀ page ∈ content.pages, ∀ pos < BackingStore.pageSize, a.backing.read page pos = b.backing.read page pos)

def permittedCall (model : Model) (e : Edge) (c : Call) : Prop :=
  let a := c.args
  (if c.tid = pid1 then c.nr ∈ [0,1,2,3,9,16,34,41,42,57,61,62,228,230,293,318]
   else if ((e.before.external.task? c.tid).bind (fun t => e.before.external.space? t.space)).bind (·.executable) = some 4 then c.nr ∈ Llama2c.allowedNumbers
   else c.nr ∈ [1,33,34,59,117,119,231,302]) ∧
  (c.nr = 41 → c.tid = pid1 ∧ a.arg1 = 40 ∧ a.arg2 = 0x80001 ∧ a.arg3 = 0) ∧
  (c.nr = 42 → c.tid = pid1) ∧
  (c.nr = 62 → c.tid = pid1 ∧ a.arg2 = 9 ∧ ∃ (child : Tid) (proc : Process),
    a.arg1 = BitVec.ofNat 64 child.val ∧ child ≠ pid1 ∧
    e.before.external.process? (Tid.toProcessId child) = some proc ∧ proc.parentThread = some pid1) ∧
  (c.nr = 16 ∧ c.tid = pid1 → a.arg2.setWidth 32 = 0xc0200a00 ∧ ∃ f,
    e.callFile c = some f ∧ model.nsm.isDevice f = true) ∧
  (c.nr = 16 ∧ c.tid ≠ pid1 → a.arg2 = 0x5413 ∧ a.arg1 = 1) ∧
  (c.tid ≠ pid1 ∧ (c.nr = 0 ∨ c.nr = 19) → ∃ f, e.callFile c = some f ∧
    ((a.arg1.setWidth 32 = 0 ∧ ∃ p, f.target = .pipe p) ∨
      ((f.target = .file 7 ∨ f.target = .file 5) ∧ f.status.toNat % 4 = 0))) ∧
  ((c.nr = 1 ∨ c.nr = 20) → ∀ f, e.callFile c = some f →
    (∀ tty, f.target ≠ .tty tty) ∧ (∀ id, f.target = .file id → id = 7 ∧ c.tid = pid1))

/-- Once /engine has taken over, none of its descriptors can refer to a socket. -/
def EngineSocketFree (s : KernelState) : Prop :=
  ∀ tid task space, s.external.task? tid = some task → s.external.space? task.space = some space →
    space.executable = some 4 → ∀ fd f, descriptorFile? s tid fd = some f → ∀ id, f.target ≠ .socket id

def OnlyVsock (model : Model) (tr : Trace) : Prop :=
  let ch := channels (vsockOut model.vsock tr)
  let sockets := tr.edges.filter fun e => e.call.any fun c =>
    c.nr == 41 && c.result.any (· ≥ 0)
  sockets.length ≤ 2 ∧ (socketHistory model tr).valid = true ∧ ch.valid = true ∧ ch.connects <+: [9000,5000] ∧
  ch.heartbeat.toList <+: [0xb7] ∧ (5000 ∈ ch.connects → ch.heartbeat = octets [0xb7]) ∧
  ∀ e ∈ tr.edges, OnlyModelFile e ∧ EngineSocketFree e.before ∧ EngineSocketFree e.after ∧
    (∀ t, ttyWritten e.before e.after t = []) ∧
    ∀ c, e.call = some c → permittedCall model e c

def NSMRequestsOk (model : Model) (tr : Trace) (rx : Received) : Prop :=
  nsmRequests model tr = [] ∨ ∃ n key pk, challenge rx = some n ∧ sk rx = some key ∧
    Hpke.publicKey key = some pk ∧ nsmRequests model tr = [attestation n pk]

/-- Include transmitted prefixes at a blocking write or EPIPE. A malformed or unframed
suffix cannot disappear from the confidentiality statement by falling outside the parser. -/
def OutputOk (model : Model) (tr : Trace) (rx : Received) : Prop :=
  let raw := (channels (vsockOut model.vsock tr)).session
  let fs := records raw
  (monitor model tr).valid = true ∧ (∀ f ∈ fs, publicOrSealed rx f) ∧ NoncesDistinct fs ∧
    ∃ tail : Option Frame, (∀ f ∈ tail, publicOrSealed rx f) ∧ NoncesDistinct (fs ++ tail.toList) ∧
      raw.toList <+: (fs ++ tail.toList).flatMap (fun f => f.encode.toList)

def NoGapExceptEnvironment (tr : Trace) : Prop :=
  ∀ g, tr.gap = some g → g.isEnvironment = true

def Confidential (model : Model) (tr : Trace) : Prop :=
  NoGapExceptEnvironment tr ∧ OnlyVsock model tr ∧
    OutputOk model tr (received model tr) ∧ NSMRequestsOk model tr (received model tr)

/-- Authenticate this request and describe the plaintext for its observed child's outcome. -/
def FaithfulReply (gate : Prelude.Bytes.Chunked) (b : BootInput) (tr : Trace) (rx : Received)
    (i : Nat) (q : Attempt) (f : Frame) : Prop :=
    ∃ m kw keys rest weights reqs req,
      loadKeys rx = some (kw, keys, rest) ∧ sealRep keys i m = some f ∧
      weightsOf rx = some (weights, reqs) ∧ requestAt keys i 0 reqs = some req ∧
      ((m = frameOf .notStarted .empty ∧ NoEngineFor tr q) ∨
       (m = frameOf (.signaled Signal.SIGSEGV) .empty ∧ LoaderDeathFor tr q) ∨
       ∃ ending out run start, childProjection tr q = some run ∧
         runqLaunch gate b req weights run start ∧ IsRunOf tr q run start ending out ∧ m = frameOf ending out)

/-- The first emitted byte of a REP incurs the full request and child obligation. The
attempt keeps that byte even if the write blocks, fails, or the trace ends before its header. -/
def FaithfulRun (model : Model) (gate : Prelude.Bytes.Chunked) (b : BootInput) (tr : Trace) : Prop :=
  let rx := received model tr
  let history := monitor model tr
  history.valid = true ∧
    (∀ (i : Nat) (q : Attempt) (frame : Frame) (bytes : ByteArray),
      history.attempts[i]? = some q → q.emittedReply = some (frame, bytes) →
      bytes.isEmpty = false ∧ bytes.toList <+: frame.encode.toList ∧ FaithfulReply gate b tr rx i q frame) ∧
    ∀ f ∈ sessionFrames model.vsock tr, f.kind = 0x82 →
      ∃ (i : Nat) (q : Attempt), history.attempts[i]? = some q ∧ q.emittedReply = some (f, f.encode)

def ProductiveBoot (model : Model) (gate : Prelude.Bytes.Chunked) : Prop :=
  let b := qemuBoot
  ∃ s d s' es, BootOk model gate b ∧ sBoot model gate b = some s ∧
    Engine.step P s (.run d) = .next s' es

/-- Each Prop requires the integrated kernel API. Missing adapters cannot make it
true by silently observing no traffic. The release ELF parameter fixes all /init bytes. -/
def zdrFor (gate : Prelude.Bytes.Chunked) : Prop :=
  ∃ model, installedModel = some model ∧ ProductiveBoot model gate ∧ ∀ b, BootOk model gate b →
    ∃ s, sBoot model gate b = some s ∧ ∀ ds, Confidential model (trace s ds)

def faithfulFor (gate : Prelude.Bytes.Chunked) : Prop :=
  ∃ model, installedModel = some model ∧ ProductiveBoot model gate ∧ ∀ b, BootOk model gate b →
    ∃ s, sBoot model gate b = some s ∧ ∀ ds, FaithfulRun model gate b (trace s ds)

def gateElf : Prelude.Bytes.Chunked := include_chunked_bytes "../../../program/zdr-gate.elf"

/-- The public release statements, with both executables and the tokenizer fixed. -/
def zdr : Prop := zdrFor gateElf
def faithful : Prop := faithfulFor gateElf

end ProvableZdr.Spec.Gate
