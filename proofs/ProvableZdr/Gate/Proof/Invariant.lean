import ProvableZdr.Gate.Proof.Wire
import ProvableZdr.Gate.Contracts.Wire.Input
import ProvableZdr.Gate.Proof.AttemptDrain
import ProvableZdr.Gate.Proof.ChildLifetime
import ProvableZdr.Gate.Proof.Control
import ProvableZdr.Gate.Proof.ParentProcess
import ProvableZdr.Gate.Contracts.Cleanup.Quiet

namespace ProvableZdr.Gate.Proof
open Spec Spec.Gate LinuxUser LinuxUserPrelude

/-- Control ownership for the inlined Session methods in gate_main/gate_phase.
Keep the caller's site across the call instruction, nested crypto calls, syscall
wrappers and blocking/resume edges. The table is for the fixed release ELF. -/
inductive Site
  | boot | readFrame | attest | document | load | weights | ready
  | request | finish | launch | deadlines | reply | fail | cleanup
  deriving DecidableEq

def Site.output : Site → Option UInt8
  | .document => some 0x81
  | .ready => some 0x85
  | .reply => some 0x82
  | .fail => some 0x84
  | _ => none

def writeKind (pc : Nat) : Option UInt8 :=
  if pc ∈ ReleasePC.failWrites then some 0x84
  else match pc with
    | ReleasePC.documentWrite => some 0x81
    | ReleasePC.readyWrite => some 0x85
    | ReleasePC.replyWrite => some 0x82
    | _ => none

def enterSite (s : KernelState) : Option Site :=
  if s.external.current != some pid1 || !(s.external.task? pid1).any (fun t => t.phase.isUser) then none
  else if s.RIP.toNat ∈ ReleasePC.failHeaders then some .fail
  else match s.RIP.toNat with
    | ReleasePC.readFrame => some .readFrame
    | ReleasePC.attest => some .attest
    | ReleasePC.document => some .document
    | ReleasePC.load => some .load
    | ReleasePC.weights => some .weights
    | ReleasePC.ready | ReleasePC.readyAES => some .ready
    | ReleasePC.requestOrEnd => some (if s.regValue .r12 == 6 then .finish else .request)
    | ReleasePC.launch | ReleasePC.fork | ReleasePC.noChild => some .launch
    | ReleasePC.clock => some .deadlines
    | ReleasePC.replySeal | ReleasePC.replyAES => some .reply
    | ReleasePC.launchReturn => some (if (s.regValue .rax).msb then .cleanup else .reply)
    | ReleasePC.cleanup | ReleasePC.overflowCleanup => some .cleanup
    | _ => none

def siteAt (h : List Edge) (s : KernelState) : Site :=
  (enterSite s).getD (h.foldl (fun site e => (enterSite e.before).getD site) .boot)

/-- An accepted prefix from an actual permitted boot. In particular an arbitrary RAM
image with a gate-looking PC is insufficient as the precondition of a machine leaf. -/
inductive Reached (m : Model) : List Edge → KernelState → Prop
  | boot {b s} : BootOk m gateElf b → sBoot m gateElf b = some s → Reached m [] s
  | snoc {h s d u es} : Reached m h s → Engine.step P s d = .next u es →
      Reached m (h ++ [⟨s,d,u,es⟩]) u

abbrev history (h : List Edge) : Trace := ⟨h, none⟩
abbrev rxAt (m : Model) (h : List Edge) := received m (history h)
abbrev framesAt (m : Model) (h : List Edge) := sessionFrames m.vsock (history h)
abbrev rawAt (m : Model) (h : List Edge) := (channels (vsockOut m.vsock (history h))).session
abbrev monAt (m : Model) (h : List Edge) := monitor m (history h)

def HasKeys (rx : Received) (keys : Keys) : Prop := ∃ kw rest, loadKeys rx = some (kw, keys, rest)
def IsDoc (rx : Received) (f : Frame) : Prop :=
  ∃ raw doc, rx.nsm.head? = some raw ∧ document raw = some doc ∧ f = ⟨0x81,doc⟩

/-- Authorization includes the nonce reservation. Reserving happens once when a frame
first appears in the complete-or-partial wire prefix, including the first byte of REP. -/
inductive Reserve (rx : Received) : Bool → Nat → Frame → Bool → Nat → Prop
  | fail (b i) : Reserve rx b i fail b i
  | doc {f} : IsDoc rx f → Reserve rx false 0 f false 0
  | ready {k f} : HasKeys rx k → sealReady k = some f → Reserve rx false 0 f true 0
  | reply {k i plain f} : HasKeys rx k → sealRep k i plain = some f → Reserve rx true i f true (i+1)

theorem Reserve.public {rx b i f c j} (r : Reserve rx b i f c j) : publicOrSealed rx f := by
  cases r with
  | fail => exact .inl rfl
  | doc h => exact .inr (.inl h)
  | ready keys hseal =>
    obtain ⟨kw, rest, loaded⟩ := keys
    exact .inr (.inr ⟨kw, _, rest, loaded, .inl hseal⟩)
  | reply keys hseal =>
    obtain ⟨kw, rest, loaded⟩ := keys
    exact .inr (.inr ⟨kw, _, rest, loaded, .inr ⟨_, _, hseal⟩⟩)

theorem ready_wire {k f} (h : sealReady k = some f) : sealNonce f = some readyNonce := by
  change (Hpke.gcmSeal k.rep readyNonce readyAAD "READY".toUTF8).bind (fun ct => some ⟨0x85,ct⟩) = some f at h
  cases hseal : Hpke.gcmSeal k.rep readyNonce readyAAD "READY".toUTF8 <;> simp only [hseal, Option.bind_none, Option.bind_some, reduceCtorEq, Option.some.injEq] at h
  subst f
  rfl

theorem reply_wire {k i p f} (sealed : sealRep k i p = some f) :
    i < 2^64 ∧ p.size = frameSize ∧ sealNonce f = some (nonce 0 i) := by
  by_cases ok : i < 2^64 ∧ p.size = frameSize
  · obtain ⟨hi, hp⟩ := ok
    cases hs : Hpke.gcmSeal k.rep (nonce 0 i) repAAD p <;> simp [sealRep, hi, hp, hs, guard, pure, bind, Option.bind] at sealed
    subst f
    refine ⟨hi, hp, ?_⟩
    change some (nonce 0 (Hpke.fromBE ((Hpke.be 8 i ++ _).extract 0 8))) = _
    rw [ByteArray.extract_append_eq_left (be_size 8 i).symm, u64_roundtrip _ hi]
  · simp [sealRep, Bool.and_eq_true, ok, guard, failure, Alternative.failure, bind, Option.bind] at sealed

theorem Reserve.advance {rx b i f c j ns} (r : Reserve rx b i f c j)
    (budget : NonceSchedule ns b i) : NonceSchedule (ns ++ (sealNonce f).toList) c j := by
  cases r with
  | fail => simpa [Spec.Gate.fail, sealNonce] using budget
  | doc doc =>
    obtain ⟨_, _, _, _, rfl⟩ := doc
    simpa [sealNonce] using budget
  | ready _ hseal => cases budget; simpa [ready_wire hseal] using NonceSchedule.ready
  | reply _ hseal =>
    obtain ⟨hi, _, wire⟩ := reply_wire hseal
    simpa [wire] using budget.reply hi

/-- At a new input suffix, previously observed documents and derived keys still
have the same source. The suffix returned by loadKeys may have grown. -/
structure SourcesExtend (a b : Received) : Prop where
  doc : ∀ f, IsDoc a f → IsDoc b f
  keys : ∀ k, HasKeys a k → HasKeys b k

theorem SourcesExtend.public {a b : Received} (h : SourcesExtend a b) {f}
    (ok : publicOrSealed a f) : publicOrSealed b f := by
  rcases ok with fail | doc | ⟨kw, k, rest, load, sealed⟩
  · exact .inl fail
  · exact .inr (.inl (h.doc f doc))
  · obtain ⟨kw', rest', load'⟩ := h.keys k ⟨kw, rest, load⟩
    exact .inr (.inr ⟨kw', k, rest', load', sealed⟩)

structure Ledger (rx : Received) (fs : List Frame) (ready : Bool) (next : Nat) : Prop where
  authorized : ∀ f ∈ fs, publicOrSealed rx f
  budget : NonceSchedule (fs.filterMap sealNonce) ready next

theorem Ledger.rebase {a b fs ready i} (l : Ledger a fs ready i) (h : SourcesExtend a b) :
    Ledger b fs ready i := ⟨fun f mem => h.public (l.authorized f mem), l.budget⟩

theorem Ledger.snoc {rx fs b i f c j} (l : Ledger rx fs b i) (r : Reserve rx b i f c j) :
    Ledger rx (fs ++ [f]) c j := by
  refine ⟨?_, ?_⟩
  · intro x mem
    rcases List.mem_append.mp mem with m | m
    · exact l.authorized x m
    · obtain rfl := List.mem_singleton.mp m
      exact r.public
  · have budget := r.advance l.budget
    cases eq : sealNonce f <;> simpa [List.filterMap_append, List.filterMap_cons, eq] using budget

def bytesAt (s : KernelState) (addr : Nat) (v : ByteArray) := memory s pid1 addr v.size = some v
def littleBytes (n v : Nat) := octets ((Hpke.be n v).toList.reverse)
def keysAt (s : KernelState) (k : Keys) : Prop := k.req.size = 16 ∧ k.rep.size = 16 ∧
  bytesAt s 0x451060 k.req ∧ bytesAt s 0x451070 k.rep

/-- Just before the next record header (gate_main+0x1dd). Temporaries inside
open_load, erasure and a partial write need not match a record-boundary layout. -/
def AtRecord (s : KernelState) := s.external.current = some pid1 ∧
  (s.external.task? pid1).any (fun t => t.phase.isUser) = true ∧ s.RIP = BitVec.ofNat 64 ReleasePC.readFrame

def RecordMemory (s : KernelState) (rx : Received) (p : Phase) (ready : Bool) (next : Nat) : Prop :=
  match p with
  | .attest => bytesAt s 0x5510e0 (octets [0]) ∧ ready = false ∧ next = 0
  | .load key => bytesAt s 0x5510e0 (octets [1]) ∧ sk rx = some key ∧
      key.size = 32 ∧ bytesAt s 0x451040 key ∧ ready = false ∧ next = 0
  | .weights kw k j => bytesAt s 0x5510e0 (octets [2]) ∧
      (∃ rest, loadKeys rx = some (kw,k,rest)) ∧ keysAt s k ∧ bytesAt s 0x4510a0 kw ∧
      kw.size = 16 ∧ j < chunkCount ∧ bytesAt s 0x5510d8 (littleBytes 4 j) ∧ ready = false ∧ next = 0
  | .ready k i => bytesAt s 0x5510e0 (octets [3]) ∧ HasKeys rx k ∧ keysAt s k ∧
      bytesAt s 0x5510d0 (littleBytes 8 i) ∧ i < 2^64 ∧ ready = true ∧ next = i
  | _ => False

/-- The child may open the read-only checkpoint and tokenizer after exec. Exactly
three pipe descriptors are required on the exec edge, socket exclusion at every state. -/
def ExecStdio (e : Edge) : Prop := ∀ tid, executed e tid = true →
  ∃ task table input output, e.after.external.task? tid = some task ∧
    e.after.external.fileTable? task.fileTable = some table ∧
    table.descriptors.toList = [(0,⟨input,false⟩),(1,⟨output,false⟩),(2,⟨output,false⟩)] ∧
    ∃ a b fin fout, e.after.external.openFiles.openFiles.get? input = some fin ∧ fin.target = .pipe a ∧
      e.after.external.openFiles.openFiles.get? output = some fout ∧ fout.target = .pipe b ∧ a ≠ b

structure EdgeFacts (m : Model) (e : Edge) : Prop where
  files : OnlyModelFile e
  before : EngineSocketFree e.before
  after : EngineSocketFree e.after
  tty : ∀ t, ttyWritten e.before e.after t = []
  permitted : ∀ c, e.call = some c → permittedCall m e c
  exec : ExecStdio e

structure ChannelFacts (m : Model) (h : List Edge) : Prop where
  count : (h.filter fun e => e.call.any fun c => c.nr == 41 && c.result.any (· ≥ 0)).length ≤ 2
  sockets : (socketHistory m (history h)).valid = true
  channel : (channels (vsockOut m.vsock (history h))).valid = true
  connects : (channels (vsockOut m.vsock (history h))).connects <+: [9000,5000]
  heartbeat : (channels (vsockOut m.vsock (history h))).heartbeat.toList <+: [0xb7]
  echo : 5000 ∈ (channels (vsockOut m.vsock (history h))).connects →
    (channels (vsockOut m.vsock (history h))).heartbeat = octets [0xb7]

structure Cursor where
  tail : Option Frame := none
  ready : Bool := false
  next : Nat := 0

abbrev planned (m : Model) (h : List Edge) (w : Cursor) := framesAt m h ++ w.tail.toList

def encodedLength (fs : List Frame) := (fs.flatMap (fun f => f.encode.toList)).length

/-- Select the actual monitor frame on the edge carrying byte zero of the
incomplete record. This also pins its identity after a short write enters cleanup. -/
def TailSource (m : Model) (h : List Edge) (tail : Option Frame) : Prop :=
  let n := encodedLength (framesAt m h)
  match tail with
  | none => (rawAt m h).size = n
  | some f => n < (rawAt m h).size ∧ ∃ pre e post next,
      h = pre ++ e :: post ∧ (rawAt m pre).size ≤ n ∧ n < (rawAt m (pre ++ [e])).size ∧
      (monAt m pre).session.phase = .sending f next

theorem tailSource_quiet {m h e t} (src : TailSource m h t)
    (fs : framesAt m (h ++ [e]) = framesAt m h) (raw : rawAt m (h ++ [e]) = rawAt m h) :
    TailSource m (h ++ [e]) t := by
  unfold TailSource at *
  rw [fs, raw]
  cases t with
  | none => exact src
  | some f =>
    obtain ⟨lt, pre, first, post, next, split, lo, hi, phase⟩ := src
    exact ⟨lt,pre,first,post ++ [e],next,by simp [split],lo,hi,phase⟩

/-- Concrete cuts at the launch, REP seal, each send, and the post-wipe pause.
A blocking syscall can leave the live processor with the other task. -/
def TerminalPauseGuard (m : Model) (h : List Edge) (s : KernelState) : Prop :=
  s.external.fileSystem.contents.get? 7 = none ∨
    ((monAt m h).truncateAttempted = true ∧ (monAt m h).session.phase = .paused)

def TerminalPauseContext (s : KernelState) : Prop :=
  (∃ ctx, Control.scrubContext s = some ctx ∧
    ctx.RIP.toNat ∈ 0x4000a7 :: ReleasePC.pauseLoop) ∨
  (∃ t entry, s.external.task? pid1 = some t ∧ t.phase.syscallEntry? = some entry ∧
    Engine.syscallNumber entry.context = 34)

theorem TerminalPauseGuard.frame {m h s h' u} (old : TerminalPauseGuard m h s)
    (inode : u.external.fileSystem.contents.get? 7 = s.external.fileSystem.contents.get? 7)
    (attempted : (monAt m h').truncateAttempted = (monAt m h).truncateAttempted)
    (phase : (monAt m h').session.phase = (monAt m h).session.phase) :
    TerminalPauseGuard m h' u := by
  simpa only [TerminalPauseGuard, inode, attempted, phase] using old

def CreateOpenCut (m : Model) (h : List Edge) (s : KernelState) : Prop :=
  Control.selected s → s.RIP = 0x4003b0 →
    ∃ kw keys, (monAt m h).session.phase = .creating kw keys

theorem CreateOpenCut.away {m h s} (away : s.RIP ≠ 0x4003b0) : CreateOpenCut m h s :=
  fun _ pc => (away pc).elim

theorem CreateOpenCut.frame {m h s h' u} (old : CreateOpenCut m h s)
    (selected : Control.selected u → Control.selected s)
    (rip : u.RIP = s.RIP)
    (phase : (monAt m h').session.phase = (monAt m h).session.phase) :
    CreateOpenCut m h' u := by
  intro active pc
  rw [phase]
  exact old (selected active) (rip.symm.trans pc)

/-- Outside the four receiving phases the session buffers less than one header. -/
def SendPendingCut (m : Model) (h : List Edge) : Prop :=
  ¬ Contracts.Wire.Receiving (monAt m h).session.phase → (monAt m h).session.pending.size < 8

theorem SendPendingCut.creating {m h kw keys} (cut : SendPendingCut m h)
    (phase : (monAt m h).session.phase = .creating kw keys) : (monAt m h).session.pending.size < 8 :=
  cut (by rw [phase]; intro read; cases read)

theorem SendPendingCut.writing {m h kw keys j} (cut : SendPendingCut m h)
    (phase : (monAt m h).session.phase = .writing kw keys j) : (monAt m h).session.pending.size < 8 :=
  cut (by rw [phase]; intro read; cases read)

theorem SendPendingCut.sending {m h f next} (cut : SendPendingCut m h)
    (phase : (monAt m h).session.phase = .sending f next) : (monAt m h).session.pending.size < 8 :=
  cut (by rw [phase]; intro read; cases read)

theorem SendPendingCut.frame {m h h'} (old : SendPendingCut m h)
    (session : (monAt m h').session = (monAt m h).session) : SendPendingCut m h' := by
  unfold SendPendingCut at *
  rw [session]
  exact old

structure MachineCuts (m : Model) (h : List Edge) (s : KernelState) (w : Cursor) : Prop where
  record : AtRecord s → RecordMemory s (rxAt m h) (monAt m h).session.phase w.ready w.next
  serving : s.external.current = some pid1 → s.RIP.toNat ∈ [ReleasePC.launchCall, ReleasePC.replySeal, ReleasePC.replyAES] →
    ∃ k, HasKeys (rxAt m h) k ∧ keysAt s k ∧ w.ready = true ∧ w.next < 2^64 ∧
      bytesAt s 0x5510d0 (littleBytes 8 w.next)
  send : s.external.current = some pid1 →
    s.RIP.toNat ∈ ReleasePC.frameWrites →
    ∃ f next, (monAt m h).session.phase = .sending f next ∧
      bytesAt s 0x5510e1 f.encode ∧ s.regValue .rdx = BitVec.ofNat 64 f.encode.size
  paused : s.external.current = some pid1 → s.RIP.toNat = ReleasePC.pause →
    ∀ off < 0x14c728, bytesAt s (0x408000 + off) (octets [0])

  terminalPause : TerminalPauseContext s → TerminalPauseGuard m h s

  createOpen : CreateOpenCut m h s
  sendPending : SendPendingCut m h
  lowPagesClear : ∀ a, 0x1000 ≤ a → a < 0x3000 → Control.gateByte s a = none

theorem MachineCuts.pendingPause {m h s w} (cuts : MachineCuts m h s w)
    (c : KernelData.PendingSyscall s.external pid1) (nr : Engine.syscallNumber c.entry.context = 34) :
    TerminalPauseGuard m h s :=
  cuts.terminalPause (.inr ⟨c.task, c.entry, Option.get_mem c.present, Option.get_mem c.pending, nr⟩)

/-- The scrub guard includes saved blocked pauses as well as syscall entry. -/
theorem terminalPause_of_pauseGuard {h s} (guard : Control.PauseGuardCut s → Control.PauseGuard h s) :
    TerminalPauseContext s → TerminalPauseGuard installed h s := by
  rintro (⟨ctx,found,pc⟩ | ⟨task,entry,found,pending,nr⟩)
  · apply guard
    refine .inl ⟨ctx,found,?_⟩
    rcases List.mem_cons.mp pc with eq | loop
    · exact .inl (BitVec.eq_of_toNat_eq eq)
    · exact .inr loop
  · apply guard
    refine .inr ⟨task,entry,found,.inl ?_,nr⟩
    cases mode : task.phase <;> simp_all [Task.Phase.syscallEntry?]

/-- A blocked pause has no syscallEntry?. Its guard must come from the
blocking transition when extending the machine cut to the full scrub cut. -/
theorem pauseGuard_of_terminalPause {h s}
    (guard : TerminalPauseContext s → TerminalPauseGuard installed h s)
    (blocked : ∀ task entry, s.external.task? pid1 = some task →
      task.phase = .blocked entry .pause → Engine.syscallNumber entry.context = 34 → Control.PauseGuard h s) :
    Control.PauseGuardCut s → Control.PauseGuard h s := by
  rintro (⟨ctx,found,pc⟩ | ⟨task,entry,found,phase,nr⟩)
  · apply guard
    refine .inl ⟨ctx,found,List.mem_cons.mpr ?_⟩
    rcases pc with eq | loop
    · exact .inl (by rw [eq]; rfl)
    · exact .inr loop
  · rcases phase with pending | wait
    · exact guard (.inr ⟨task,entry,found,by rw [pending]; rfl,nr⟩)
    · exact blocked task entry found wait nr

def gateUser (s : KernelState) : Prop := s.external.current = some pid1 ∧
  (s.external.task? pid1).any (fun t => t.phase.isUser) = true

structure SessionFd where
  fd : Nat
  ofd : OpenFileId
  socket : Nat

def SessionFd.live (ch : SessionFd) (m : Model) (s : KernelState) : Prop :=
  descriptorId s pid1 ch.fd = some ch.ofd ∧ ∃ file,
    s.external.openFiles.openFiles.get? ch.ofd = some file ∧
    m.vsock.socketId file = some ch.socket ∧ m.vsock.peer s file = some (3,5000)

def SessionFd.call (ch : SessionFd) (m : Model) (e : Edge) (c : Call) : Prop :=
  (c.args.arg1.setWidth 32).toNat = ch.fd ∧ callFileId e c = some ch.ofd ∧
  ∃ file, e.callFile c = some file ∧ m.vsock.socketId file = some ch.socket ∧
    m.vsock.peer e.before file = some (3,5000)

inductive ReadPart
  | header
  | body (tag : UInt8) (length : Nat)

def ReadPart.capacity : ReadPart → Nat | .header => 8 | .body _ n => n
def ReadPart.lead : ReadPart → ByteArray
  | .header => .empty
  | .body t n => "ZG1".toUTF8.push t ++ Hpke.be 4 n
def ReadPart.pc : ReadPart → Nat | .header => ReleasePC.headerRead | .body .. => ReleasePC.bodyRead

structure ReadCursor (m : Model) (h : List Edge) (s : KernelState)
    (p : ReadPart) (base : Nat) (copied : ByteArray) : Prop where
  pending : (monAt m h).session.pending = p.lead ++ copied
  remaining : copied.size < p.capacity
  buffer : bytesAt s base copied
  header : ∀ t n, p = .body t n → lengthOk (monAt m h).session.phase t n = true ∧ n < 2^32

/-- Session methods that can issue an outbound frame. -/
def Site.writes (site : Site) : Prop := site ∈ [.document, .ready, .fail, .reply]

/-- The matching user-mode SYSCALL in the wrapper entered at the saved CALL. -/
def wireSyscallEntry (call edge : Edge) : Bool := match edge.decision with
  | .run _ => edge.before.external.current == some pid1 &&
      (edge.before.external.task? pid1).any (·.phase.isUser) &&
      (if call.before.RIP.toNat ∈ ReleasePC.frameWrites then edge.before.RIP == 0x40016e
       else (call.before.RIP.toNat == ReleasePC.headerRead || call.before.RIP.toNat == ReleasePC.bodyRead) &&
         edge.before.RIP == 0x4000ce) &&
      (edge.after.external.task? pid1).any (fun task => task.phase.syscallEntry?.isSome)
  | _ => false

def replyOrResume (e : Edge) : Bool := match e.decision with
  | .reply _ | .resume .. => true
  | _ => false

/-- The saved CALL owns this wrapper interval. Before its SYSCALL, a reply or
resume cannot output VSOCK events. Subsequent packets emitted by the call
itself belong to its pending and returned witnesses. A user-mode wrapper cut
additionally places every intervening edge before that SYSCALL. -/
def LastWireCall (h pre : List Edge) (call : Edge) (api : VsockAPI := installed.vsock)
    (inWrapper : Bool := false) : Prop :=
  ∃ rest, h = pre ++ call :: rest ∧ gateUser call.before ∧
    (∃ answer, call.decision = .run answer) ∧
    call.before.RIP.toNat ∈ ReleasePC.headerRead :: ReleasePC.bodyRead :: ReleasePC.frameWrites ∧
    (∀ later ∈ rest, gateUser later.before → (∃ a, later.decision = .run a) →
      later.before.RIP.toNat ∉ ReleasePC.headerRead :: ReleasePC.bodyRead :: ReleasePC.frameWrites) ∧
    (∀ later ∈ rest.takeWhile (fun edge => !wireSyscallEntry call edge),
      replyOrResume later = true → later.events.filterMap api.output = []) ∧
    (inWrapper = true → ∀ later ∈ rest, wireSyscallEntry call later = false)

theorem LastWireCall.begin {pre call api} (user : gateUser call.before)
    (run : ∃ input, call.decision = .run input)
    (pc : call.before.RIP.toNat ∈ ReleasePC.headerRead :: ReleasePC.bodyRead :: ReleasePC.frameWrites) :
    LastWireCall (pre ++ [call]) pre call api true := by
  exact ⟨[],rfl,user,run,pc,by simp,by simp,by simp⟩

theorem LastWireCall.release {h pre call api} (live : LastWireCall h pre call api true) :
    LastWireCall h pre call api false := by
  obtain ⟨rest,split,active,ran,pc,last,quiet,_⟩ := live
  exact ⟨rest,split,active,ran,pc,last,quiet,by simp⟩

/-- Extend the issue history. At the matching SYSCALL, the pre-entry packet
check stops. Following that edge, the transfer may produce its own packets. -/
theorem LastWireCall.snoc {h pre call api mode} (origin : LastWireCall h pre call api mode) (e : Edge)
    (fresh : gateUser e.before → (∃ i, e.decision = .run i) →
      e.before.RIP.toNat ∉ ReleasePC.headerRead :: ReleasePC.bodyRead :: ReleasePC.frameWrites)
    (quiet : (∀ earlier ∈ h.drop (pre.length+1), wireSyscallEntry call earlier = false) →
      replyOrResume e = true → e.events.filterMap api.output = [])
    (before : mode = true → wireSyscallEntry call e = false) :
    LastWireCall (h ++ [e]) pre call api mode := by
  obtain ⟨rest,split,active,ran,pc,last,silent,early⟩ := origin
  refine ⟨rest ++ [e],by simp [split],active,ran,pc,?_,?_,?_⟩
  · intro z member
    rcases List.mem_append.mp member with previous | new
    · exact last z previous
    · obtain rfl := List.mem_singleton.mp new; exact fresh
  · intro z member
    rw [List.takeWhile_append] at member
    split at member
    · rename_i full
      have whole := (List.takeWhile_sublist (fun edge => !wireSyscallEntry call edge)).eq_of_length full
      rcases List.mem_append.mp member with old | latest
      · exact silent z (by rwa [whole])
      · obtain rfl := List.mem_singleton.mp ((List.takeWhile_sublist _).subset latest)
        apply quiet
        have prior : h.drop (pre.length+1) = rest := by simp [split,List.drop_append]
        rw [prior]
        have all : rest.all (fun edge => !wireSyscallEntry call edge) = true :=
          whole ▸ List.all_takeWhile
        intro earlier mem
        have ok := List.all_eq_true.mp all earlier mem
        simpa using ok
    · exact silent z member
  · intro mode z member
    rcases List.mem_append.mp member with old | new
    · exact early mode z old
    · obtain rfl := List.mem_singleton.mp new; exact before mode

/-- The next record layout at a send CALL. REP commits its stored counter after
the syscall returns. A terminal continuation never enters another record loop;
a terminal REP has exhausted the counter, which PID 1 still holds. -/
def SendRecord (s : KernelState) (rx : Received) (f : Frame) (next : Phase)
    (w : Cursor) : Prop :=
  match next with
  | .paused => f.kind = 0x82 → bytesAt s 0x5510d0 (littleBytes 8 w.next) ∧ w.next + 1 = 2^64
  | .ready k j => if f.kind = 0x82 then
      RecordMemory s rx (.ready k w.next) true w.next ∧ j = w.next + 1
    else RecordMemory s rx (.ready k j) true j
  | _ => RecordMemory s rx next w.ready w.next

structure PreparedSend (m : Model) (h : List Edge) (s : KernelState)
    (w : Cursor) (ch : SessionFd) (f : Frame) (next : Phase) (b : Bool) (j : Nat) : Prop where
  phase : (monAt m h).session.phase = .sending f next
  owner : (siteAt h s).output = some f.kind
  kindAtCall : s.RIP.toNat ∈ ReleasePC.frameWrites → writeKind s.RIP.toNat = some f.kind
  fresh : w.tail = none ∧ (monAt m h).sentBytes = 0
  fits : f.body.size < 2^32
  source : bytesAt s 0x5510e1 f.encode
  args : (s.regValue .rdi |>.setWidth 32).toNat = ch.fd ∧ s.regValue .rsi = 0x5510e1 ∧
    s.regValue .rdx = BitVec.ofNat 64 f.encode.size
  fd : ch.live m s
  channel : (channels (vsockOut m.vsock (history h))).active.lookup ch.socket = some 5000
  authorized : Reserve (rxAt m h) w.ready w.next f b j
  record : SendRecord s (rxAt m h) f next w

structure PendingSend (m : Model) (h : List Edge) (e : Edge) (c : Call) (w : Cursor)
    (pre : List Edge) (issued : Edge) (old : Cursor) (ch : SessionFd)
    (f : Frame) (next : Phase) (b : Bool) (j : Nat) : Prop where
  origin : LastWireCall h pre issued m.vsock
  pc : issued.before.RIP.toNat ∈ ReleasePC.frameWrites
  owner : (siteAt h e.before).output = some f.kind
  prepared : PreparedSend m pre issued.before old ch f next b j
  phase : (monAt m h).session.phase = .sending f next
  args : c.args.arg2 = 0x5510e1 ∧ c.args.arg3 = BitVec.ofNat 64 f.encode.size
  fd : ch.call m e c
  channel : (channels (vsockOut m.vsock (history h))).active.lookup ch.socket = some 5000
  source : bytesAt e.before 0x5510e1 f.encode
  completeFrames : framesAt m h = framesAt m pre
  oldBoundary : (rawAt m pre).size = encodedLength (framesAt m pre)
  prefixBytes : rawAt m h = rawAt m pre ++ f.encode.extract 0 (monAt m h).sentBytes
  bounds : (monAt m h).sentBytes < f.encode.size
  cursor : if (monAt m h).sentBytes = 0 then w.tail = none ∧ w.ready = old.ready ∧ w.next = old.next
    else w.tail = some f ∧ w.ready = b ∧ w.next = j
  replyAttempt : f.kind = 0x82 → ∃ i q,
    (monAt m h).active = some i ∧ (monAt m h).attempts[i]? = some q ∧
    q.emittedReply = (if (monAt m h).sentBytes = 0 then none
      else some (f, f.encode.extract 0 (monAt m h).sentBytes))
  iterator : match e.decision with
    | .reply _ => (monAt m h).sentBytes = 0
    | .resume tid _ => ∃ task entry it, e.before.external.task? tid = some task ∧
        task.phase = .blocked entry (.socket (.vsock (.send it))) ∧ it.file = ch.ofd ∧
        it.completed = (monAt m h).sentBytes ∧ it.completed + it.remaining = f.encode.size ∧
        it.buffers = Syscalls.Files.advanceBuffers [⟨0x5510e1, f.encode.size⟩] it.completed
    | _ => False
  record : SendRecord e.before (rxAt m h) f next old

/-- A complete syscall edge and the CALL where its descriptor and buffer were
prepared. The same witness is available on return from the wrapper and at the
caller's checked return, including the REP counter-store continuation. -/
structure ReturnedSend (m : Model) (h : List Edge) (s : KernelState) (w : Cursor)
    (finish : Edge) (ret : Int) (f : Frame) (next : Phase) : Prop where
  completed : ∃ pre callPre issued post old atReturn ch b j c,
    h = pre ++ finish :: post ∧ LastWireCall h callPre issued m.vsock ∧
    finish.call = some c ∧ c.tid = pid1 ∧ c.nr = 1 ∧ c.result = some ret ∧
    PendingSend m pre finish c atReturn callPre issued old ch f next b j ∧
    (ret = Int.ofNat f.encode.size → w.tail = none ∧ w.ready = b ∧ w.next = j ∧
      (next ≠ .paused → (monAt m h).session.phase = next) ∧
      (if s.RIP.toNat = ReleasePC.repCommitted then
        RecordMemory s (rxAt m h) next w.ready w.next else SendRecord s (rxAt m h) f next old))
  register : s.RIP.toNat ∈ ReleasePC.writeRet :: ReleasePC.writeReturns → (s.regValue .rax).toInt = ret
  docLength : s.RIP.toNat = ReleasePC.documentCmp → (s.regValue .r15).toNat = f.encode.size
  checked : s.RIP.toNat ∈ ReleasePC.writeJumps → s.RFLAGS.getLsbD 6 = decide (ret = Int.ofNat f.encode.size)
  /-- Past the REP compare's fall-through, the send wrote the whole frame. -/
  repPath : s.RIP.toNat ∈ [0x400f8e, 0x400f95, 0x400f99, 0x400f9f, 0x400fa2, 0x400fa9] →
    ret = Int.ofNat f.encode.size

structure ReturnedRead (m : Model) (h : List Edge) (s : KernelState) : Prop where
  completed : ∃ pre post callPre issued finish c ret, ∃ (p : ReadPart), ∃ base copied ch,
    h = pre ++ finish :: post ∧ LastWireCall h callPre issued m.vsock ∧ issued.before.RIP.toNat = p.pc ∧
    finish.call = some c ∧ c.tid = pid1 ∧ c.nr = 0 ∧ c.result = some ret ∧ (s.regValue .rax).toInt = ret ∧
    (ch : SessionFd).call m finish c ∧ ReadCursor m pre finish.before p base copied ∧
    c.args.arg2.toNat = base + copied.size ∧ c.args.arg3.toNat = p.capacity - copied.size ∧
    (0 < ret → ∃ bs, returnedBytes finish c c.args.arg2 = some bs ∧ bs.size = ret.toNat ∧
      copied.size + bs.size ≤ p.capacity ∧ bytesAt s base (copied ++ bs)) ∧
    (ret = -4 → ReadCursor m h s p base copied)

structure AttestedKey (m : Model) (h : List Edge) (s : KernelState) (key : ByteArray) : Prop where
  atResponse : ∃ pre e post raw doc, h = pre ++ e :: post ∧ raw ∈ (m.nsm.observe e).2 ∧
    document raw = some doc ∧ sk (rxAt m (pre ++ [e])) = some key
  derived : sk (rxAt m h) = some key
  scalarSize : key.size = 32
  scalar : bytesAt s 0x451040 key

def ReadWrapperCut (m : Model) (h : List Edge) (s : KernelState) : Prop :=
  gateUser s → siteAt h s = .readFrame → s.RIP.toNat ∈ ReleasePC.readWrapper →
    ∃ pre issued, ∃ (p : ReadPart), ∃ base copied ch,
      LastWireCall h pre issued m.vsock true ∧ issued.before.RIP.toNat = p.pc ∧ ReadCursor m h s p base copied ∧
      (ch : SessionFd).live m s ∧ (s.regValue .rdi |>.setWidth 32).toNat = ch.fd ∧
      (s.regValue .rsi).toNat = base + copied.size ∧ (s.regValue .rdx).toNat = p.capacity - copied.size ∧
      base = (match p with | .header => (issued.before.regValue .rsp).toNat + 8 | .body .. => 0x4510c0)

def WriteWrapperCut (m : Model) (h : List Edge) (s : KernelState) (w : Cursor) : Prop :=
  gateUser s → (siteAt h s).writes → s.RIP.toNat ∈ ReleasePC.writeWrapper →
    ∃ pre issued ch f next b j, LastWireCall h pre issued m.vsock true ∧ issued.before.RIP.toNat ∈ ReleasePC.frameWrites ∧
      PreparedSend m pre issued.before w ch f next b j ∧ PreparedSend m h s w ch f next b j ∧
      rawAt m h = rawAt m pre ∧ framesAt m h = framesAt m pre ∧
      (f.kind = 0x82 → ∃ i q, (monAt m h).active = some i ∧
        (monAt m h).attempts[i]? = some q ∧ q.emittedReply = none)

structure WireRefinement (m : Model) (h : List Edge) (s : KernelState) (w : Cursor) : Prop where
  readLoop : ∀ (header : Bool), gateUser s →
    s.RIP.toNat ∈ (if header then [ReleasePC.headerLoop, ReleasePC.headerRead]
      else [ReleasePC.bodyLoop, ReleasePC.bodyRead]) → ∃ (p : ReadPart), ∃ base copied ch,
    p.pc = (if header then ReleasePC.headerRead else ReleasePC.bodyRead) ∧
    ReadCursor m h s p base copied ∧ (ch : SessionFd).live m s ∧
    base = (match p with | .header => (s.regValue .rsp).toNat + 8 | .body .. => 0x4510c0) ∧
    (match p with
     | .header => (s.regValue .r15 |>.setWidth 32).toNat = ch.fd ∧
         (s.regValue .r12).toNat = base + copied.size ∧ (s.regValue .r13).toNat = p.capacity - copied.size
     | .body .. => (s.regValue .r13 |>.setWidth 32).toNat = ch.fd ∧
         (s.regValue .rbp).toNat = base + copied.size ∧ (s.regValue .r15).toNat = p.capacity - copied.size) ∧
    (s.RIP.toNat = p.pc → (s.regValue .rdi |>.setWidth 32).toNat = ch.fd ∧
      (s.regValue .rsi).toNat = base + copied.size ∧ (s.regValue .rdx).toNat = p.capacity - copied.size)
  reading : ∀ d u es c, let e := Edge.mk s d u es
    siteAt h s = .readFrame → e.call = some c → c.tid = pid1 → c.nr = 0 →
    ∃ pre issued, ∃ (p : ReadPart), ∃ base copied ch, LastWireCall h pre issued m.vsock ∧ issued.before.RIP.toNat = p.pc ∧
      ReadCursor m h s p base copied ∧ (ch : SessionFd).call m e c ∧
      base = (match p with | .header => (issued.before.regValue .rsp).toNat + 8 | .body .. => 0x4510c0) ∧
      c.args.arg2.toNat = base + copied.size ∧ c.args.arg3.toNat = p.capacity - copied.size
  prepared : gateUser s → s.RIP.toNat ∈ ReleasePC.frameWrites →
    ∃ ch f next b j, PreparedSend m h s w ch f next b j
  sending : ∀ d u es c, let e := Edge.mk s d u es
    (siteAt h s).writes → e.call = some c → c.tid = pid1 → c.nr = 1 →
    ∃ pre issued old ch f next b j, PendingSend m h e c w pre issued old ch f next b j
  readWrapper : ReadWrapperCut m h s
  writeWrapper : WriteWrapperCut m h s w
  returnedRead : gateUser s → siteAt h s = .readFrame → s.RIP.toNat ∈ ReleasePC.readRet :: ReleasePC.readChecks →
    ReturnedRead m h s
  returnedSend : gateUser s → (siteAt h s).writes → s.RIP.toNat ∈ ReleasePC.writeRet :: ReleasePC.writeChecks →
    ∃ finish ret f next, ReturnedSend m h s w finish ret f next
  record : gateUser s → ReleasePC.recordScrub ≤ s.RIP.toNat → s.RIP.toNat ≤ ReleasePC.recordBack →
    RecordMemory s (rxAt m h) (monAt m h).session.phase w.ready w.next
  attested : ∀ key, siteAt h s ∈ [.attest,.document,.readFrame,.fail] →
    ((monAt m h).session.phase = .load key ∨ ∃ f, (monAt m h).session.phase = .sending f (.load key)) →
    AttestedKey m h s key

/-- The observer accepts one outstanding kill, either during terminal cleanup
or after the absolute deadline sleep on the ordinary collection path. -/
def KillEligible (phase : Phase) (q : Attempt) : Prop :=
  q.kill = none ∧ q.waited = none ∧ q.waitFailed = false ∧
    (q.cleanupNeeded = true ∨ (q.killSleep = true ∧ ∃ keys i release, phase = .collecting keys i release))

/-- The register or saved syscall argument names this attempt's positive fork
result. A present target process still belongs to PID 1. -/
def ActiveKillTarget (m : Model) (h : List Edge) (s : KernelState) (arg : BitVec 64) : Prop :=
  ∃ i q tid, (monAt m h).active = some i ∧ (monAt m h).attempts[i]? = some q ∧
    KillEligible (monAt m h).session.phase q ∧ q.child = some tid ∧ 1 < tid.val ∧ tid.val < pidMaxLimit ∧ arg = BitVec.ofNat 64 tid.val ∧
    s.external.signalGroup? tid = some tid.toProcessId ∧
    ∃ p, s.external.process? tid.toProcessId = some p ∧ p.parentThread = some pid1

structure KillCut (m : Model) (h : List Edge) (s : KernelState) : Prop where
  call : gateUser s → s.RIP.toNat ∈ ReleasePC.killCalls → ActiveKillTarget m h s (s.regValue .rdi)
  syscall : gateUser s → s.RIP.toNat = ReleasePC.killSyscall →
    ActiveKillTarget m h s (s.regValue .rdi) ∧ s.regValue .rsi = 9
  pending : ∀ t entry, s.external.task? pid1 = some t →
    (t.phase = .syscall entry ∨ ∃ reason, t.phase = .blocked entry reason) →
    (Engine.syscallNumber entry.context).toNat = 62 →
    ActiveKillTarget m h s (Engine.syscallArguments entry.context).arg1 ∧
      (Engine.syscallArguments entry.context).arg2 = 9

theorem KillCut.boot {m s} (pc : s.RIP = BitVec.ofNat 64 ReleasePC.entry)
    (user : ∃ t, s.external.task? pid1 = some t ∧ t.phase = .user) : KillCut m [] s := by
  constructor
  · intro _ site
    rw [pc] at site
    exact ((by decide : (BitVec.ofNat 64 ReleasePC.entry).toNat ∉ ReleasePC.killCalls) site).elim
  · intro _ site
    rw [pc] at site
    contradiction
  · intro t entry found phase _
    obtain ⟨initial, lookup, live⟩ := user
    cases Option.some.inj (lookup.symm.trans found)
    rw [live] at phase
    rcases phase with bad | ⟨_, bad⟩ <;> contradiction

/-- Both traces start at the release entry. Every nonempty accepted prefix
retains the read, send, and drain evidence acquired along its actual execution. -/
structure Refinement (m : Model) (h : List Edge) (s : KernelState) (w : Cursor) : Prop where
  wire : h ≠ [] → WireRefinement m h s w
  attempts : AttemptRefinement m (history h)
  machine : Control.MachineControl h s
  kill : KillCut m h s
  lifetime : ChildLifetime h s

/-- SPEC §5.2. The sample and both offsets are in nanoseconds; equality with
the greatest signed ktime is allowed. The raw syscall result fixes the sample. -/
def DeadlinesOverflowAt (t : Nat) : Prop :=
  2^63 - 1 < t + 499700000000 ∨ 2^63 - 1 < t + 500200000000

private theorem checkedPair_none (kill reply limit : Nat) :
    (do guard (kill ≤ limit && reply ≤ limit)
        pure (kill, reply) : Option (Nat × Nat)) = none ↔ limit < kill ∨ limit < reply := by
  by_cases hk : kill ≤ limit <;> by_cases hr : reply ≤ limit <;>
    simp [hk, hr, guard, bind, Option.bind, pure, failure, Alternative.failure] <;> omega

/-- The frozen monitor rejects exactly the samples classified by the invariant. -/
theorem requestDeadlines_overflow (t : Nat) :
    requestDeadlines t 500000 = none ↔ DeadlinesOverflowAt t := by
  have check (ms : Nat) : requestDeadlines t ms = none ↔
      ktimeMax < t + (ms - 300) * 1000000 ∨ ktimeMax < t + (ms + 200) * 1000000 :=
    checkedPair_none _ _ _
  rw [check]
  simp only [Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul, ktimeMax, DeadlinesOverflowAt]

def DeadlineOverflow (e : Edge) : Prop := ∃ c t,
  e.call = some c ∧ c.tid = pid1 ∧ c.nr = 228 ∧ c.args.arg1 = 1 ∧ c.result = some 0 ∧
  timespec e.after c.args.arg2 = some t ∧
  DeadlinesOverflowAt t

def OverflowSeen (h : List Edge) : Prop := ∃ e ∈ h, DeadlineOverflow e

def NoGatePipes (s : KernelState) : Prop :=
  ∀ fd f, descriptorFile? s pid1 fd = some f → ∀ pipe, f.target ≠ .pipe pipe

def AfterOverflow (m : Model) (e : Edge) : Prop :=
  (∀ c, e.call = some c → c.nr ≠ 57) ∧
  (∀ c, e.call = some c → c.tid = pid1 → c.nr = 2 → c.args.arg2 = 0x80201 →
    NoGatePipes e.before) ∧
  ∀ id bytes, SocketOp.stream id bytes ∉ e.events.filterMap m.vsock.output

def OverflowCleanup (m : Model) (h : List Edge) (s : KernelState) : Prop := OverflowSeen h →
  (match (monAt m h).session.phase with | .truncating | .retryTruncate | .paused => True | _ => False) ∧
  (∃ i q t, (monAt m h).active = some i ∧ (monAt m h).attempts[i]? = some q ∧
    q.t = some t ∧ DeadlinesOverflowAt t ∧ q.child = none ∧ q.emittedReply = none) ∧
  (((s.external.current = some pid1 ∧ s.RIP.toNat ∈ ReleasePC.cleanup :: ReleasePC.truncateOpens) ∨
     (monAt m h).truncateAttempted = true) → NoGatePipes s)

structure Endpoint (m : Model) (h : List Edge) (s : KernelState) (w : Cursor) : Prop where
  memory : MachineCuts m h s w
  tail : TailSource m h w.tail
  channels : ChannelFacts m h
  monitor : (monAt m h).valid = true
  bytes : (rawAt m h).toList <+: (planned m h w).flatMap (fun f => f.encode.toList)
  nsm : NSMRequestsOk m (history h) (rxAt m h)
  sockets : EngineSocketFree s
  overflow : OverflowCleanup m h s
  refined : Refinement m h s w
  pid1Quiet : Cleanup.Pid1SignalsQuiet s.external
  pid1Process : Pid1ProcessFacts s.external
  noKvm : LinuxUserProofs.VM.NoKvm s.external

namespace Pid1Entries
namespace Reply

/-- The request the session is serving, or `0` before READY. -/
def phaseIndex : Phase → Option Nat
  | .attest | .drawing .. | .nsm .. | .load .. | .creating .. | .weights .. | .writing .. => some 0
  | .ready _ i | .starting _ i | .forking _ i _ _ | .waitingToKill _ i _ _
  | .collecting _ i _ | .waitingToReply _ i _ _ => some i
  | .sending _ next => phaseIndex next
  | .truncating | .retryTruncate | .paused => none

/-- The phases in which a request can be served. -/
def serving : Phase → Prop
  | .ready .. | .starting .. | .forking .. | .waitingToKill .. | .collecting ..
  | .waitingToReply .. => True
  | _ => False

structure ReplyIndex (m : Model) (h : List Edge) (w : Cursor) : Prop where
  /-- The counter is the session index, or one behind it while a reply is not yet reserved. -/
  next : ∀ i, phaseIndex (monAt m h).session.phase = some i →
    w.next = i ∨ ∃ f nx, (monAt m h).session.phase = .sending f nx ∧ f.kind = 0x82 ∧ w.next + 1 = i
  /-- READY has been reserved in every serving phase, and while a failure or a reply is sent. -/
  ready : serving (monAt m h).session.phase ∨
    (∃ f nx, (monAt m h).session.phase = .sending f nx ∧ serving nx ∧ f.kind ≠ 0x85) → w.ready = true

end Reply
end Pid1Entries

/-- These facts depend on the cursor and the endpoint of the prefix.
Edge safety and deadline ordering restrict directly from the longer history. -/
structure PrefixSnapshot (m : Model) (h : List Edge) (s : KernelState) (w : Cursor) : Prop where
  reached : Reached m h s
  endpoint : Endpoint m h s w
  ledger : Ledger (rxAt m h) (planned m h w) w.ready w.next
  index : Pid1Entries.Reply.ReplyIndex m h w

structure Invariant (m : Model) (h : List Edge) (s : KernelState) (w : Cursor) : Prop where
  reached : Reached m h s
  endpoint : Endpoint m h s w
  edges : ∀ e ∈ h, EdgeFacts m e
  deadlines : h.Pairwise (fun first later => DeadlineOverflow first → AfterOverflow m later)
  ledger : Ledger (rxAt m h) (planned m h w) w.ready w.next
  snapshots : ∀ n e, h[n]? = some e → ∃ prior, PrefixSnapshot m (h.take n) e.before prior
  index : Pid1Entries.Reply.ReplyIndex m h w

theorem Invariant.archive {m h s w} (inv : Invariant m h s w) (n e) (pos : h[n]? = some e) :
    ∃ prior, Endpoint m (h.take n) e.before prior := by
  obtain ⟨prior, snap⟩ := inv.snapshots n e pos
  exact ⟨prior, snap.endpoint⟩

/-- Recover the full source invariant at any earlier CALL in the same trace. -/
theorem Invariant.prefix {m h s w} (inv : Invariant m h s w) (n e) (pos : h[n]? = some e) :
    ∃ prior, Invariant m (h.take n) e.before prior := by
  obtain ⟨prior, snap⟩ := inv.snapshots n e pos
  refine ⟨prior, snap.reached, snap.endpoint, fun edge mem => inv.edges edge (List.mem_of_mem_take mem),
    List.Pairwise.sublist (List.take_sublist n h) inv.deadlines, snap.ledger, ?_, snap.index⟩
  intro j edge found
  have lt : j < n := Nat.lt_of_lt_of_le (List.getElem?_eq_some_iff.mp found).1 (List.length_take_le n h)
  rw [List.getElem?_take_of_lt lt] at found
  rw [List.take_take, Nat.min_eq_left (Nat.le_of_lt lt)]
  exact inv.snapshots j edge found

/-- The witness for a new partial frame is retained across failed writes and
terminal cleanup. Completing it only changes where it appears in 'planned'. -/
inductive WireDelta (rx : Received) (old : List Frame) (w : Cursor) :
    List Frame → Cursor → Prop
  | keep {v} : v.ready = w.ready → v.next = w.next → WireDelta rx old w old v
  | send {v f} : Reserve rx w.ready w.next f v.ready v.next → WireDelta rx old w (old ++ [f]) v

/-- Apply a wire delta to the ledger after extending its received sources. -/
theorem WireDelta.ledger {rx old w new v} (delta : WireDelta rx old w new v)
    (prior : Ledger rx old w.ready w.next) : Ledger rx new v.ready v.next := by
  cases delta with
  | keep b i => simpa [b, i] using prior
  | send auth => exact prior.snoc auth

structure Effect (m : Model) (h : List Edge) (w : Cursor) (e : Edge) (v : Cursor) : Prop where
  edge : EdgeFacts m e
  endpoint : Endpoint m (h ++ [e]) e.after v
  sources : SourcesExtend (rxAt m h) (rxAt m (h ++ [e]))
  overflow : OverflowSeen h → AfterOverflow m e
  wire : WireDelta (rxAt m (h ++ [e])) (planned m h w) w (planned m (h ++ [e]) v) v
  index : Pid1Entries.Reply.ReplyIndex m (h ++ [e]) v

theorem Invariant.extend {m h s w d u es v} (inv : Invariant m h s w)
    (step : Engine.step P s d = .next u es) (effect : Effect m h w ⟨s,d,u,es⟩ v) :
    Invariant m (h ++ [⟨s,d,u,es⟩]) u v := by
  refine ⟨inv.reached.snoc step, effect.endpoint, ?_, ?_, effect.wire.ledger (inv.ledger.rebase effect.sources), ?_, effect.index⟩
  · intro e mem
    rcases List.mem_append.mp mem with mem | mem
    · exact inv.edges e mem
    · obtain rfl := List.mem_singleton.mp mem
      exact effect.edge
  · rw [List.pairwise_append]
    refine ⟨inv.deadlines, by simp, ?_⟩
    intro first mem later last overflow
    obtain rfl := List.mem_singleton.mp last
    exact effect.overflow ⟨first,mem,overflow⟩
  · intro n e pos
    by_cases earlier : n < h.length
    · rw [List.getElem?_append_left earlier] at pos
      rw [List.take_append_of_le_length (Nat.le_of_lt earlier)]
      exact inv.snapshots n e pos
    · rw [List.getElem?_append_right (Nat.le_of_not_gt earlier)] at pos
      cases delta : n - h.length with
      | zero =>
        have eq : n = h.length := by omega
        subst n
        simp only [Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at pos
        subst e
        exact ⟨w, by simpa using (⟨inv.reached, inv.endpoint, inv.ledger, inv.index⟩ : PrefixSnapshot m h s w)⟩
      | succ k => simp [delta] at pos

theorem Invariant.confidential {m h s w} (inv : Invariant m h s w) (gap : Option Gap)
    (safe : ∀ g, gap = some g → g.isEnvironment = true) : Confidential m ⟨h,gap⟩ := by
  obtain ⟨_, ep, edges, _, l, _, _⟩ := inv
  obtain ⟨_, _, ch, valid, bytes, nsm, _, _, _⟩ := ep
  refine ⟨safe, ⟨ch.count,ch.sockets,ch.channel,ch.connects,ch.heartbeat,ch.echo,?_⟩, ?_, nsm⟩
  · intro e mem
    have t := edges e mem
    exact ⟨t.files,t.before,t.after,t.tty,t.permitted⟩
  · have nd := l.budget.distinct
    have full : NoncesDistinct (planned m h w) := nd
    refine ⟨valid, fun f mem => l.authorized f (List.mem_append_left _ mem), ?_, w.tail,
      fun f mem => l.authorized f (List.mem_append_right _ (by simpa using mem)), full, bytes⟩
    unfold NoncesDistinct planned at full
    rw [List.filterMap_append] at full
    exact (List.nodup_append.mp full).1

end ProvableZdr.Gate.Proof
