import ProvableZdr.Gate.Proof.Sub.Pid1Entries.WalkSkel
import ProvableZdr.Gate.Proof.Sub.SealSite.Registers
import ProvableZdr.Gate.Proof.WriteCensus.Step
import ProvableZdr.Gate.Census.Rows.F400980P0
import ProvableZdr.Gate.Census.Rows.F400980P1
import ProvableZdr.Gate.Census.Rows.F400980P2
import ProvableZdr.Gate.Census.Rows.F4000c0

/-! # The read-section walk: one instruction

The layer between a census row and a clause of the walk (`WalkDef.lean`):

* `Sess h h'`: the monitor's session is the same after `h'` as after `h`; `Mem s u`: the static
  BSS bytes and the model file are kept.
* `Post`, `Lands`: the clause owed at the target of a step.
* `Clause.move`: a clause that reads no flag survives a step that keeps the registers it reads.
* `rowStep`, `keepRow`: a row that stores nothing; `jccStep`: a conditional jump.

No lemma here mentions the trace facts (`Trail`); the steps are assembled in `Walk.lean`. -/

namespace ProvableZdr.Gate.Proof.Pid1Entries
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUserProofs.Bridge X86Proofs
open CallSetup Census Contracts.Wire
open Sub.SealSite (Kept kept_of_effect regIx writesOnly)

/-- PID 1's live context. -/
abbrev cap (s : KernelState) : Ctx := Machine.ThreadContext.capture s

/-! ### What a step keeps -/

/-- The monitor's session and the bytes read from the session socket are the same after `h'` as
after `h`. -/
def Sess (h h' : List Edge) : Prop :=
  (monAt installed h').session = (monAt installed h).session ∧
  Contracts.Reply.readsOf installed h' = Contracts.Reply.readsOf installed h

/-- The static BSS bytes and the model file are kept from `s` to `u`. -/
def Mem (s u : KernelState) : Prop :=
  (∀ a, Static a → Control.gateByte u a = Control.gateByte s a) ∧
  (∀ off, Receive.ModelFileReady s off → Receive.ModelFileReady u off)

theorem gateByte_ext {s u : KernelState} (ext : u.external = s.external) (a : Nat) :
    Control.gateByte u a = Control.gateByte s a := by
  unfold Control.gateByte
  rw [ext]

theorem bytesAt_ext {s u : KernelState} (ext : u.external = s.external) {a : Nat} {bs : ByteArray}
    (old : bytesAt s a bs) : bytesAt u a bs := by
  unfold bytesAt memory at old ⊢
  rw [ext]
  exact old

theorem Mem.of_ext {s u : KernelState} (ext : u.external = s.external) : Mem s u :=
  ⟨fun a _ => gateByte_ext ext a, fun _ ready => Receive.ModelFileReady.of_ext ext ready⟩

theorem Fed.move {h0 h h' : List Edge} {A : ByteArray} (sess : Sess h h') (fed : Fed h0 h A) :
    Fed h0 h' A :=
  ⟨sess.1.trans fed.1, sess.2.trans fed.2⟩

theorem Buffered.move {h0 h h' : List Edge} {A : ByteArray} (sess : Sess h h')
    (buf : Buffered h0 h A) : Buffered h0 h' A :=
  ⟨sess.1.trans buf.1, sess.2.trans buf.2⟩

/-! ### The clause parts across a step -/

theorem HeaderPending.move {h0 h h' : List Edge} {ctx ctx' : Ctx} (sess : Sess h h')
    (r13 : ctx'.get .r13 = ctx.get .r13) (c : HeaderPending h0 h ctx) :
    HeaderPending h0 h' ctx' := by
  obtain ⟨A, buf, lt, sum⟩ := c
  exact ⟨A, buf.move sess, lt, by rw [r13]; exact sum⟩

theorem HeaderRet.move {h0 h h' : List Edge} {s u : KernelState} {ctx ctx' : Ctx} (sess : Sess h h')
    (ext : u.external = s.external) (rax : ctx'.get .rax = ctx.get .rax)
    (r13 : ctx'.get .r13 = ctx.get .r13) (c : HeaderRet h0 h s ctx) : HeaderRet h0 h' u ctx' := by
  obtain ⟨A, lt, sum, eintr, pos⟩ := c
  unfold HeaderRet
  rw [rax, r13]
  refine ⟨A, lt, sum, fun e => ⟨(eintr e).1.move sess, fun p => bytesAt_ext ext ((eintr e).2 p)⟩,
    fun p => ?_⟩
  obtain ⟨bs, size, fed, buffer⟩ := pos p
  exact ⟨bs, size, fed.move sess, bytesAt_ext ext buffer⟩

theorem BodyPending.move {h0 h h' : List Edge} {ctx ctx' : Ctx} (sess : Sess h h')
    (r12 : ctx'.get .r12 = ctx.get .r12) (r14 : ctx'.get .r14 = ctx.get .r14)
    (r15 : ctx'.get .r15 = ctx.get .r15) (c : BodyPending h0 h ctx) : BodyPending h0 h' ctx' := by
  obtain ⟨t, n, copied, buf, ok, small, lt, k, len, sum⟩ := c
  unfold BodyPending
  rw [r12, r14, r15]
  exact ⟨t, n, copied, buf.move sess, ok, small, lt, k, len, sum⟩

theorem BodyRet.move {h0 h h' : List Edge} {s u : KernelState} {ctx ctx' : Ctx} (sess : Sess h h')
    (ext : u.external = s.external) (rax : ctx'.get .rax = ctx.get .rax)
    (r12 : ctx'.get .r12 = ctx.get .r12) (r14 : ctx'.get .r14 = ctx.get .r14)
    (r15 : ctx'.get .r15 = ctx.get .r15) (c : BodyRet h0 h s ctx) : BodyRet h0 h' u ctx' := by
  obtain ⟨t, n, copied, ok, small, lt, k, len, sum, eintr, pos⟩ := c
  unfold BodyRet
  rw [rax, r12, r14, r15]
  refine ⟨t, n, copied, ok, small, lt, k, len, sum,
    fun e => ⟨(eintr e).1.move sess, fun p => bytesAt_ext ext ((eintr e).2 p)⟩, fun p => ?_⟩
  obtain ⟨bs, size, fed, buffer⟩ := pos p
  exact ⟨bs, size, fed.move sess, bytesAt_ext ext buffer⟩

theorem Done.move {h0 h h' : List Edge} {s u : KernelState} {ctx ctx' : Ctx} (sess : Sess h h')
    (ext : u.external = s.external)
    (r12 : ctx'.get .r12 = ctx.get .r12) (r14 : ctx'.get .r14 = ctx.get .r14)
    (c : Done h0 h s ctx) : Done h0 h' u ctx' := by
  obtain ⟨t, k, len, frame⟩ := c
  unfold Done
  rw [r12, r14]
  refine ⟨t, k, len, fun lw => ?_⟩
  obtain ⟨body, ok, fed, buffer, size⟩ := frame lw
  exact ⟨body, ok, fed.move sess, bytesAt_ext ext buffer, size⟩

theorem CompleteRead.move {h0 h h' : List Edge} {ctx ctx' : Ctx}
    (input : CompleteRead h0 h ctx) (sess : Sess h h')
    (r12 : ctx'.get .r12 = ctx.get .r12) (r14 : ctx'.get .r14 = ctx.get .r14) :
    CompleteRead h0 h' ctx' := by
  cases input with
  | header hdr sz zero fed kind len canonical ok =>
    exact .header hdr sz zero (fed.move sess) (r12.trans kind) (r14.trans len) canonical ok
  | body t data ok fits fed kind len => exact .body t data ok fits (fed.move sess) (r12.trans kind) (r14.trans len)

theorem DoneRead.move {h0 h h' : List Edge} {s u : KernelState} {ctx ctx' : Ctx}
    (c : DoneRead h0 h s ctx) (sess : Sess h h') (ext : u.external = s.external)
    (r12 : ctx'.get .r12 = ctx.get .r12) (r14 : ctx'.get .r14 = ctx.get .r14) :
    DoneRead h0 h' u ctx' :=
  ⟨c.done.move sess ext r12 r14, c.input.move sess r12 r14⟩

theorem Header.move {h0 h h' : List Edge} {s u : KernelState} {hdr : ByteArray} (sess : Sess h h')
    (ext : u.external = s.external) (c : Header h0 h s hdr) : Header h0 h' u hdr :=
  ⟨c.size, c.fed.move sess, bytesAt_ext ext c.buffer⟩

theorem GoodHeader.move {h0 h h' : List Edge} {s u : KernelState} {hdr : ByteArray}
    (c : GoodHeader h0 h s hdr) (sess : Sess h h') (ext : u.external = s.external) :
    GoodHeader h0 h' u hdr := ⟨c.toHeader.move sess ext, c.magic⟩

theorem Parsed.move {h0 h h' : List Edge} {s u : KernelState} {ctx ctx' : Ctx} {hdr : ByteArray}
    (sess : Sess h h') (ext : u.external = s.external)
    (r12 : ctx'.get .r12 = ctx.get .r12) (r14 : ctx'.get .r14 = ctx.get .r14)
    (c : Parsed h0 h s ctx hdr) : Parsed h0 h' u ctx' hdr :=
  ⟨c.size, c.fed.move sess, bytesAt_ext ext c.word, r14.trans c.r14, r12.trans c.r12, c.magic⟩

/-! ### Clauses that read no flag -/

/-- The registers a clause shape reads. -/
def Loc.reads : Loc → List X86.Syntax.Reg
  | .hdrPend => [.r13]
  | .hdrRet | .hdrCmp | .hdrAdd => [.rax, .r13]
  | .lenWord | .lenStored => [.rax]
  | .lenSwap | .lenDone => [.r14]
  | .parsed | .other | .checked | .done | .loadArm | .weightsArm | .reqArm | .attestArm =>
      [.r12, .r14]
  | .kind _ | .wState | .wCount | .wCmp | .wOther | .wOtherJe | .lenJb | .bodySetup =>
      [.r12, .r14]
  | .bodyBase => [.r12, .r14, .rbp]
  | .opIndex | .tagIndex | .wA | .wPick | .state | .reqMov | .reqOr => [.rax, .r12, .r14]
  | .wRegs => [.rax, .rcx, .r12, .r14]
  | .bodyTop | .bodyPend => [.r12, .r14, .r15]
  | .bodyRet | .bodyCmp | .bodyAdd => [.rax, .r12, .r14, .r15]
  | _ => []

/-- The clause shape reads no status flag. -/
def Loc.flagFree : Loc → Bool
  | .hdrEintr | .hdrSign | .hdrBound | .hdrNext | .lenJe | .lenJne | .zeroJe
  | .bodyEintr | .bodySign | .bodyBound | .bodyNext | .loadJne | .weightsJne | .reqJne
  | .attestJne | .stateJa | .wState | .wCmp | .wA | .wRegs | .wOtherJe | .lenJb => false
  | .magic .raw => true
  | .magic _ => false
  | _ => true

theorem WPhase.move {h0 : List Edge} {s u : KernelState} (ext : u.external = s.external)
    (w : WPhase h0 s) : WPhase h0 u := by
  obtain ⟨kw, keys, j, phase, small, at_⟩ := w
  exact ⟨kw, keys, j, phase, small, bytesAt_ext ext at_⟩

/-- A clause that reads no flag survives a step that keeps the session, the kernel state and the
registers the clause reads. -/
theorem Clause.move {loc : Loc} {h0 h h' : List Edge} {s u : KernelState} {ctx ctx' : Ctx}
    (sess : Sess h h') (ext : u.external = s.external) (ff : loc.flagFree = true)
    (regs : ∀ r ∈ loc.reads, ctx'.get r = ctx.get r) (c : Clause loc h0 h s ctx) :
    Clause loc h0 h' u ctx' := by
  cases loc <;> first | cases ff | skip
  case setup => exact Buffered.move sess c
  case hdrPend => exact HeaderPending.move sess (regs _ (by decide)) c
  case hdrRet => exact HeaderRet.move sess ext (regs _ (by decide)) (regs _ (by decide)) c
  case hdrCmp =>
    refine ⟨HeaderRet.move sess ext (regs _ (by decide)) (regs _ (by decide)) c.1, ?_⟩
    rw [regs .rax (by decide)]; exact c.2
  case hdrAdd =>
    refine ⟨HeaderRet.move sess ext (regs _ (by decide)) (regs _ (by decide)) c.1, ?_⟩
    rw [regs .rax (by decide), regs .r13 (by decide)]; exact c.2
  case magic stage =>
    cases stage <;> first | cases ff | skip
    obtain ⟨hdr, hd, _⟩ := c
    exact ⟨hdr, hd.move sess ext, .inr trivial⟩
  case header =>
    obtain ⟨hdr, hd⟩ := c
    exact ⟨hdr, hd.move sess ext⟩
  case lenWord =>
    obtain ⟨hdr, hd, rax⟩ := c
    exact ⟨hdr, hd.move sess ext, (regs .rax (by decide)).trans rax⟩
  case lenStored =>
    obtain ⟨hdr, hd, word, rax⟩ := c
    exact ⟨hdr, hd.move sess ext, bytesAt_ext ext word, (regs .rax (by decide)).trans rax⟩
  case lenSwap =>
    obtain ⟨hdr, hd, word, r14⟩ := c
    exact ⟨hdr, hd.move sess ext, bytesAt_ext ext word, (regs .r14 (by decide)).trans r14⟩
  case lenDone =>
    obtain ⟨hdr, hd, word, r14⟩ := c
    exact ⟨hdr, hd.move sess ext, bytesAt_ext ext word, (regs .r14 (by decide)).trans r14⟩
  case parsed =>
    obtain ⟨hdr, pr⟩ := c
    exact ⟨hdr, pr.move sess ext (regs _ (by decide)) (regs _ (by decide))⟩
  case opIndex =>
    obtain ⟨hdr, pr, rax⟩ := c
    exact ⟨hdr, pr.move sess ext (regs _ (by decide)) (regs _ (by decide)),
      by rw [regs .rax (by decide)]; exact rax⟩
  case tagIndex =>
    obtain ⟨hdr, pr, rax⟩ := c
    exact ⟨hdr, pr.move sess ext (regs _ (by decide)) (regs _ (by decide)),
      by rw [regs .rax (by decide)]; exact rax⟩
  case other =>
    obtain ⟨hdr, pr, kind⟩ := c
    exact ⟨hdr, pr.move sess ext (regs _ (by decide)) (regs _ (by decide)), kind⟩
  case wPick =>
    obtain ⟨hdr, pr, kind, kw, keys, j, phase, rax⟩ := c
    exact ⟨hdr, pr.move sess ext (regs _ (by decide)) (regs _ (by decide)), kind, kw, keys, j,
      phase, (regs .rax (by decide)).trans rax⟩
  case checked =>
    obtain ⟨hdr, pr, len⟩ := c
    exact ⟨hdr, pr.move sess ext (regs _ (by decide)) (regs _ (by decide)), len⟩
  case kind t =>
    obtain ⟨hdr, pr, kind⟩ := c
    exact ⟨hdr, pr.move sess ext (regs _ (by simp [Loc.reads])) (regs _ (by simp [Loc.reads])),
      kind⟩
  case wCount =>
    obtain ⟨hdr, pr, kind, w⟩ := c
    exact ⟨hdr, pr.move sess ext (regs _ (by decide)) (regs _ (by decide)), kind, w.move ext⟩
  case wOther =>
    obtain ⟨hdr, pr, kind, other⟩ := c
    exact ⟨hdr, pr.move sess ext (regs _ (by decide)) (regs _ (by decide)), kind, other⟩
  case bodySetup =>
    obtain ⟨hdr, pr, nz, ok⟩ := c
    exact ⟨hdr, pr.move sess ext (regs _ (by decide)) (regs _ (by decide)), nz, ok⟩
  case bodyBase =>
    obtain ⟨hdr, pr, nz, ok, rbp⟩ := c
    exact ⟨hdr, pr.move sess ext (regs _ (by decide)) (regs _ (by decide)), nz, ok,
      (regs .rbp (by decide)).trans rbp⟩
  case bodyTop =>
    rcases c with ⟨A, fed, size, r12, r14⟩ | pend
    · exact .inl ⟨A, fed.move sess, size, (regs .r12 (by decide)).trans r12,
        (regs .r14 (by decide)).trans r14⟩
    · exact .inr (BodyPending.move sess (regs _ (by decide)) (regs _ (by decide))
        (regs _ (by decide)) pend)
  case bodyPend =>
    exact BodyPending.move sess (regs _ (by decide)) (regs _ (by decide)) (regs _ (by decide)) c
  case bodyRet =>
    exact BodyRet.move sess ext (regs _ (by decide)) (regs _ (by decide)) (regs _ (by decide))
      (regs _ (by decide)) c
  case bodyCmp =>
    refine ⟨BodyRet.move sess ext (regs _ (by decide)) (regs _ (by decide)) (regs _ (by decide))
      (regs _ (by decide)) c.1, ?_⟩
    rw [regs .rax (by decide)]; exact c.2
  case bodyAdd =>
    refine ⟨BodyRet.move sess ext (regs _ (by decide)) (regs _ (by decide)) (regs _ (by decide))
      (regs _ (by decide)) c.1, ?_⟩
    rw [regs .rax (by decide), regs .r15 (by decide)]; exact c.2
  case done => exact DoneRead.move c sess ext (regs _ (by decide)) (regs _ (by decide))
  case state =>
    obtain ⟨done, b, byte, rax⟩ := c
    exact ⟨done.move sess ext (regs _ (by decide)) (regs _ (by decide)), b,
      (gateByte_ext ext _).trans byte, (regs .rax (by decide)).trans rax⟩
  case loadArm =>
    exact ⟨c.1.move sess ext (regs _ (by decide)) (regs _ (by decide)),
      (gateByte_ext ext _).trans c.2⟩
  case weightsArm =>
    exact ⟨c.1.move sess ext (regs _ (by decide)) (regs _ (by decide)),
      (gateByte_ext ext _).trans c.2⟩
  case reqArm =>
    exact ⟨c.1.move sess ext (regs _ (by decide)) (regs _ (by decide)),
      (gateByte_ext ext _).trans c.2⟩
  case reqMov =>
    obtain ⟨done, byte, rax⟩ := c
    exact ⟨done.move sess ext (regs _ (by decide)) (regs _ (by decide)),
      (gateByte_ext ext _).trans byte,
      by rw [regs .rax (by decide), regs .r12 (by decide)]; exact rax⟩
  case reqOr =>
    obtain ⟨done, byte, rax⟩ := c
    exact ⟨done.move sess ext (regs _ (by decide)) (regs _ (by decide)),
      (gateByte_ext ext _).trans byte,
      by rw [regs .rax (by decide), regs .r12 (by decide)]; exact rax⟩
  case attestArm =>
    exact ⟨c.1.move sess ext (regs _ (by decide)) (regs _ (by decide)),
      (gateByte_ext ext _).trans c.2⟩
  case load => trivial
  case weights => trivial
  case request => trivial
  case attest => trivial

/-! ### The clause owed at the target of a step -/

/-- `ArrivalAt` (`WalkDef.lean`) without its trace facts. -/
def ArrCore (tag state : UInt8) (h0 h : List Edge) (s : KernelState) (ctx : Ctx) : Prop :=
  ∃ body : ByteArray, lengthOk (monAt installed h0).session.phase tag body.size = true ∧
    Fed h0 h (Frame.mk tag body).encode ∧ bytesAt s 0x4510c0 body ∧
    ctx.get .r14 = BitVec.ofNat 64 body.size ∧ Control.gateByte s 0x5510e0 = some state

theorem ArrCore.move {tag state : UInt8} {h0 h h' : List Edge} {s u : KernelState} {ctx ctx' : Ctx}
    (sess : Sess h h') (ext : u.external = s.external) (r14 : ctx'.get .r14 = ctx.get .r14)
    (c : ArrCore tag state h0 h s ctx) : ArrCore tag state h0 h' u ctx' := by
  obtain ⟨body, ok, fed, buffer, len, byte⟩ := c
  exact ⟨body, ok, fed.move sess, bytesAt_ext ext buffer, r14.trans len,
    (gateByte_ext ext _).trans byte⟩

/-- `ReqAt` (`WalkDef.lean`) without its trace facts. -/
def ReqCore (h0 h : List Edge) (s : KernelState) (ctx : Ctx) : Prop :=
  ∃ t : UInt8, (t = 2 ∨ t = 6) ∧ ctx.get .r12 = BitVec.ofNat 64 t.toNat ∧ ArrCore t 3 h0 h s ctx

theorem ReqCore.move {h0 h h' : List Edge} {s u : KernelState} {ctx ctx' : Ctx}
    (sess : Sess h h') (ext : u.external = s.external) (r12 : ctx'.get .r12 = ctx.get .r12)
    (r14 : ctx'.get .r14 = ctx.get .r14) (c : ReqCore h0 h s ctx) : ReqCore h0 h' u ctx' := by
  obtain ⟨t, kind, reg, core⟩ := c
  exact ⟨t, kind, r12.trans reg, core.move sess ext r14⟩

/-- The fact owed at a PC whose clause shape is `ol`. -/
def Post (ol : Option Loc) (h0 h : List Edge) (s : KernelState) (ctx : Ctx) : Prop :=
  match ol with
  | none => True
  | some .load => ArrCore 4 1 h0 h s ctx
  | some .weights => ArrCore 3 2 h0 h s ctx
  | some .request => ReqCore h0 h s ctx
  | some .attest => ArrCore 1 0 h0 h s ctx
  | some loc => Clause loc h0 h s ctx

/-- The fact owed at the target `u` of a step, relative to the origin `h0`. -/
def Lands (h0 h : List Edge) (u : KernelState) : Prop :=
  Post (locTable.lookup u.RIP.toNat) h0 h u (cap u)

theorem Post.move {ol : Option Loc} {h0 h h' : List Edge} {s u : KernelState} {ctx ctx' : Ctx}
    (ok : ol.all Loc.flagFree = true) (sess : Sess h h') (ext : u.external = s.external)
    (regs : ∀ r, ctx'.get r = ctx.get r) (c : Post ol h0 h s ctx) : Post ol h0 h' u ctx' := by
  cases ol with
  | none => trivial
  | some loc =>
    have ff : loc.flagFree = true := ok
    cases loc <;> first
      | exact ArrCore.move sess ext (regs _) c
      | exact ReqCore.move sess ext (regs _) (regs _) c
      | exact Clause.move (loc := _) sess ext ff (fun r _ => regs r) c

theorem lands_of {ol : Option Loc} {h0 h : List Edge} {u : KernelState} {x : BitVec 64}
    (rip : u.RIP = x) (look : locTable.lookup x.toNat = ol) (c : Post ol h0 h u (cap u)) :
    Lands h0 h u := by
  unfold Lands
  rw [rip, look]
  exact c

/-! ### Rows that store nothing -/

theorem _root_.ProvableZdr.Gate.Proof.Sub.SealSite.Kept.get {d : X86.Syntax.Reg} {s u : KernelState}
    (k : Kept d s u) (r : X86.Syntax.Reg) (ne : r ≠ d) : (cap u).get r = (cap s).get r :=
  k.regs r ne

theorem flatMap_writeBytes_nil {e : X86Proofs.Effect}
    (noMem : WriteCensus.effectNoMemWrites e = true) : e.writes.flatMap writeBytes = [] := by
  simp only [WriteCensus.effectNoMemWrites, Bool.not_eq_true', List.any_eq_false] at noMem
  rw [List.flatMap_eq_nil_iff]
  intro w mem
  rcases w with @⟨n, dst, val⟩
  cases dst with
  | mem addr => exact absurd (show true = true from rfl) (noMem ⟨.mem addr, val⟩ mem)
  | _ => rfl

/-- A row that stores nothing leaves the kernel state alone. -/
theorem plain {h s i u es} (row : GateEffectSite) (m : Control.MachineControl h s)
    (active : Control.selected s) (pc : s.RIP = row.pc)
    (step : Engine.step P s (.run i) = .next u es)
    (noMem : ∀ st, WriteCensus.effectNoMemWrites (row.effect st) = true) :
    (row.effect (attemptState s i.bits)).Holds s u ∧ u.external = s.external := by
  obtain ⟨eff, ext⟩ := WriteCensus.gateStepExactBacking row m active pc step
  rw [flatMap_writeBytes_nil (noMem _)] at ext
  exact ⟨eff, ext⟩

/-- A step along a row that stores nothing: the clause at the next PC from the row's effect. -/
theorem rowStep {h h' h0 : List Edge} {s u : KernelState} {i es} (row : GateEffectSite)
    (next : BitVec 64) (ol : Option Loc) (m : Control.MachineControl h s)
    (active : Control.selected s) (step : Engine.step P s (.run i) = .next u es)
    (pc : s.RIP = row.pc)
    (post : (row.effect (attemptState s i.bits)).Holds s u → u.external = s.external →
      Post ol h0 h' u (cap u))
    (look : locTable.lookup next.toNat = ol := by decide)
    (rip : ∀ st, (row.effect st).rip = next := by intro _; rfl)
    (noMem : ∀ st, WriteCensus.effectNoMemWrites (row.effect st) = true := by intro _; rfl) :
    Mem s u ∧ Lands h0 h' u := by
  obtain ⟨eff, ext⟩ := plain row m active pc step noMem
  exact ⟨Mem.of_ext ext, lands_of (eff.rip.trans (rip _)) look (post eff ext)⟩

/-- A step along a row that stores nothing and assigns at most `d`, under a clause that reads
neither `d` nor a flag: the same clause at the next PC. -/
theorem keepRow {h h' h0 : List Edge} {s u : KernelState} {i es} (row : GateEffectSite)
    (d : X86.Syntax.Reg) (next : BitVec 64) (loc : Loc) (m : Control.MachineControl h s)
    (active : Control.selected s) (step : Engine.step P s (.run i) = .next u es)
    (pc : s.RIP = row.pc) (sess : Sess h h') (c : Clause loc h0 h s (cap s))
    (free : d ∉ loc.reads := by decide)
    (ff : loc.flagFree = true ∧ loc ≠ .load ∧ loc ≠ .weights ∧ loc ≠ .request ∧ loc ≠ .attest :=
      by decide)
    (look : locTable.lookup next.toNat = some loc := by decide)
    (rip : ∀ st, (row.effect st).rip = next := by intro _; rfl)
    (noMem : ∀ st, WriteCensus.effectNoMemWrites (row.effect st) = true := by intro _; rfl)
    (only : ∀ st, writesOnly (row.effect st).components d = true := by intro _; rfl) :
    Mem s u ∧ Lands h0 h' u := by
  refine rowStep row next (some loc) m active step pc (fun eff ext => ?_) look rip noMem
  have k : Kept d s u := kept_of_effect eff (only _)
  have moved : Clause loc h0 h' u (cap u) :=
    Clause.move (ctx := cap s) sess ext ff.1 (fun r mem => k.regs r fun eq => free (eq ▸ mem)) c
  cases loc <;> first
    | exact moved
    | exact absurd rfl ff.2.1
    | exact absurd rfl ff.2.2.1
    | exact absurd rfl ff.2.2.2.1
    | exact absurd rfl ff.2.2.2.2

/-! ### Jumps -/

/-- A conditional jump: the clause of each target, proved at the source, moves to the target. -/
theorem jccStep {h h' h0 : List Edge} {s u : KernelState} {i es} (f : JumpForm)
    (cc : BitVec 4) (a : BitVec 64) (ot of_ : Option Loc) (m : Control.MachineControl h s)
    (active : Control.selected s) (step : Engine.step P s (.run i) = .next u es)
    (pc : s.RIP = a) (sess : Sess h h')
    (taken : Taken cc (cap s) → Post ot h0 h s (cap s))
    (fall : ¬ Taken cc (cap s) → Post of_ h0 h s (cap s))
    (form : (∃ d, f = .jcc8 cc d) ∨ (∃ d, f = .jcc32 cc d) := by first
      | exact .inl ⟨_, rfl⟩ | exact .inr ⟨_, rfl⟩)
    (checked : f.check a = true := by decide +kernel)
    (lookT : locTable.lookup (f.target a).toNat = ot := by decide)
    (lookF : locTable.lookup (BitVec.add a (BitVec.ofNat 64 f.length)).toNat = of_ := by decide)
    (okT : ot.all Loc.flagFree = true := by decide)
    (okF : of_.all Loc.flagFree = true := by decide)
    (range : 0x400000 ≤ a.toNat ∧ a.toNat < 0x407000 := by decide) : Mem s u ∧ Lands h0 h' u := by
  have lo : 0x400000 ≤ s.RIP.toNat ∧ s.RIP.toNat < 0x407000 := by
    rw [pc]
    exact range
  obtain ⟨_, ext, gpr, target⟩ :=
    Receive.jumpForm_step_exact f m active lo.1 lo.2 (by rw [pc]; exact checked) step
  have regs : ∀ r, (cap u).get r = (cap s).get r := fun r => by
    change u.regValue r = s.regValue r
    unfold X86.State.regValue
    simp only [gpr]
  have rip : u.RIP = if condHolds cc (StatusFlags.ofRFLAGS s.RFLAGS) then f.target s.RIP
      else BitVec.add s.RIP (BitVec.ofNat 64 f.length) := by
    rcases form with ⟨d, rfl⟩ | ⟨d, rfl⟩ <;> exact target
  refine ⟨Mem.of_ext ext, ?_⟩
  by_cases t : Taken cc (cap s)
  · have cond : condHolds cc (StatusFlags.ofRFLAGS s.RFLAGS) = true := t
    rw [cond, pc] at rip
    simp only [↓reduceIte] at rip
    exact lands_of rip lookT (Post.move okT sess ext regs (taken t))
  · have cond : condHolds cc (StatusFlags.ofRFLAGS s.RFLAGS) = false := by
      cases c : condHolds cc (StatusFlags.ofRFLAGS s.RFLAGS) with
      | false => rfl
      | true => exact (t c).elim
    rw [cond, pc] at rip
    simp only [Bool.false_eq_true, ↓reduceIte] at rip
    exact lands_of rip lookF (Post.move okF sess ext regs (fall t))

/-! ### Flags -/

theorem bv_sub_eq_zero {n : Nat} {x y : BitVec n} : x - y = 0 ↔ x = y := by
  constructor
  · intro zero
    have back := BitVec.sub_add_cancel x y
    rw [zero] at back
    simpa using back.symm
  · rintro rfl
    exact BitVec.sub_self _

/-- After `cmp x, y`: equal exactly when ZF is set. -/
theorem cmp_zf {n : Nat} {x y : BitVec n} {f : StatusFlags}
    (al : (StatusFlagsOutcome.ofStatusFlags (cmpSpec x y)).Allows f) : f.ZF = true ↔ x = y := by
  have zf : f.ZF = (x - y == 0) := al.2.2.2.1
  rw [zf, beq_iff_eq]
  exact bv_sub_eq_zero

/-- After `cmp x, y`: below exactly when CF is set. -/
theorem cmp_cf {n : Nat} {x y : BitVec n} {f : StatusFlags}
    (al : (StatusFlagsOutcome.ofStatusFlags (cmpSpec x y)).Allows f) :
    f.CF = true ↔ x.toNat < y.toNat := by
  have cf : f.CF = decide (x.toNat < y.toNat) := al.1
  rw [cf, decide_eq_true_iff]

theorem toInt_pos {r : BitVec 64} (nz : r ≠ 0) (pos : r.msb = false) : 0 < r.toInt := by
  rw [BitVec.toInt_eq_msb_cond, pos]
  have : r.toNat ≠ 0 := fun z => nz (BitVec.eq_of_toNat_eq z)
  simp only [Bool.false_eq_true, ↓reduceIte]
  omega

theorem toNat_pos_of_toInt {r : BitVec 64} (pos : 0 < r.toInt) : 0 < r.toNat := by
  rcases Nat.eq_zero_or_pos r.toNat with z | q
  · have zero : r = 0 := BitVec.eq_of_toNat_eq z
    subst zero
    simp at pos
  · exact q

/-! ### The step of one main-body PC -/

/-- The step from the main-body PC `a`, whose clause shape is `ol`: under the clause at the source,
the static memory is kept and the clause of the target holds. -/
def StepFrom (a : BitVec 64) (ol : Option Loc) : Prop :=
  ∀ {h h' h0 : List Edge} {s u : KernelState} {w : Cursor} {i : StepInputs} {es : List Event},
    Invariant installed h s w → Control.selected s → Engine.step P s (.run i) = .next u es →
    s.RIP = a → s.regValue .rsp = 0x44bfa0 → Sess h h' →
    Receiving (monAt installed h0).session.phase → Post ol h0 h s (cap s) →
    Mem s u ∧ Lands h0 h' u

/-! ### The header loop -/

theorem s_b66 : StepFrom 0x400b66 (some .setup) := fun inv active step pc _ sess _ c =>
  keepRow F400980P0.row400b66 .r12 0x400b69 .setup inv.endpoint.refined.machine active step pc sess c

theorem s_b69 : StepFrom 0x400b69 (some .setup) := fun inv active step pc _ sess _ c =>
  rowStep F400980P0.row400b69 0x400b6f (some .hdrPend) inv.endpoint.refined.machine active step pc
    fun eff _ => by
      have r13 : (cap _).get .r13 = 8 := eff.writes
      exact ⟨.empty, Buffered.move sess c, by decide, by rw [r13]; rfl⟩

theorem s_b6f : StepFrom 0x400b6f (some .hdrPend) := fun inv active step pc _ sess _ c =>
  keepRow F400980P0.row400b6f .rsp 0x400b70 .hdrPend inv.endpoint.refined.machine active step pc sess c

theorem s_b70 : StepFrom 0x400b70 (some .hdrPend) := fun inv active step pc _ sess _ c =>
  keepRow F400980P0.row400b70 .rdi 0x400b73 .hdrPend inv.endpoint.refined.machine active step pc sess c

theorem s_b73 : StepFrom 0x400b73 (some .hdrPend) := fun inv active step pc _ sess _ c =>
  keepRow F400980P0.row400b73 .rsi 0x400b76 .hdrPend inv.endpoint.refined.machine active step pc sess c

theorem s_b76 : StepFrom 0x400b76 (some .hdrPend) := fun inv active step pc _ sess _ c =>
  keepRow F400980P0.row400b76 .rdx 0x400b79 .hdrPend inv.endpoint.refined.machine active step pc sess c

theorem s_b7e : StepFrom 0x400b7e (some .hdrRet) := fun {h h' h0 s u w i es} inv active step pc _ sess _ c =>
  rowStep F400980P0.row400b7e 0x400b82 (some .hdrEintr) inv.endpoint.refined.machine active step pc
    fun eff ext => by
      have k : Kept .rsp s u := kept_of_effect eff rfl
      have al : (StatusFlagsOutcome.ofStatusFlags (cmpSpec (s.regValue .rax)
          ((0xfc : BitVec 8).signExtend 64))).Allows (StatusFlags.ofRFLAGS u.RFLAGS) := eff.flags
      refine ⟨HeaderRet.move sess ext (k.get .rax (by decide)) (k.get .r13 (by decide)) c, fun t => ?_⟩
      have eq : s.regValue .rax = _ := (cmp_zf al).mp t
      change (u.regValue .rax).toInt = -4
      rw [k.regs _ (by decide), eq]
      rfl

theorem s_b82 : StepFrom 0x400b82 (some .hdrEintr) := fun inv active step pc _ sess _ c =>
  jccStep (.jcc8 4 0xec) 4 0x400b82 (some .hdrPend) (some .hdrRet) inv.endpoint.refined.machine
    active step pc sess
    (fun t => by
      obtain ⟨⟨A, lt, sum, eintr, _⟩, minus⟩ := c
      exact ⟨A, (eintr (minus t)).1, lt, sum⟩)
    (fun _ => c.1)

theorem s_b84 : StepFrom 0x400b84 (some .hdrRet) := fun {h h' h0 s u w i es} inv active step pc _ sess _ c =>
  rowStep F400980P0.row400b84 0x400b87 (some .hdrSign) inv.endpoint.refined.machine active step pc
    fun eff ext => by
      have k : Kept .rsp s u := kept_of_effect eff rfl
      have al : (testFlags (s.regValue .rax &&& s.regValue .rax)).Allows
          (StatusFlags.ofRFLAGS u.RFLAGS) := eff.flags
      refine ⟨HeaderRet.move sess ext (k.get .rax (by decide)) (k.get .r13 (by decide)) c, fun nt => ?_⟩
      have zf : (StatusFlags.ofRFLAGS u.RFLAGS).ZF = (s.regValue .rax &&& s.regValue .rax == 0) :=
        al.2.2.2.1
      have sf : (StatusFlags.ofRFLAGS u.RFLAGS).SF = (s.regValue .rax &&& s.regValue .rax).msb :=
        al.2.2.2.2.1
      have of_ : (StatusFlags.ofRFLAGS u.RFLAGS).OF = false := al.2.2.2.2.2
      rw [BitVec.and_self] at zf sf
      change (u.regValue .rax).toInt > 0
      rw [k.regs _ (by decide)]
      have cond : condHolds 14 (StatusFlags.ofRFLAGS u.RFLAGS) = false := by
        cases c : condHolds 14 (StatusFlags.ofRFLAGS u.RFLAGS) with
        | false => rfl
        | true => exact (nt c).elim
      have both : ((StatusFlags.ofRFLAGS u.RFLAGS).ZF ||
          ((StatusFlags.ofRFLAGS u.RFLAGS).SF != (StatusFlags.ofRFLAGS u.RFLAGS).OF)) = false := cond
      rw [zf, sf, of_] at both
      simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq, bne_eq_false_iff_eq] at both
      exact toInt_pos both.1 both.2

theorem s_b87 : StepFrom 0x400b87 (some .hdrSign) := fun inv active step pc _ sess _ c =>
  jccStep (.jcc32 14 0xfffffe19) 14 0x400b87 none (some .hdrCmp) inv.endpoint.refined.machine
    active step pc sess (fun _ => trivial) (fun nt => ⟨c.1, c.2 nt⟩)

theorem s_b8d : StepFrom 0x400b8d (some .hdrCmp) := fun {h h' h0 s u w i es} inv active step pc _ sess _ c =>
  rowStep F400980P0.row400b8d 0x400b90 (some .hdrBound) inv.endpoint.refined.machine active step pc
    fun eff ext => by
      have k : Kept .rsp s u := kept_of_effect eff rfl
      have al : (StatusFlagsOutcome.ofStatusFlags (cmpSpec (s.regValue .r13)
          (s.regValue .rax))).Allows (StatusFlags.ofRFLAGS u.RFLAGS) := eff.flags
      have rax : (cap u).get .rax = (cap s).get .rax := k.regs _ (by decide)
      have r13 : (cap u).get .r13 = (cap s).get .r13 := k.regs _ (by decide)
      refine ⟨HeaderRet.move sess ext rax r13 c.1, by rw [rax]; exact c.2, fun nt => ?_⟩
      rw [rax, r13]
      exact Nat.le_of_not_lt fun lt => nt ((cmp_cf al).mpr lt)

theorem s_b90 : StepFrom 0x400b90 (some .hdrBound) := fun inv active step pc _ sess _ c =>
  jccStep (.jcc32 2 0xfffffe10) 2 0x400b90 none (some .hdrAdd) inv.endpoint.refined.machine
    active step pc sess (fun _ => trivial) (fun nt => ⟨c.1, c.2.1, c.2.2 nt⟩)

theorem s_b96 : StepFrom 0x400b96 (some .hdrAdd) := fun inv active step pc _ sess _ c =>
  keepRow F400980P0.row400b96 .r12 0x400b99 .hdrAdd inv.endpoint.refined.machine active step pc sess c

theorem s_b99 : StepFrom 0x400b99 (some .hdrAdd) := fun {h h' h0 s u w i es} inv active step pc _ sess _ c =>
  rowStep F400980P0.row400b99 0x400b9c (some .hdrNext) inv.endpoint.refined.machine active step pc
    fun eff ext => by
      obtain ⟨⟨A, lt, sum, _, pos⟩, positive, bound⟩ := c
      obtain ⟨bs, size, fed, buffer⟩ := pos positive
      have r13 : (cap u).get .r13 = s.regValue .r13 - s.regValue .rax := eff.writes
      have al : (StatusFlagsOutcome.ofStatusFlags (subSpec (s.regValue .r13)
          (s.regValue .rax)).2).Allows (StatusFlags.ofRFLAGS u.RFLAGS) := eff.flags
      have zf : (StatusFlags.ofRFLAGS u.RFLAGS).ZF = (s.regValue .r13 - s.regValue .rax == 0) :=
        al.2.2.2.1
      have some := toNat_pos_of_toInt positive
      change 0 < (s.regValue .rax).toNat at some
      change (s.regValue .rax).toNat ≤ (s.regValue .r13).toNat at bound
      change (s.regValue .r13).toNat + A.size = 8 at sum
      change bs.size = (s.regValue .rax).toNat at size
      refine ⟨A ++ bs, ?_, ?_, fed.move sess, bytesAt_ext ext buffer, ?_⟩
      · rw [ByteArray.size_append]; omega
      · rw [r13, BitVec.toNat_sub_of_le (BitVec.le_def.mpr bound), ByteArray.size_append]; omega
      · rw [r13]
        change (!(StatusFlags.ofRFLAGS u.RFLAGS).ZF) = true ↔ _
        rw [zf]
        simp

theorem s_b9c : StepFrom 0x400b9c (some .hdrNext) := fun {h h' h0 s u w i es} inv active step pc _ sess recv c =>
  jccStep (.jcc8 5 0xd2) 5 0x400b9c (some .hdrPend) (some (.magic .raw)) inv.endpoint.refined.machine
    active step pc sess
    (fun t => by
      obtain ⟨A, some, sum, fed, _, flag⟩ := c
      have nz : (cap s).get .r13 ≠ 0 := flag.mp t
      have pos : 0 < ((cap s).get .r13).toNat := by
        rcases Nat.eq_zero_or_pos ((cap s).get .r13).toNat with z | q
        · exact (nz (BitVec.eq_of_toNat_eq z)).elim
        · exact q
      have short : A.size < 8 := by omega
      refine ⟨A, ?_, short, sum⟩
      have part := partial_header (s := {(monAt installed h0).session with pending := .empty})
        recv A (by change (ByteArray.empty ++ A).size < 8; rw [ByteArray.empty_append]; exact short)
      refine ⟨?_, fed.2⟩
      rw [fed.1, part]
      change _ = {(monAt installed h0).session with pending := A}
      simp only [ByteArray.empty_append])
    (fun nt => by
      obtain ⟨A, _, sum, fed, buffer, flag⟩ := c
      have zero : (cap s).get .r13 = 0 := Classical.byContradiction fun ne => nt (flag.mpr ne)
      rw [zero] at sum
      exact ⟨A, ⟨by simpa using sum, fed, buffer⟩, .inr trivial⟩)

end ProvableZdr.Gate.Proof.Pid1Entries
