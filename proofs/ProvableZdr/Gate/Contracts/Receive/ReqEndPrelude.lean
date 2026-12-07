import ProvableZdr.Gate.Contracts.Receive.ReqEndRows
import ProvableZdr.Gate.Proof.ReceiveReqOrigin
import ProvableZdr.Gate.Contracts.CallSetup.ParkedContext
import ProvableZdr.Gate.Contracts.CallSetup.VisibleHistory
import ProvableZdr.Gate.Contracts.Coverage.LiveFramesOwn
import ProvableZdr.Gate.Proof.Machine.Pid1Phase
import ProvableZdr.Gate.Contracts.CallSetup.FrameInterval
import ProvableZdr.Gate.Contracts.CallSetup.ParentVisibility
import ProvableZdr.Gate.Contracts.Wire.AttestRequestMemory
import ProvableZdr.Gate.Contracts.Wire.Syscall
import ProvableZdr.Gate.Proof.AttestSiteRows
import ProvableZdr.Gate.Proof.CallActor

/-! # Forward control-flow closure for the REQ and END sites

Proves `SiteNoCompletedCall .request`, `SiteNoCompletedCall .finish`, and the full
`SiteEmission MachineInv .request` and `SiteEmission MachineInv .finish` obligations.

From any state at `.request` or `.finish` with a pending or blocked PID-1 syscall,
`record_site_origin` recovers the latest `0x400e89` entry marker.
* If `outstandingChild pre = some tid`, every instruction of the unconditional prologue
  `0x400e89 .. 0x400020` preserves the visible parent context and child accounting, so entering
  `gate_phase` (`0x4011a0`, outside `ChildWindow`) contradicts `ChildLifetime.parent`.
* If `outstandingChild pre = none`, `Solo pid1` holds at `0x400e89` (and on the 4-instruction
  tag check `0x400e7a..0x400e83` preceding `.request`), giving `(r12).setWidth 32 ∈ {2, 6}`.
  A 7-region forward invariant tracks `Solo pid1`, the prologue op register (`r12`/`rdx`/`rax`),
  the call stack suffix, and `LiveCrypto` across `0x401256` (`aes128gcm_decrypt_in_place`).
  All 169 reachable PCs have zero syscalls and exit only through `0x400083` (`.cleanup`),
  `0x400eb5` (`.launch`), or `0x40105c` (`.fail`), contradicting `enterSite = none` and a
  pending/blocked PID-1 syscall.

External premises remain explicit named arguments:
* `Pid1NotExec` (`Pid1Phase`)
* `GateTransferCoverage` (`Coverage.gateTransferCoverage_of_machine`)
* `Coverage.Pid1LiveFramesOwn` (`Contracts/Coverage/LiveFramesOwn.lean`)
* `Pid1RetAlignedOwn` (own-history RET alignment of `Pid1Stack.frames`)
* `Pid1VisibleKept` (visible-context slice of `Pid1Phase.reply` / `Pid1Phase.resume`)
* `Pid1OnlyStartEntersMain` (slice of `run_census` for entry into `gate_main`)
* `Pid1ReplyFrame`, `Pid1ResumeFrame` (exact types of `Pid1Phase.reply` / `resume`)
* `ReachedMachineInv` (joint induction of `ZdrObligations` for `MachineInv`)
-/

namespace ProvableZdr.Gate.Proof.Receive
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUserProofs.Bridge
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.Lift CallSetup CryptoBridge

/-! ### External named premises -/

/-- Own-history RET alignment (matching `Pid1Stack.frames`). -/
def Pid1RetAlignedOwn : Prop :=
  ∀ {h s w}, Invariant installed h s w → Control.selected s →
    0x400000 ≤ s.RIP.toNat → s.RIP.toNat < 0x407000 →
    Qemu.image.byte (0x23000 + (s.RIP.toNat - 0x400000)) = 0xc3 →
    ∃ f tail, callStack h = f :: tail ∧ stackPtr s = f.slot

/-- `Pid1RetAlignedOwn` at one state of a history. -/
def Pid1RetAlignedAt (h : List Edge) (s : KernelState) : Prop :=
  ∀ {w}, Invariant installed h s w → Control.selected s →
    0x400000 ≤ s.RIP.toNat → s.RIP.toNat < 0x407000 →
    Qemu.image.byte (0x23000 + (s.RIP.toNat - 0x400000)) = 0xc3 →
    ∃ f tail, callStack h = f :: tail ∧ stackPtr s = f.slot

/-- `Coverage.Pid1LiveFramesOwn` at one state of a history. -/
def LiveFramesAt (h : List Edge) (s : KernelState) : Prop :=
  ∀ {w}, Invariant installed h s w → LiveFrames h s

/-- PID 1's visible context is inside `gate_main` (`[0x400980, 0x4011a0)`). -/
def InMain (s : KernelState) : Prop :=
  ∃ ctx, Control.scrubContext s = some ctx ∧ 0x400980 ≤ ctx.RIP.toNat ∧ ctx.RIP.toNat < 0x4011a0

/-- Slice of the shared forward instruction census (`run_census`):
the only PID-1 instruction outside `gate_main` (`[0x400980, 0x4011a0)`) that enters `gate_main`
without popping a return frame is `0x40000a` (`call 0x400980 <gate_main>`). -/
def Pid1OnlyStartEntersMain : Prop :=
  ∀ {h s w i u es}, Invariant installed h s w → MachineInv s → Control.selected s →
    Engine.step P s (.run i) = .next u es →
    (s.RIP.toNat < 0x400980 ∨ 0x4011a0 ≤ s.RIP.toNat) →
    stackChange ⟨s, .run i, u, es⟩ ≠ .pop →
    InMain u → s.RIP = 0x40000a

/-- `Pid1OnlyStartEntersMain` at one source state. -/
def Pid1OnlyStartAt (h : List Edge) (s : KernelState) : Prop :=
  ∀ {w i u es}, Invariant installed h s w → MachineInv s → Control.selected s →
    Engine.step P s (.run i) = .next u es →
    (s.RIP.toNat < 0x400980 ∨ 0x4011a0 ≤ s.RIP.toNat) →
    stackChange ⟨s, .run i, u, es⟩ ≠ .pop →
    InMain u → s.RIP = 0x40000a

/-- Exact signature of `Pid1Phase.reply`. -/
def Pid1ReplyFrame : Prop :=
  ∀ {h s w u es answers}, Invariant installed h s w → MachineInv s →
    Engine.step P s (.reply answers) = .next u es → Coverage.CtxFrame s u

/-- Exact signature of `Pid1Phase.resume`. -/
def Pid1ResumeFrame : Prop :=
  ∀ {h s w u es tid answers}, Invariant installed h s w → MachineInv s →
    Engine.step P s (.resume tid answers) = .next u es → Coverage.CtxFrame s u

/-- Joint machine invariant on every reached invariant state (supplied by `ZdrObligations`). -/
def ReachedMachineInv : Prop :=
  ∀ {h s w}, Invariant installed h s w → MachineInv s

/-! ### Basic helpers -/

theorem solo_of_selected {h s w} (inv : Invariant installed h s w)
    (sel : Control.selected s) (noChild : outstandingChild h = none) : Solo pid1 s := by
  have dom : ProcessDomain s.external none := noChild ▸ inv.endpoint.refined.lifetime.domain
  obtain ⟨t, lookup, user⟩ := (Option.any_eq_true _ _).mp sel.2
  exact ⟨sel.1, ⟨t, lookup, by cases ph : t.phase <;> simp_all [Task.Phase.isUser]⟩,
    dom.onlyTask, dom.noExternalZombie inv.endpoint.pid1Process⟩

theorem selected_of_solo {s} (solo : Solo pid1 s) : Control.selected s := by
  obtain ⟨t, lookup, user⟩ := solo.user
  exact ⟨solo.current, by simp [lookup, user, Task.Phase.isUser]⟩

theorem selected_of_tables {s u} (sel : Control.selected s) (tables : KernelTables s u) :
    Control.selected u :=
  ⟨(tables.project KernelData.current (fun _ _ => rfl)).trans sel.1,
    tables.project (fun k => k.task? pid1) (fun _ _ => rfl) ▸ sel.2⟩

theorem scrub_none_of_call {s d u es c} (call : (Edge.mk s d u es).call = some c)
    (pid : c.tid = pid1) : Control.scrubContext s = none := by
  cases d <;> simp only [Edge.call] at call <;> try contradiction
  case reply answers =>
    cases cur : s.external.current with
    | none => simp [cur] at call
    | some tid =>
      cases pend : s.external.pendingSyscall? tid with
      | none => simp [cur, pend] at call
      | some caller =>
        simp only [cur, pend, bind, Option.bind, pure, Option.some.injEq] at call
        subst c
        change tid = pid1 at pid
        subst tid
        exact pending_parent_hidden caller
  case resume tid answers =>
    cases found : s.external.task? tid with
    | none => simp [found] at call
    | some task =>
      cases ph : task.phase <;> simp only [found, ph, bind, Option.bind, pure, Option.some.injEq] at call <;>
        try contradiction
      case blocked entry wait =>
        subst c
        change tid = pid1 at pid
        subst tid
        simp [Control.scrubContext, found, ph]

theorem enterSite_some_at_stop {s} (sel : Control.selected s)
    (stop : s.RIP = 0x400083 ∨ s.RIP = 0x400eb5 ∨ s.RIP = 0x40105c) :
    enterSite s ≠ none := by
  rcases stop with pc | pc | pc <;>
    simp [enterSite, sel.1, sel.2, pc, ReleasePC.failHeaders]

theorem outstanding_snoc_noCall (h : List Edge) (e : Edge) (noCall : e.call = none) :
    outstandingChild (h ++ [e]) = outstandingChild h := by
  rw [outstandingChild_snoc, childAfter, noCall]

theorem scrubContext_network {s u : KernelState} {id ev es}
    (step : Engine.step P s (.network id ev) = .next u es) :
    Control.scrubContext u = Control.scrubContext s := by
  have view := congrArg EngineProjection.EngineSocketView.machine (EngineProjection.network_view step)
  change EngineProjection.withoutNetworkObjects u = EngineProjection.withoutNetworkObjects s at view
  have tasks : u.external.task? pid1 = s.external.task? pid1 := by
    have h := congrArg (fun z : KernelState => z.external.tasks.get? pid1) view
    simpa [EngineProjection.withoutNetworkObjects, KernelData.task?] using h
  have cur : u.external.current = s.external.current := by
    have h := congrArg (fun z : KernelState => z.external.current) view
    simpa [EngineProjection.withoutNetworkObjects] using h
  have cap : Machine.ThreadContext.capture u = Machine.ThreadContext.capture s := by
    have h := congrArg Machine.ThreadContext.capture view
    simpa [EngineProjection.withoutNetworkObjects] using h
  simp only [Control.scrubContext, tasks, cur, cap]

theorem reached_bounds {pc : Nat} (h : ReleasePC.reached pc = true) :
    0x400000 ≤ pc ∧ pc < 0x407000 := by
  unfold ReleasePC.reached ReleasePC.entry at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  refine ⟨h.1, Classical.byContradiction fun hge => ?_⟩
  have hsz : (privconst% ProvableZdr.Gate.Proof.ReleaseSites ProvableZdr.Gate.Proof.ReleasePC.reachedWords).size ≤ 448 := by
    decide +kernel
  have hout : (privconst% ProvableZdr.Gate.Proof.ReleaseSites ProvableZdr.Gate.Proof.ReleasePC.reachedWords).size ≤
      (pc - 0x400000) / 64 := by omega
  have hnone : (privconst% ProvableZdr.Gate.Proof.ReleaseSites ProvableZdr.Gate.Proof.ReleasePC.reachedWords)[(pc - 0x400000) / 64]? = none :=
    Array.getElem?_eq_none hout
  have hbit := h.2
  rw [hnone] at hbit
  simp at hbit

theorem archive_step {h s w front e back} (inv : Invariant installed h s w)
    (split : h = front ++ e :: back) :
    ∃ v, Invariant installed (front ++ [e]) e.after v := by
  obtain ⟨_, path⟩ := last_segment (e := e) (split ▸ inv.reached)
  cases back with
  | nil =>
    cases path
    exact ⟨w, by simpa [split] using inv⟩
  | cons nxt rest =>
    have eqAfter : e.after = nxt.before := by cases path; rfl
    have hsplit : h = (front ++ [e]) ++ nxt :: rest := by simp [split]
    obtain ⟨v, arch⟩ := inv.prefix (front ++ [e]).length nxt (by simp [hsplit])
    have takeEq : h.take (front ++ [e]).length = front ++ [e] := by
      rw [hsplit, List.take_left]
    rw [eqAfter]
    exact ⟨v, takeEq ▸ arch⟩

theorem inv_step_source {h s w front e back} (inv : Invariant installed h s w)
    (split : h = front ++ e :: back) :
    ∃ c, Invariant installed front e.before c := by
  obtain ⟨c, arch⟩ := inv.prefix front.length e (by simp [split])
  exact ⟨c, by simpa [split] using arch⟩

private theorem dispatcherPath_append {s m t xs ys}
    (p1 : DispatcherPath s xs m) (p2 : DispatcherPath m ys t) :
    DispatcherPath s (xs ++ ys) t := by
  induction p1 with
  | nil => exact p2
  | cons step allow _ ih => exact .cons step allow (ih p2)

private theorem reqEnd_dispatcher_path_split {s t xs ys} (p : DispatcherPath s (xs ++ ys) t) :
    ∃ m, DispatcherPath s xs m ∧ DispatcherPath m ys t := by
  induction xs generalizing s with
  | nil => exact ⟨s, .nil, p⟩
  | cons e rest ih =>
    cases p with
    | cons st al pRest =>
      obtain ⟨m, p1, p2⟩ := ih pRest
      exact ⟨m, .cons st al p1, p2⟩

private theorem reqEnd_dispatcher_path_head {s t e xs} (p : DispatcherPath s (e :: xs) t) :
    e.before = s := by
  cases p; rfl

/-! ### `0x40003b` (`rep stosq` in `record_phase`) -/

private theorem record_stosq_code :
    ∀ x ∈ codeRange 0x40003b [0xf3, 0x48, 0xab], x ∈ Img.code := by
  apply Lift.codeRange_sub_section (sections := Img.sections) (s := Img.textSection)
    (by simp [Img.sections]) 0x3b 3 <;> decide +kernel

private theorem record_stosq_loc :
    Control.locate 0x40003b = some
      ⟨⟨Img.Fn.f_400014.fn, Img.place_f_400014⟩, 2, 10, Img.Fn.f_400014.b2 Img.place_f_400014⟩ := by
  kernel_rfl

theorem record_stosq_step {h s i u es} (m : Control.MachineControl h s)
    (active : Control.selected s) (atPC : s.RIP = 0x40003b)
    (actual : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ (u.RIP = 0x40003b ∨ u.RIP = 0x40003e) := by
  obtain ⟨ref, live, _⟩ := m.user active
  have gate := m.gateAt active (by rw [atPC]; decide) (by rw [atPC]; decide)
  have pre : ForAllInputs (RepStosStepPre 0x40003b 8) (attemptState s i.bits) := by
    have g := gate.pre (atPC.symm ▸ record_stosq_loc) i
    rw [atPC] at g
    exact (g.2.2.1 rfl).1
  have fetch : CodeIn (codeRange 0x40003b [0xf3, 0x48, 0xab]) s := m.fetch active record_stosq_code
  have eff := StepEffectRepAt.of_stringModel (pre := RepStosStepPre 0x40003b 8)
    (fun stride => StepEffectRep.repStosStep (rep_stosq_zero_effect_step_data 0x40003b 0x48 (by decide))
      (rep_stosq_iter_effect_step_data stride 0x40003b 0x48 (by decide)) fun _ h => h.rcx)
    i.tsc i.pageFaultPresent
  have exactStep := StepExactRepAt.of_stringModel (pre := RepStosStepPre 0x40003b 8)
    (fun stride => StepExactRep.repStosStep (rep_stosq_zero_effect_exact_data 0x40003b 0x48 (by decide))
      (rep_stosq_iter_effect_exact_data stride 0x40003b 0x48 (by decide)) fun _ h => h.rcx)
    i.tsc i.pageFaultPresent
  obtain ⟨code, low⟩ := codeAt_of_codeIn (atPC ▸ fetch) (by decide) (by decide)
  have free := refusal_of_codeAt s [0xf3, 0x48, 0xab] (by decide) code low
  obtain ⟨v, ran, _, _, holds, ext⟩ := engineStep_of_stepEffectRep s pid1 ref i live (gate.mid i)
    eff exactStep (atPC ▸ fetch) (atPC ▸ pre) free
  obtain ⟨rfl, rfl⟩ := Step.Result.next.inj (ran.symm.trans actual)
  have tables : KernelTables s v := by
    unfold KernelTables
    rw [ext, applyWrites_byteStores]
  refine ⟨selected_of_tables active tables, ?_⟩
  have rip := holds.rip
  change v.RIP = (repStosStepEffect 64 0x40003b 3 (attemptState s i.bits)).rip at rip
  unfold repStosStepEffect at rip
  split at rip
  · right; exact rip
  · change v.RIP = (if rcx.read s - 1 = 0 then (0x40003b : BitVec 64) + 3 else 0x40003b) at rip
    split at rip
    · right; exact rip
    · left; exact rip

/-! ### All 19 generic JMP/Jcc instructions in REQ/END -/

def reqEndJumps : List (BitVec 64 × JumpForm) := [
  (0x40000f, .jmp32 0x0000006f),
  (0x400ea5, .jcc32 8 0x0000015a),
  (0x400eaf, .jcc32 4 0xfffffaf1),
  (0x40100a, .jcc8 4 0x50),
  (0x40101a, .jcc8 4 0x0b),
  (0x401025, .jcc8 5 0xf5),
  (0x40102b, .jcc8 2 0x2f),
  (0x40105a, .jcc8 5 0xd8),
  (0x4011ed, .jcc32 5 0x000045ea),
  (0x401219, .jcc32 3 0x000044f4),
  (0x401223, .jcc32 2 0x000045b4),
  (0x40125d, .jcc32 4 0x00001e7d),
  (0x40126a, .jcc8 4 0x0f),
  (0x401279, .jcc8 5 0xf5),
  (0x4012a6, .jcc8 5 0xd8),
  (0x4012a8, .jmp32 0x00004530),
  (0x4030e6, .jcc32 5 0x000026f8),
  (0x403106, .jcc32 5 0x000026d1),
  (0x40310c, .jmp32 0x000026d3)
]

set_option maxRecDepth 16384 in
private theorem reqEndJumps_valid :
    reqEndJumps.all (fun p =>
      decide (0x400000 ≤ p.1.toNat) && decide (p.1.toNat < 0x407000) && p.2.check p.1) = true := by
  decide +kernel

theorem reqEnd_jump_step {pc : BitVec 64} {f : JumpForm}
    (mem : (pc, f) ∈ reqEndJumps)
    {h s i u es} (m : Control.MachineControl h s) (active : Control.selected s)
    (atPC : s.RIP = pc) (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.GPR = s.GPR ∧ u.external = s.external ∧
      (u.RIP = f.target pc ∨ (f.conditional = true ∧ u.RIP = BitVec.add pc (BitVec.ofNat 64 f.length))) := by
  have ok := List.all_eq_true.mp reqEndJumps_valid (pc, f) mem
  simp only [Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨lo, hi⟩, checked⟩ := ok
  obtain ⟨ext, regs, dest⟩ := f.step m active (atPC ▸ lo) (atPC ▸ hi) (atPC ▸ checked) step
  refine ⟨by simpa only [Control.selected, ext] using active, regs, ext, ?_⟩
  simpa only [atPC] using dest

/-! ### Direct CALL execution with `Ordinary` and `callStack_push` -/

theorem direct_call_exec {h s i u es} {dest : BitVec 64}
    (m : Control.MachineControl h s) (active : Control.selected s)
    (direct : gateCallLength s.RIP.toNat = some 5)
    (target : relativeBranchAt s.RIP.toNat = some dest)
    (step : Engine.step P s (.run i) = .next u es) :
    Ordinary pid1 s i u ∧ es = [] ∧ Control.selected u ∧ u.RIP = dest ∧
      KernelTables s u ∧
      (∀ r : BitVec 5, r ≠ 4 → u.GPR[gprIndex r] = s.GPR[gprIndex r]) ∧
      callStack (h ++ [⟨s, .run i, u, es⟩]) = ⟨⟨s, .run i, u, []⟩, 5⟩ :: callStack h := by
  obtain ⟨row, _, ip, len⟩ := gateCallSite_of_length direct
  obtain ⟨_, _, _, tables, _⟩ := row.enter m active ip step
  have selU : Control.selected u := selected_of_tables active tables
  have destEq : u.RIP = dest := by
    have decoded := (direct_call_target m active direct step
      ⟨_, Control.activeContext selU.1 selU.2, rfl⟩).2.2
    exact Option.some.inj (decoded.symm.trans target)
  have ord : Ordinary pid1 s i u := by
    obtain ⟨task, live, _⟩ := m.user active
    have range := row.control
    rw [← ip] at range
    have gate := m.gateAt active range.1 range.2.1
    have fetch := m.fetch active row.encoded
    cases hf : row.form with
    | relative d =>
      have short : (CallForm.relative d).encoding.length < 2^32 := by
        simp [CallForm.encoding, encodeCallRel32, immBytes]
      have acc : refusalFree (CallForm.relative d).encoding = true := hf ▸ row.accepted
      have val : (CallForm.relative d).directTargetValid row.pc := hf ▸ row.valid
      obtain ⟨encoded, low⟩ := codeAt_of_codeIn (show CodeIn (codeRange s.RIP (CallForm.relative d).encoding) s
        from ip ▸ hf ▸ fetch) (refusalFree_ne_nil acc) short
      have model := StepEffectAt.of_models
        (fun eq => call_rel32_effect_step_data row.pc d (eq ▸ val)) i.tsc i.pageFaultPresent
      have fetch' : CodeIn (codeRange row.pc (encodeCallRel32 d)) s := by
        simpa only [hf, CallForm.encoding] using fetch
      have pre' : ForAllInputs (DataPushPre row.pc) (attemptState s i.bits) := by
        simpa only [hf, CallForm.guard] using row.pre gate ip i
      exact ordinary_of_accepted_effect task live (gate.ready range.2.2 i) model
        fetch' pre' (refusal_of_codeAt s _ acc encoded low) step
    | throughRip _ => simp [hf, CallForm.length] at len
    | throughR12 => simp [hf, CallForm.length] at len
  have empty : es = [] := (Step.Result.next.inj (step.symm.trans ord.step)).2
  subst empty
  exact ⟨ord, rfl, selU, destEq, tables,
    fun r hr => row.register m active ip step r hr,
    callStack_push active ord direct⟩

/-! ### Zero-cost register-preservation helpers (no `decide` over `KernelState`) -/

private theorem reg_not_in_cmpR32Imm8 {pc len r imm} {t : KernelState} {k : BitVec 5} :
    Component.reg k ∉ (cmpR32Imm8Effect pc len r imm t).components := by
  simp [cmpR32Imm8Effect, Effect.components]

private theorem reg_not_in_jcc {pc len cc disp} {t : KernelState} {k : BitVec 5} :
    Component.reg k ∉ (jccEffect pc len cc disp t).components := by
  simp [jccEffect, branchEffect, Effect.components]

private theorem reg_not_in_movR32R32 {pc len dst src} {t : KernelState} {k : BitVec 5} (hk : k ≠ dst) :
    Component.reg k ∉ (movR32R32Effect pc len dst src t).components := by
  simp only [movR32R32Effect, Effect.components, List.map, Write.component, Operand.component,
    List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
  rintro (h | h)
  · exact hk (Component.reg.inj h)
  · cases h

private theorem reg_not_in_orR32Imm8 {pc len dst imm} {t : KernelState} {k : BitVec 5} (hk : k ≠ dst) :
    Component.reg k ∉ (orR32Imm8Effect pc len dst imm t).components := by
  simp only [orR32Imm8Effect, Effect.components, List.map, Write.component, Operand.component,
    List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
  rintro ((h | h) | h)
  · exact hk (Component.reg.inj h)
  · cases h
  · cases h

theorem reg_not_in_movR64Imm32 {pc dst imm} {t : KernelState} {k : BitVec 5} (hk : k ≠ dst) :
    Component.reg k ∉ (movR64Imm32Effect pc dst imm t).components := by
  simp only [movR64Imm32Effect, Effect.components, List.map, Write.component, Operand.component,
    List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
  rintro (h | h)
  · exact hk (Component.reg.inj h)
  · cases h

theorem reg_not_in_movR64R64 {pc dst src} {t : KernelState} {k : BitVec 5} (hk : k ≠ dst) :
    Component.reg k ∉ (movR64R64Effect pc dst src t).components := by
  simp only [movR64R64Effect, Effect.components, List.map, Write.component, Operand.component,
    List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
  rintro (h | h)
  · exact hk (Component.reg.inj h)
  · cases h

theorem reg_not_in_pushR64 {pc len r} {t : KernelState} {k : BitVec 5} (hk : k ≠ 4) :
    Component.reg k ∉ (pushR64Effect pc len r t).components := by
  rw [pushR64Effect_components]
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  rintro (h | h | h)
  · exact hk (Component.reg.inj h)
  · cases h
  · cases h

theorem reg_not_in_leaR64 {pc dst addr} {t : KernelState} {k : BitVec 5} (hk : k ≠ dst) :
    Component.reg k ∉ (leaR64Effect pc dst addr t).components := by
  simp only [leaR64Effect, Effect.components, List.map, Write.component, Operand.component,
    List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
  rintro (h | h)
  · exact hk (Component.reg.inj h)
  · cases h

theorem reg_not_in_subR64Imm32 {pc dst imm} {t : KernelState} {k : BitVec 5} (hk : k ≠ dst) :
    Component.reg k ∉ (subR64Imm32Effect pc dst imm t).components := by
  simp only [subR64Imm32Effect, Effect.components, List.map, Write.component, Operand.component,
    List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
  rintro ((h | h) | h)
  · exact hk (Component.reg.inj h)
  · cases h
  · cases h

/-! ### `0x4011b7`, `0x4011ba`, and `0x4011c0` -/

theorem reqEnd_cmp_step {h s i u es} (m : Control.MachineControl h s)
    (active : Control.selected s) (atPC : s.RIP = 0x4011b7)
    (ax : s.regValue .rax = 1 ∨ s.regValue .rax = 5)
    (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x4011ba ∧
      (u.regValue .rax = 1 ∨ u.regValue .rax = 5) ∧
      condHolds 7 (StatusFlags.ofRFLAGS u.RFLAGS) = false := by
  obtain ⟨holds, _⟩ := ReqEndRows.row4011b7.step m active atPC step
  have tables := CryptoBridge.kernelTables_of_effect holds
  have axEq : u.regValue .rax = s.regValue .rax :=
    holds.agrees.agree (.reg 0) reg_not_in_cmpR32Imm8 rfl
  have cf : (StatusFlags.ofRFLAGS u.RFLAGS).CF = (cmpSpec ((s.regValue .rax).setWidth 32) 5).CF :=
    holds.flags.1
  have zf : (StatusFlags.ofRFLAGS u.RFLAGS).ZF = (cmpSpec ((s.regValue .rax).setWidth 32) 5).ZF :=
    holds.flags.2.2.2.1
  refine ⟨selected_of_tables active tables, holds.rip, axEq ▸ ax, ?_⟩
  rw [condHolds_7, cf, zf]
  rcases ax with h1 | h5
  · rw [h1]; decide
  · rw [h5]; decide

theorem reqEnd_ja_step {h s i u es} (m : Control.MachineControl h s)
    (active : Control.selected s) (atPC : s.RIP = 0x4011ba)
    (notTaken : condHolds 7 (StatusFlags.ofRFLAGS s.RFLAGS) = false)
    (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x4011c0 ∧ u.regValue .rax = s.regValue .rax := by
  obtain ⟨task, live, _⟩ := m.user active
  have gate := m.gateAt active (by rw [atPC]; decide) (by rw [atPC]; decide)
  have ready := gate.ready (by rw [atPC]; decide +kernel) i
  have text : ∀ x ∈ codeRange 0x4011ba [0x0f, 0x87, 0xed, 0, 0, 0], x ∈ Img.code := by
    apply Lift.codeRange_sub_section (sections := Img.sections) (s := Img.textSection)
      (by simp [Img.sections]) 0x11ba 6 <;> decide +kernel
  have fetch := m.fetch active text
  obtain ⟨encoded, low⟩ := codeAt_of_codeIn (atPC ▸ fetch) (by decide) (by decide)
  letI := Platform.Profile.bindings i.tsc
  letI : X86.Helpers.Translate_Linear_To_Physical.Semantics KernelData :=
    ⟨LinuxUser.Machine.Platform.translate (pageFaultPresent := i.pageFaultPresent)⟩
  letI : X86.Helpers.Handle_Vectored_Event.Semantics KernelData := ⟨LinuxUser.Machine.Platform.deliver⟩
  letI := memoryModel i.tsc i.pageFaultPresent
  letI := dataModel i.tsc i.pageFaultPresent
  obtain ⟨v, ran, _, holds, ext⟩ := engineStep_of_stepExact s pid1 task i live ready
    (jcc_rel32_effect_step (σ := KernelData) 0x4011ba 7 0xed)
    (jcc_rel32_effect_exact (σ := KernelData) 0x4011ba 7 0xed) fetch
    ⟨atPC, fun _ => by change _ < 2^47; decide⟩
    (refusal_of_codeAt s [0x0f, 0x87, 0xed, 0, 0, 0] (by decide) encoded low)
  obtain ⟨rfl, rfl⟩ := Step.Result.next.inj (ran.symm.trans step)
  have extSame : v.external = s.external := by
    simpa only [jccEffect, branchEffect, applyWrites, List.foldl_nil] using ext
  have rip := holds.rip
  change v.RIP = (if condHolds 7 (StatusFlags.ofRFLAGS s.RFLAGS) then 0x4012ad else 0x4011c0) at rip
  rw [notTaken] at rip
  have ax : v.regValue .rax = s.regValue .rax :=
    holds.agrees.agree (.reg 0) reg_not_in_jcc rfl
  exact ⟨by simpa only [Control.selected, extSame] using active, rip, ax⟩

private noncomputable def phaseJumpRow : GateEffectSite :=
  GateEffectSite.ofModels 0x4011c0 [0xff, 0x24, 0xc5, 0x78, 0x70, 0x40, 0x00]
    ⟨⟨Img.Fn.f_4011a0.fn, Img.place_f_4011a0⟩, 1, 11, Img.Fn.f_4011a0.b1 Img.place_f_4011a0⟩
    (fun t p => StepEffectAt.of_models (fun _ =>
      jmp_m64_effect_step_data 0x4011c0 (.abs (some 0) 3 0x407078)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)) t p)
    (fun t p => StepExactAt.of_models (fun _ =>
      jmp_m64_effect_exact_data 0x4011c0 (.abs (some 0) 3 0x407078)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)) t p)
    (by kernel_rfl)
    (by apply Lift.codeRange_sub_section (sections := Img.sections) (s := Img.textSection)
          (by simp [Img.sections]) 0x11c0 7 <;> decide +kernel)
    (by decide) (by decide +kernel) (by decide +kernel) (by intro s g; exact lifted_pre g, 1)
    (by intro s; rfl)

theorem reqEnd_indirect_step {h s w i u es} (inv : Invariant installed h s w)
    (active : Control.selected s) (atPC : s.RIP = 0x4011c0)
    (ax : s.regValue .rax = 1 ∨ s.regValue .rax = 5)
    (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ u.RIP = 0x4011c7 := by
  have tables := CryptoBridge.kernelTables_of_effect
    (phaseJumpRow.step inv.endpoint.refined.machine active atPC step).1
  have selU := selected_of_tables active tables
  rcases ax with h1 | h5
  · have dest := (dispatcher_jump_row inv active atPC ⟨1, by decide⟩ h1 step).1
    exact ⟨selU, BitVec.toNat_inj.mp (dest.trans (by decide +kernel))⟩
  · have dest := (dispatcher_jump_row inv active atPC ⟨5, by decide⟩ h5 step).1
    exact ⟨selU, BitVec.toNat_inj.mp (dest.trans (by decide +kernel))⟩

/-! ### Tag check prelude (`0x400e7a..0x400e83`) for `finish = false` -/

private def reqCheckPath : InstructionPath :=
  ⟨fun i => (#[0x400e7a, 0x400e7d, 0x400e80, 0x400e83, 0x400e89] : Array (BitVec 64))[i]?.getD 0, 4⟩

private theorem step_400e83_fallthrough {h s i u es} (m : Control.MachineControl h s)
    (active : Control.selected s) (atPC : s.RIP = 0x400e83)
    (step : Engine.step P s (.run i) = .next u es) (fall : u.RIP = 0x400e89) :
    (StatusFlags.ofRFLAGS s.RFLAGS).ZF = true ∧ u.regValue .r12 = s.regValue .r12 := by
  obtain ⟨task, live, _⟩ := m.user active
  have gate := m.gateAt active (by rw [atPC]; decide) (by rw [atPC]; decide)
  have ready := gate.ready (by rw [atPC]; decide +kernel) i
  have text : ∀ x ∈ codeRange 0x400e83 [0x0f, 0x85, 0xd3, 0x01, 0x00, 0x00], x ∈ Img.code := by
    apply Lift.codeRange_sub_section (sections := Img.sections) (s := Img.textSection)
      (by simp [Img.sections]) 0xe83 6 <;> decide +kernel
  have fetch := m.fetch active text
  obtain ⟨encoded, low⟩ := codeAt_of_codeIn (atPC ▸ fetch) (by decide) (by decide)
  letI := Platform.Profile.bindings i.tsc
  letI : X86.Helpers.Translate_Linear_To_Physical.Semantics KernelData :=
    ⟨LinuxUser.Machine.Platform.translate (pageFaultPresent := i.pageFaultPresent)⟩
  letI : X86.Helpers.Handle_Vectored_Event.Semantics KernelData := ⟨LinuxUser.Machine.Platform.deliver⟩
  letI := memoryModel i.tsc i.pageFaultPresent
  letI := dataModel i.tsc i.pageFaultPresent
  obtain ⟨v, ran, _, holds, _⟩ := engineStep_of_stepExact s pid1 task i live ready
    (jcc_rel32_effect_step (σ := KernelData) 0x400e83 5 0x1d3)
    (jcc_rel32_effect_exact (σ := KernelData) 0x400e83 5 0x1d3) fetch
    ⟨atPC, fun _ => by change _ < 2^47; decide⟩
    (refusal_of_codeAt s [0x0f, 0x85, 0xd3, 0x01, 0x00, 0x00] (by decide) encoded low)
  obtain ⟨rfl, rfl⟩ := Step.Result.next.inj (ran.symm.trans step)
  have rip := holds.rip
  change v.RIP = (if condHolds 5 (StatusFlags.ofRFLAGS s.RFLAGS) then 0x40105c else 0x400e89) at rip
  have r12 : v.regValue .r12 = s.regValue .r12 :=
    holds.agrees.agree (.reg 12) reg_not_in_jcc rfl
  refine ⟨?_, r12⟩
  cases hzf : (StatusFlags.ofRFLAGS s.RFLAGS).ZF
  · have taken : condHolds 5 (StatusFlags.ofRFLAGS s.RFLAGS) = true := by
      simp [condHolds, hzf]
    rw [taken] at rip
    exact ((by decide : (0x40105c : BitVec 64) ≠ 0x400e89) (rip.symm.trans fall)).elim
  · rfl

private theorem solo_idle_keeps {s t steps} (path : DispatcherPath s steps t) (solo : Solo pid1 s)
    (idle : ∀ e ∈ steps, parentInstruction e = none) :
    Machine.ThreadContext.capture t = Machine.ThreadContext.capture s ∧ Solo pid1 t := by
  induction path with
  | nil => exact ⟨rfl, solo⟩
  | @cons a d b es tail t step _ _ ih =>
    let e : Edge := ⟨a, d, b, es⟩
    have notRun : ∀ i, d = .run i → a.external.current ≠ some pid1 := by
      intro i eq cur
      have sel := selected_of_solo solo
      have hrec : parentInstruction e = some a.RIP := by simp [e, parentInstruction, eq, sel.1, sel.2]
      rw [idle e List.mem_cons_self] at hrec
      cases hrec
    obtain view | dead := solo.interleaving (fun _ _ => False) notRun step
    · have cap : Machine.ThreadContext.capture b = Machine.ThreadContext.capture a :=
        (congrArg Machine.ThreadContext.capture view.cpu).trans rfl
      obtain ⟨restCap, restSolo⟩ := ih (view.solo solo) (fun x mem => idle x (List.mem_cons_of_mem _ mem))
      exact ⟨restCap.trans cap, restSolo⟩
    · exact dead.elim

/-- `r12_at_request_solo` on this history's classified edges. -/
theorem r12_at_request_solo_on {h s w} (transfers : PriorTransfers h)
    (inv : Invariant installed h s w) (active : Control.selected s) (atPC : s.RIP = 0x400e89)
    (noChild : outstandingChild h = none) :
    (s.regValue .r12).setWidth 32 = 2 ∨ (s.regValue .r12).setWidth 32 = 6 := by
  have away : ∀ j < reqCheckPath.steps, reqCheckPath.pc (j + 1) ≠ 0x400000 :=
    fun j hj => (by decide +kernel : ∀ k : Fin reqCheckPath.steps, reqCheckPath.pc (k.val + 1) ≠ 0x400000) ⟨j, hj⟩
  have pos : parentAt s (reqCheckPath.pc 4) :=
    ⟨_, Control.activeContext active.1 active.2, atPC⟩
  obtain ⟨pre, suffix, hEq, seq, vis⟩ :=
    noExceptional_visible_history (transfers.noExceptional inv (p := reqCheckPath)
      (by unfold ProtectedInterior; decide +kernel) (by decide +kernel)) inv away (Nat.le_refl 4) pos
  have noChildPre : outstandingChild pre = none := by
    have eq := outstanding_visible_suffix (pre := pre) vis
    rw [← hEq] at eq
    exact eq.symm.trans noChild
  change suffix.filterMap parentInstruction = [0x400e7a, 0x400e7d, 0x400e80, 0x400e83] at seq
  obtain ⟨i0, e0, r0, rfl, q0, run0, seq0⟩ := List.filterMap_eq_cons_iff.mp seq
  obtain ⟨i1, e1, r1, rfl, q1, run1, seq1⟩ := List.filterMap_eq_cons_iff.mp seq0
  obtain ⟨i2, e2, r2, rfl, q2, run2, seq2⟩ := List.filterMap_eq_cons_iff.mp seq1
  obtain ⟨i3, e3, i4, rfl, q3, run3, seq3⟩ := List.filterMap_eq_cons_iff.mp seq2
  have q4 : ∀ e ∈ i4, parentInstruction e = none := List.filterMap_eq_nil_iff.mp seq3
  have split0 : h = (pre ++ i0) ++ e0 :: (i1 ++ e1 :: (i2 ++ e2 :: (i3 ++ e3 :: i4))) := by
    rw [hEq]; simp
  have split1 : h = (pre ++ i0 ++ e0 :: i1) ++ e1 :: (i2 ++ e2 :: (i3 ++ e3 :: i4)) := by
    rw [hEq]; simp
  have split2 : h = (pre ++ i0 ++ e0 :: i1 ++ e1 :: i2) ++ e2 :: (i3 ++ e3 :: i4) := by
    rw [hEq]; simp
  have split3 : h = (pre ++ i0 ++ e0 :: i1 ++ e1 :: i2 ++ e2 :: i3) ++ e3 :: i4 := by
    rw [hEq]; simp
  have noC0 : outstandingChild (pre ++ i0) = none :=
    (outstanding_visible_suffix (fun e mem => vis e (by simp only [List.mem_append, List.mem_cons]; exact .inl mem))).trans noChildPre
  have noC1 : outstandingChild (pre ++ (i0 ++ e0 :: i1)) = none :=
    (outstanding_visible_suffix (fun e mem => vis e (by
      simp only [List.mem_append, List.mem_cons] at mem ⊢
      rcases mem with h | rfl | h
      · exact .inl h
      · exact .inr (.inl rfl)
      · exact .inr (.inr (.inl h))))).trans noChildPre
  have noC2 : outstandingChild (pre ++ (i0 ++ e0 :: (i1 ++ e1 :: i2))) = none :=
    (outstanding_visible_suffix (fun e mem => vis e (by
      simp only [List.mem_append, List.mem_cons] at mem ⊢
      rcases mem with h | rfl | h | rfl | h
      · exact .inl h
      · exact .inr (.inl rfl)
      · exact .inr (.inr (.inl h))
      · exact .inr (.inr (.inr (.inl rfl)))
      · exact .inr (.inr (.inr (.inr (.inl h))))))).trans noChildPre
  have noC3 : outstandingChild (pre ++ (i0 ++ e0 :: (i1 ++ e1 :: (i2 ++ e2 :: i3)))) = none :=
    (outstanding_visible_suffix (fun e mem => vis e (by
      simp only [List.mem_append, List.mem_cons] at mem ⊢
      rcases mem with h | rfl | h | rfl | h | rfl | h
      · exact .inl h
      · exact .inr (.inl rfl)
      · exact .inr (.inr (.inl h))
      · exact .inr (.inr (.inr (.inl rfl)))
      · exact .inr (.inr (.inr (.inr (.inl h))))
      · exact .inr (.inr (.inr (.inr (.inr (.inl rfl)))))
      · exact .inr (.inr (.inr (.inr (.inr (.inr (.inl h))))))))).trans noChildPre
  obtain ⟨j0, dec0, sel0, ip0⟩ := parentInstruction_source run0
  obtain ⟨_, inv0⟩ := inv_step_source inv split0
  obtain ⟨st0, path0⟩ := last_segment (e := e0) (split0 ▸ inv.reached)
  obtain ⟨holds0, _⟩ := ReqEndRows.row400e7a.step inv0.endpoint.refined.machine sel0 ip0 (dec0 ▸ st0)
  have solo0' := (solo_of_selected inv0 sel0 noC0).of_tables (CryptoBridge.kernelTables_of_effect holds0)
  have r12_0 : e0.after.regValue .r12 = e0.before.regValue .r12 :=
    holds0.agrees.agree (.reg 12) (reg_not_in_movR32R32 (by decide)) rfl
  have ax_0 : (e0.after.regValue .rax).setWidth 32 = (e0.before.regValue .r12).setWidth 32 := by
    have w := holds0.writes
    change e0.after.regValue .rax = ((e0.before.regValue .r12).setWidth 32).setWidth 64 at w
    rw [w]; exact (BitVec.setWidth_setWidth_of_le _ (by decide)).trans (BitVec.setWidth_eq _)
  obtain ⟨mid1, seg1, rest1⟩ := reqEnd_dispatcher_path_split (xs := i1) path0
  have eqMid1 : e1.before = mid1 := reqEnd_dispatcher_path_head rest1
  have cap1 := (solo_idle_keeps seg1 solo0' q1).1
  rw [← eqMid1] at cap1
  obtain ⟨j1, dec1, sel1, ip1⟩ := parentInstruction_source run1
  obtain ⟨_, inv1⟩ := inv_step_source inv split1
  obtain ⟨st1, path1⟩ := last_segment (e := e1) (split1 ▸ inv.reached)
  obtain ⟨holds1, _⟩ := ReqEndRows.row400e7d.step inv1.endpoint.refined.machine sel1 ip1 (dec1 ▸ st1)
  have solo1' := (solo_of_selected inv1 sel1 (by simpa [List.append_assoc] using noC1)).of_tables
    (CryptoBridge.kernelTables_of_effect holds1)
  have r12_1 : e1.after.regValue .r12 = e1.before.regValue .r12 :=
    holds1.agrees.agree (.reg 12) (reg_not_in_orR32Imm8 (by decide)) rfl
  have ax_1 : (e1.after.regValue .rax).setWidth 32 = ((e1.before.regValue .rax).setWidth 32) ||| 4 := by
    have w := holds1.writes
    change e1.after.regValue .rax = (((e1.before.regValue .rax).setWidth 32) ||| (4 : BitVec 32)).setWidth 64 at w
    rw [w]; exact (BitVec.setWidth_setWidth_of_le _ (by decide)).trans (BitVec.setWidth_eq _)
  obtain ⟨mid2, seg2, rest2⟩ := reqEnd_dispatcher_path_split (xs := i2) path1
  have eqMid2 : e2.before = mid2 := reqEnd_dispatcher_path_head rest2
  have cap2 := (solo_idle_keeps seg2 solo1' q2).1
  rw [← eqMid2] at cap2
  obtain ⟨j2, dec2, sel2, ip2⟩ := parentInstruction_source run2
  obtain ⟨_, inv2⟩ := inv_step_source inv split2
  obtain ⟨st2, path2⟩ := last_segment (e := e2) (split2 ▸ inv.reached)
  obtain ⟨holds2, _⟩ := ReqEndRows.row400e80.step inv2.endpoint.refined.machine sel2 ip2 (dec2 ▸ st2)
  have solo2' := (solo_of_selected inv2 sel2 (by simpa [List.append_assoc] using noC2)).of_tables
    (CryptoBridge.kernelTables_of_effect holds2)
  have r12_2 : e2.after.regValue .r12 = e2.before.regValue .r12 :=
    holds2.agrees.agree (.reg 12) reg_not_in_cmpR32Imm8 rfl
  have zf_2 : (StatusFlags.ofRFLAGS e2.after.RFLAGS).ZF =
      (cmpSpec ((e2.before.regValue .rax).setWidth 32) 6).ZF := holds2.flags.2.2.2.1
  obtain ⟨mid3, seg3, rest3⟩ := reqEnd_dispatcher_path_split (xs := i3) path2
  have eqMid3 : e3.before = mid3 := reqEnd_dispatcher_path_head rest3
  have cap3 := (solo_idle_keeps seg3 solo2' q3).1
  rw [← eqMid3] at cap3
  obtain ⟨j3, dec3, sel3, ip3⟩ := parentInstruction_source run3
  obtain ⟨_, inv3⟩ := inv_step_source inv split3
  obtain ⟨st3, path3⟩ := last_segment (e := e3) (split3 ▸ inv.reached)
  have solo3' : Solo pid1 e3.after := by
    have jStep := JumpForm.step (.jcc32 5 0x1d3) inv3.endpoint.refined.machine sel3
      (by rw [ip3]; decide) (by rw [ip3]; decide) (by rw [ip3]; decide +kernel) (dec3 ▸ st3)
    exact (solo_of_selected inv3 sel3 (by simpa [List.append_assoc] using noC3)).of_tables
      (by unfold KernelTables; rw [jStep.1])
  have cap4 := (solo_idle_keeps path3 solo3' q4).1
  have fall3 : e3.after.RIP = 0x400e89 :=
    ((congrArg Machine.ThreadContext.RIP cap4).symm).trans atPC
  obtain ⟨zf3, r12_3⟩ := step_400e83_fallthrough inv3.endpoint.refined.machine sel3 ip3 (dec3 ▸ st3) fall3
  have r12_eq : s.regValue .r12 = e0.before.regValue .r12 := by
    have h4 : s.regValue .r12 = e3.after.regValue .r12 := congrArg (fun c => c.get .r12) cap4
    have h3 : e3.before.regValue .r12 = e2.after.regValue .r12 := congrArg (fun c => c.get .r12) cap3
    have h2 : e2.before.regValue .r12 = e1.after.regValue .r12 := congrArg (fun c => c.get .r12) cap2
    have h1 : e1.before.regValue .r12 = e0.after.regValue .r12 := congrArg (fun c => c.get .r12) cap1
    rw [h4, r12_3, h3, r12_2, h2, r12_1, h1, r12_0]
  have zfEq : (StatusFlags.ofRFLAGS e3.before.RFLAGS).ZF = (StatusFlags.ofRFLAGS e2.after.RFLAGS).ZF := by
    have hf : e3.before.RFLAGS = e2.after.RFLAGS := congrArg Machine.ThreadContext.RFLAGS cap3
    rw [hf]
  have ax2_eq : e2.before.regValue .rax = e1.after.regValue .rax := congrArg (fun c => c.get .rax) cap2
  have ax1_eq : e1.before.regValue .rax = e0.after.regValue .rax := congrArg (fun c => c.get .rax) cap1
  rw [zfEq, zf_2, ax2_eq, ax_1, ax1_eq, ax_0, ← r12_eq] at zf3
  change (((s.regValue .r12).setWidth 32 ||| 4) - 6 == 0) = true at zf3
  have sub0 : ((s.regValue .r12).setWidth 32 ||| 4) - 6 = 0 := beq_iff_eq.mp zf3
  generalize (s.regValue .r12).setWidth 32 = x at sub0 ⊢
  have eq6 : x ||| 4 = 6 := by
    have h := congrArg (· + (6 : BitVec 32)) sub0
    simpa [BitVec.sub_add_cancel] using h
  have hnat : x.toNat ||| 4 = 6 := by
    have h := congrArg BitVec.toNat eq6
    simpa [BitVec.toNat_or] using h
  have htb : ∀ i, (Nat.testBit x.toNat i || Nat.testBit 4 i) = Nat.testBit 6 i := fun i => by
    have h := congrArg (fun n => Nat.testBit n i) hnat
    rwa [Nat.testBit_or] at h
  have h0 : Nat.testBit x.toNat 0 = false := by
    have h := htb 0
    simpa [show Nat.testBit 4 0 = false by decide, show Nat.testBit 6 0 = false by decide] using h
  have h1 : Nat.testBit x.toNat 1 = true := by
    have h := htb 1
    simpa [show Nat.testBit 4 1 = false by decide, show Nat.testBit 6 1 = true by decide] using h
  have hge : ∀ i ≥ 3, Nat.testBit x.toNat i = false := fun i hi => by
    have hpow : 8 ≤ 2 ^ i := Nat.le_trans (by decide : 8 ≤ 2 ^ 3) (Nat.pow_le_pow_right (by decide) hi)
    have hb4 : Nat.testBit 4 i = false := Nat.testBit_lt_two_pow (by omega)
    have hb6 : Nat.testBit 6 i = false := Nat.testBit_lt_two_pow (by omega)
    have h := htb i
    rw [hb4, hb6, Bool.or_false] at h
    exact h
  cases h2 : Nat.testBit x.toNat 2 with
  | false =>
    left
    apply BitVec.toNat_inj.mp
    apply Nat.eq_of_testBit_eq
    intro i
    change Nat.testBit x.toNat i = Nat.testBit 2 i
    match i with
    | 0 => exact h0
    | 1 => exact h1
    | 2 => exact h2
    | k + 3 =>
      have hpow : 8 ≤ 2 ^ (k + 3) := Nat.le_trans (by decide : 8 ≤ 2 ^ 3) (Nat.pow_le_pow_right (by decide) (by omega))
      exact (hge (k + 3) (by omega)).trans (Nat.testBit_lt_two_pow (by omega)).symm
  | true =>
    right
    apply BitVec.toNat_inj.mp
    apply Nat.eq_of_testBit_eq
    intro i
    change Nat.testBit x.toNat i = Nat.testBit 6 i
    match i with
    | 0 => exact h0
    | 1 => exact h1
    | 2 => exact h2
    | k + 3 =>
      have hpow : 8 ≤ 2 ^ (k + 3) := Nat.le_trans (by decide : 8 ≤ 2 ^ 3) (Nat.pow_le_pow_right (by decide) (by omega))
      exact (hge (k + 3) (by omega)).trans (Nat.testBit_lt_two_pow (by omega)).symm

theorem r12_at_request_solo (coverage : GateTransferCoverage) {h s w}
    (inv : Invariant installed h s w) (active : Control.selected s) (atPC : s.RIP = 0x400e89)
    (noChild : outstandingChild h = none) :
    (s.regValue .r12).setWidth 32 = 2 ∨ (s.regValue .r12).setWidth 32 = 6 :=
  r12_at_request_solo_on (coverage.prior inv) inv active atPC noChild

/-! ### `0x4009b4` (`ret` of `gate_main`) always returns to `0x40000f` -/

private def NotInMainAtBase (above : List CallFrame) (s : KernelState) : Prop :=
  match above.getLast? with
  | none => ¬ InMain s
  | some bottom => bottom.continuation.toNat < 0x400980 ∨ 0x4011a0 ≤ bottom.continuation.toNat

private def inMainNat (n : Nat) : Bool := decide (0x400980 ≤ n) && decide (n < 0x4011a0)

set_option maxRecDepth 16384 in
private theorem call_outside_main_cont :
    gateCallSites.all (fun r =>
      if inMainNat r.pc.toNat then true
      else !inMainNat (BitVec.add r.pc (BitVec.ofNat 64 r.form.length)).toNat) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
private theorem call_in_main_relative_outside :
    gateCallSites.all (fun r =>
      if !inMainNat r.pc.toNat then true
      else match r.form with
        | .relative d => !inMainNat (branchTarget r.pc 5 (d.signExtend 64)).toNat
        | _ => false) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
private theorem no_crypto_ret_in_main :
    ReleasePC.cryptoCalls.all (fun r => !inMainNat r.2.2) = true := by decide +kernel

set_option maxRecDepth 16384 in
private theorem no_syscall_ret_in_main :
    syscallPCs.all (fun p => !inMainNat (BitVec.add p 2).toNat) = true := by decide +kernel

private theorem inMain_of_ctxFrame {s u} (old : Coverage.Pid1Ctx s) (frame : Coverage.CtxFrame s u)
    (notIn : ¬ InMain s) (entered : InMain u) : False := by
  obtain ⟨ctx, found, lo, hi⟩ := entered
  have checkSource {src : Machine.ThreadContext} (held : Coverage.Source s src) (rip : ctx.RIP = src.RIP) : False := by
    rcases held with ⟨sel, rfl⟩ | ⟨task, lookup, ph⟩ | ⟨task, entry, v, lookup, carries, rfl⟩
    · exact notIn ⟨_, Control.activeContext sel.1 sel.2, rip ▸ lo, rip ▸ hi⟩
    · exact notIn ⟨src, by simp [Control.scrubContext, lookup, ph], rip ▸ lo, rip ▸ hi⟩
    · obtain ⟨pc, ret, regs, _, _⟩ := Coverage.MeasuredEntry.of_carries (old.2 task lookup) carries
      have noSys := List.all_eq_true.mp no_syscall_ret_in_main pc regs.site
      have eqRip : ctx.RIP = BitVec.add pc 2 := rip.trans ret
      rw [← eqRip] at noSys
      simp [inMainNat, lo, hi] at noSys
  cases lookup : u.external.task? pid1 with
  | none => simp [Control.scrubContext, lookup] at found
  | some task =>
    cases ph : task.phase with
    | user =>
      by_cases cur : u.external.current = some pid1
      · have selU : Control.selected u := ⟨cur, by simp [lookup, ph, Task.Phase.isUser]⟩
        have live := Control.activeContext selU.1 selU.2
        have eqCtx : ctx = Machine.ThreadContext.capture u :=
          (Option.some.inj (live.symm.trans found)).symm
        obtain ⟨src, held, rip, _⟩ := frame.live selU
        exact checkSource held ((congrArg Machine.ThreadContext.RIP eqCtx).trans rip)
      · simp [Control.scrubContext, lookup, ph, cur, guard, bind, Option.bind] at found
    | parked saved =>
      have eqSaved : saved = ctx := by simpa [Control.scrubContext, lookup, ph] using found
      obtain ⟨prev, was, kept | ⟨sel, parked⟩⟩ := frame.task task lookup
      · rw [ph] at kept
        rcases kept with same | ⟨entry, v, carries, rfl⟩
        · exact checkSource (.inr (.inl ⟨prev, was, same⟩)) (congrArg Machine.ThreadContext.RIP eqSaved.symm)
        · exact checkSource (.inr (.inr ⟨prev, entry, v, was, carries, rfl⟩))
            (congrArg Machine.ThreadContext.RIP eqSaved.symm)
      · have eqCap : ctx = Machine.ThreadContext.capture s :=
          eqSaved.symm.trans (Task.Phase.parked.inj (ph.symm.trans parked))
        exact checkSource (.inl ⟨sel, rfl⟩) (congrArg Machine.ThreadContext.RIP eqCap)
    | syscall _ | blocked _ _ | interrupted _ _ | starting _ _ | trapped _ | exiting _ | exec =>
      simp [Control.scrubContext, lookup, ph] at found

private theorem keep_cannot_enter_main
    {h w} {e : Edge} (onlyStart : Pid1OnlyStartAt h e.before)
    (replyFrame : Pid1ReplyFrame) (resumeFrame : Pid1ResumeFrame)
    (inv : Invariant installed h e.before w) (mi : MachineInv e.before)
    (step : Engine.step P e.before e.decision = .next e.after e.events)
    (notIn : ¬ InMain e.before) (kept : stackChange e = .keep)
    (entered : InMain e.after) : False := by
  cases dec : e.decision with
  | network id a =>
    rw [dec] at step
    have sameCtx := scrubContext_network step
    obtain ⟨ctx, found, lo, hi⟩ := entered
    exact notIn ⟨ctx, sameCtx ▸ found, lo, hi⟩
  | trigger file answers =>
    exact (Pid1Phase.trigger inv mi (dec ▸ step)).elim
  | externalPipeEnd _ => external_pipe_end
  | reapExternal pid =>
    exact (Pid1Phase.reapExternal inv mi (dec ▸ step)).elim
  | schedule tid =>
    exact inMain_of_ctxFrame mi.pid1Ctx (Pid1Phase.schedule inv mi (dec ▸ step)) notIn entered
  | reply answers =>
    exact inMain_of_ctxFrame mi.pid1Ctx (replyFrame inv mi (dec ▸ step)) notIn entered
  | resume tid answers =>
    exact inMain_of_ctxFrame mi.pid1Ctx (resumeFrame inv mi (dec ▸ step)) notIn entered
  | run i =>
    by_cases sel : Control.selected e.before
    · have outside : e.before.RIP.toNat < 0x400980 ∨ 0x4011a0 ≤ e.before.RIP.toNat :=
        Classical.byContradiction fun hIn =>
          notIn ⟨_, Control.activeContext sel.1 sel.2,
            show 0x400980 ≤ e.before.RIP.toNat by omega,
            show e.before.RIP.toNat < 0x4011a0 by omega⟩
      have notPop : stackChange ⟨e.before, .run i, e.after, e.events⟩ ≠ .pop := by
        have eqK : stackChange ⟨e.before, .run i, e.after, e.events⟩ = .keep := by
          cases e; exact dec ▸ kept
        rw [eqK]; intro h; cases h
      have atStart : e.before.RIP = 0x40000a :=
        onlyStart inv mi sel (dec ▸ step) outside notPop entered
      obtain ⟨_, esEq, _, _, _, _, stkEq⟩ :=
        direct_call_exec (dest := 0x400980) inv.endpoint.refined.machine sel
          (by rw [atStart]; decide +kernel) (by rw [atStart]; decide +kernel) (dec ▸ step)
      have eqE : (⟨e.before, .run i, e.after, e.events⟩ : Edge) = e := by
        cases e; simp only at dec; subst dec; rfl
      have hLen : (callStack h).length = (callStack h).length + 1 := by
        have h1 : callStack (h ++ [e]) = callStack h := by rw [callStack_snoc, kept]; rfl
        rw [eqE] at stkEq
        have h2 := h1.symm.trans stkEq
        simpa using congrArg List.length h2
      omega
    · exact inMain_of_ctxFrame mi.pid1Ctx (Pid1Phase.run_other inv mi sel (dec ▸ step)) notIn entered

set_option maxRecDepth 16384 in
private theorem pop_lands_at_frame
    {h w g older} {e : Edge} (liveFrames : LiveFramesAt h e.before)
    (retAligned : Pid1RetAlignedAt h e.before)
    (inv : Invariant installed h e.before w)
    (step : Engine.step P e.before e.decision = .next e.after e.events)
    (head : callStack h = g :: older) (popped : stackChange e = .pop)
    (outside : g.continuation.toNat < 0x400980 ∨ 0x4011a0 ≤ g.continuation.toNat) :
    ¬ InMain e.after := by
  cases dec : e.decision with
  | network _ _ | trigger _ _ | externalPipeEnd _ | reapExternal _ | schedule _ | reply _ | resume _ _ =>
    rw [stackChange_of_nonrun (fun i h => by rw [dec] at h; cases h)] at popped
    cases popped
  | run i =>
    have selAndOrd : Control.selected e.before ∧ Ordinary pid1 e.before i e.after := by
      classical
      simp only [stackChange, dec] at popped
      split at popped
      · rename_i h
        exact h
      · cases popped
    obtain ⟨sel, ord⟩ := selAndOrd
    intro entered
    obtain ⟨ctx, found, lo, hi⟩ := entered
    by_cases live : Control.LiveCrypto h e.before
    · rcases live_gate_arrival live (dec ▸ step) ⟨ctx, found, rfl⟩ (by omega) (by omega) with
        ⟨quiet, _⟩ | ⟨_, _, _, _, _, call⟩
      · simp [parentInstruction, sel.1, sel.2] at quiet
      · have noRet := List.all_eq_true.mp no_crypto_ret_in_main _ call.call
        simp [inMainNat, lo, hi] at noRet
    · have gate : Control.GateInstruction e.before :=
        (inv.endpoint.refined.machine.control sel).resolve_right live
      obtain ⟨loc, located, _⟩ := gate.location
      have reached : ReleasePC.reached e.before.RIP.toNat = true := by
        cases ok : ReleasePC.reached e.before.RIP.toNat with
        | true => rfl
        | false => simp [Control.locate, ok, guard, bind, Option.bind, failure] at located
      have opC3 : Qemu.image.byte (0x23000 + (e.before.RIP.toNat - 0x400000)) = 0xc3 := by
        by_cases hOp : Qemu.image.byte (0x23000 + (e.before.RIP.toNat - 0x400000)) = 0xc3
        · exact hOp
        · exfalso
          have notReset : (e.before.RIP.toNat != 0x400083) = true := by
            classical
            simp only [stackChange, dec, sel, ord, and_self, ite_true] at popped
            split at popped
            · cases popped
            · rename_i hne; simpa [bne_iff_ne] using hne
          have notCall : (gateCallLength e.before.RIP.toNat).isNone = true := by
            classical
            simp only [stackChange, dec, sel, ord, and_self, ite_true] at popped
            split at popped
            · cases popped
            · split at popped
              · cases popped
              · rename_i hnone; simp [hnone]
          have keeps : gateKeepsFrames e.before.RIP.toNat = true := by
            simp only [gateKeepsFrames, Bool.and_eq_true, bne_iff_ne]
            refine ⟨⟨⟨reached, by simpa [bne_iff_ne] using notReset⟩, notCall⟩, ?_⟩
            intro eq
            exact hOp (by rw [← Nat.add_zero (0x23000 + (e.before.RIP.toNat - 0x400000))]; exact eq)
          rw [stackChange_of_keepPC keeps] at popped
          cases popped
      have bounds : 0x400000 ≤ e.before.RIP.toNat ∧ e.before.RIP.toNat < 0x407000 :=
        reached_bounds reached
      obtain ⟨f', tail', head', top'⟩ := retAligned inv sel bounds.1 bounds.2 opC3
      obtain ⟨rfl, rfl⟩ := List.cons.inj (head.symm.trans head')
      have saved : SlotSaved e.before g := liveFrames inv g (head ▸ List.mem_cons_self)
      obtain ⟨rip, _, ext⟩ := gate_ret_step inv.endpoint.refined.machine sel bounds.1 bounds.2 opC3 (dec ▸ step)
      have selAfter : Control.selected e.after := by simpa only [Control.selected, ext] using sel
      cases Option.some.inj ((Control.activeContext selAfter.1 selAfter.2).symm.trans found)
      have eqCont : e.after.RIP = g.continuation := rip.trans (saved.stackTop_eq sel top')
      change 0x400980 ≤ e.after.RIP.toNat at lo
      change e.after.RIP.toNat < 0x4011a0 at hi
      rw [eqCont] at lo hi
      omega

private theorem push_from_outside_main {e g} (notIn : ¬ InMain e.before)
    (pushed : stackChange e = .push g) :
    g.continuation.toNat < 0x400980 ∨ 0x4011a0 ≤ g.continuation.toNat := by
  have origin : g ∈ callStack [e] := by
    change g ∈ adjustStack [] (stackChange e)
    rw [pushed]; exact List.mem_cons_self
  obtain ⟨memE, i, dec, sel, ord, len⟩ := callStack_origin origin
  have eqEdge : g.edge = e := List.mem_singleton.mp memE
  rw [eqEdge] at sel len
  obtain ⟨row, listed, ip, rlen⟩ := gateCallSite_of_length len
  have checked := List.all_eq_true.mp call_outside_main_cont row listed
  have notMainPC : inMainNat row.pc.toNat = false := by
    cases hm : inMainNat row.pc.toNat
    · rfl
    · simp only [inMainNat, Bool.and_eq_true, decide_eq_true_eq] at hm
      exact (notIn ⟨_, Control.activeContext sel.1 sel.2,
        show 0x400980 ≤ e.before.RIP.toNat by rw [ip]; exact hm.1,
        show e.before.RIP.toNat < 0x4011a0 by rw [ip]; exact hm.2⟩).elim
  rw [notMainPC] at checked
  simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_eq_true', inMainNat, Bool.and_eq_false_iff,
    decide_eq_false_iff_not] at checked
  have contEq : g.continuation = BitVec.add row.pc (BitVec.ofNat 64 row.form.length) := by
    unfold CallFrame.continuation
    rw [eqEdge, ip, rlen]
  rw [contEq]
  omega

private theorem frame_call_nonstart_not_in_main
    {h w f} (onlyStart : Pid1OnlyStartAt h f.edge.before)
    (inv : Invariant installed h f.edge.before w) (mi : MachineInv f.edge.before)
    (step : Engine.step P f.edge.before f.edge.decision = .next f.edge.after f.edge.events)
    (pushed : stackChange f.edge = .push f)
    (nonStart : f.edge.before.RIP ≠ 0x40000a) : ¬ InMain f.edge.after := by
  have origin : f ∈ callStack [f.edge] := by
    change f ∈ adjustStack [] (stackChange f.edge)
    rw [pushed]; exact List.mem_cons_self
  obtain ⟨_, i, dec, sel, ord, len⟩ := callStack_origin origin
  by_cases inside : 0x400980 ≤ f.edge.before.RIP.toNat ∧ f.edge.before.RIP.toNat < 0x4011a0
  · obtain ⟨row, listed, ip, _⟩ := gateCallSite_of_length len
    have checked := List.all_eq_true.mp call_in_main_relative_outside row listed
    have inM : inMainNat row.pc.toNat = true := by
      simp [inMainNat, ip ▸ inside.1, ip ▸ inside.2]
    rw [inM] at checked
    obtain ⟨rip, _, _, tables, _⟩ := row.enter inv.endpoint.refined.machine sel ip (dec ▸ step)
    have selAfter := selected_of_tables sel tables
    intro ⟨ctx, found, lo, hi⟩
    cases Option.some.inj ((Control.activeContext selAfter.1 selAfter.2).symm.trans found)
    cases hf : row.form with
    | relative d =>
      simp only [hf, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.not_eq_true', inMainNat,
        Bool.and_eq_false_iff, decide_eq_false_iff_not] at checked
      rw [hf] at rip
      change f.edge.after.RIP = branchTarget row.pc 5 (d.signExtend 64) at rip
      change 0x400980 ≤ f.edge.after.RIP.toNat at lo
      change f.edge.after.RIP.toNat < 0x4011a0 at hi
      rw [rip] at lo hi
      omega
    | throughRip _ => simp [hf] at checked
    | throughR12 => simp [hf] at checked
  · have outside : f.edge.before.RIP.toNat < 0x400980 ∨ 0x4011a0 ≤ f.edge.before.RIP.toNat := by omega
    intro entered
    have notPop : stackChange ⟨f.edge.before, .run i, f.edge.after, f.edge.events⟩ ≠ .pop := by
      have eqP : stackChange ⟨f.edge.before, .run i, f.edge.after, f.edge.events⟩ = .push f := by
        cases hfe : f.edge; simp only [hfe] at dec pushed; subst dec; exact pushed
      rw [eqP]; intro h; cases h
    exact nonStart (onlyStart inv mi sel (dec ▸ step) outside notPop entered)

private theorem frameInterval_callStack {pre body above} (span : FrameInterval body above) :
    callStack (pre ++ body) = above ++ callStack pre := by
  induction span with
  | start => simp
  | @keep body above e _ action ih =>
    rw [← List.append_assoc, callStack_snoc, action, adjustStack, ih]
  | @push body above e g _ action ih =>
    rw [← List.append_assoc, callStack_snoc, action, adjustStack, ih]; rfl
  | @pop body above e g _ action ih =>
    rw [← List.append_assoc, callStack_snoc, action, adjustStack, ih]; rfl

private theorem frameInterval_not_in_main
    (Q : List Edge → KernelState → Prop)
    (atPrefix : ∀ {h s pre x tail}, Q h s → h = pre ++ x :: tail → Q pre x.before)
    (onlyStart : ∀ {h s}, Q h s → Pid1OnlyStartAt h s)
    (replyFrame : Pid1ReplyFrame) (resumeFrame : Pid1ResumeFrame)
    (liveFrames : ∀ {h s}, Q h s → LiveFramesAt h s)
    (retAligned : ∀ {h s}, Q h s → Pid1RetAlignedAt h s)
    (machine : ∀ {h s}, Q h s → MachineInv s)
    {pre body above s w} (span : FrameInterval body above)
    (inv : Invariant installed (pre ++ body) s w) (q : Q (pre ++ body) s)
    (init : ∀ s0, DispatcherPath s0 body s → ¬ InMain s0) :
    NotInMainAtBase above s := by
  induction span generalizing s w with
  | start => exact init s .nil
  | @keep body above e old action ih =>
    have split : pre ++ (body ++ [e]) = (pre ++ body) ++ [e] := by simp
    rw [split] at inv q
    obtain ⟨c, invBefore⟩ := inv_step_source inv (by simp : (pre ++ body) ++ [e] = (pre ++ body) ++ e :: [])
    have qBefore := atPrefix q (by simp : (pre ++ body) ++ [e] = (pre ++ body) ++ e :: [])
    obtain ⟨step, endPath⟩ := last_segment (e := e) inv.reached
    cases endPath
    have prev := ih invBefore qBefore (fun s0 p => init s0 (dispatcherPath_append p (.cons step (fun _ => trivial) .nil)))
    cases hLast : above.getLast? with
    | none =>
      simp only [NotInMainAtBase, hLast] at prev ⊢
      exact fun entered =>
        keep_cannot_enter_main (onlyStart qBefore) replyFrame resumeFrame invBefore (machine qBefore)
          step prev action entered
    | some bottom =>
      simpa only [NotInMainAtBase, hLast] using prev
  | @push body above e g old action ih =>
    have split : pre ++ (body ++ [e]) = (pre ++ body) ++ [e] := by simp
    rw [split] at inv q
    obtain ⟨c, invBefore⟩ := inv_step_source inv (by simp : (pre ++ body) ++ [e] = (pre ++ body) ++ e :: [])
    have qBefore := atPrefix q (by simp : (pre ++ body) ++ [e] = (pre ++ body) ++ e :: [])
    obtain ⟨step, endPath⟩ := last_segment (e := e) inv.reached
    cases endPath
    have prev := ih invBefore qBefore (fun s0 p => init s0 (dispatcherPath_append p (.cons step (fun _ => trivial) .nil)))
    cases above with
    | nil =>
      simp only [NotInMainAtBase, List.getLast?_nil, List.getLast?_singleton] at prev ⊢
      exact push_from_outside_main prev action
    | cons a rest =>
      cases hLast : (a :: rest).getLast? with
      | none => exact (List.cons_ne_nil a rest (List.getLast?_eq_none_iff.mp hLast)).elim
      | some bottom =>
        simp only [NotInMainAtBase, List.getLast?_cons_cons, hLast] at prev ⊢
        exact prev
  | @pop body above e g old action ih =>
    have split : pre ++ (body ++ [e]) = (pre ++ body) ++ [e] := by simp
    rw [split] at inv q
    obtain ⟨c, invBefore⟩ := inv_step_source inv (by simp : (pre ++ body) ++ [e] = (pre ++ body) ++ e :: [])
    have qBefore := atPrefix q (by simp : (pre ++ body) ++ [e] = (pre ++ body) ++ e :: [])
    obtain ⟨step, endPath⟩ := last_segment (e := e) inv.reached
    cases endPath
    have prev := ih invBefore qBefore (fun s0 p => init s0 (dispatcherPath_append p (.cons step (fun _ => trivial) .nil)))
    cases above with
    | nil =>
      simp only [NotInMainAtBase, List.getLast?_singleton, List.getLast?_nil] at prev ⊢
      have head : callStack (pre ++ body) = g :: callStack pre := by
        simpa using frameInterval_callStack (pre := pre) old
      exact pop_lands_at_frame (liveFrames qBefore) (retAligned qBefore) invBefore step head action prev
    | cons a rest =>
      cases hLast : (a :: rest).getLast? with
      | none => exact (List.cons_ne_nil a rest (List.getLast?_eq_none_iff.mp hLast)).elim
      | some bottom =>
        simp only [NotInMainAtBase, List.getLast?_cons_cons, hLast] at prev ⊢
        exact prev

/-- `gate_main_ret_frame` with its premises read only where `Q` holds: at the end of the history
and, by `atPrefix`, at the source of each of its edges. -/
theorem gate_main_ret_frame_on
    (Q : List Edge → KernelState → Prop)
    (atPrefix : ∀ {h s pre x tail}, Q h s → h = pre ++ x :: tail → Q pre x.before)
    (onlyStart : ∀ {h s}, Q h s → Pid1OnlyStartAt h s)
    (replyFrame : Pid1ReplyFrame) (resumeFrame : Pid1ResumeFrame)
    (liveFrames : ∀ {h s}, Q h s → LiveFramesAt h s)
    (retAligned : ∀ {h s}, Q h s → Pid1RetAlignedAt h s)
    (machine : ∀ {h s}, Q h s → MachineInv s)
    {h s w f older} (inv : Invariant installed h s w) (q : Q h s) (active : Control.selected s)
    (atPC : s.RIP = 0x4009b4) (head : callStack h = f :: older) :
    f.continuation = 0x40000f := by
  obtain ⟨pre, body, split, pushed, _, span⟩ := callStack_interval (above := []) head
  obtain ⟨c, invCall⟩ := inv_step_source inv split
  have qCall := atPrefix q split
  obtain ⟨stepCall, pathBody⟩ := last_segment (e := f.edge) (split ▸ inv.reached)
  have atStart : f.edge.before.RIP = 0x40000a := Classical.byContradiction fun nonStart => by
    have notInAfter := frame_call_nonstart_not_in_main (onlyStart qCall) invCall (machine qCall)
      stepCall pushed nonStart
    have hEq : h = (pre ++ [f.edge]) ++ body := by simp [split]
    have notInEnd : NotInMainAtBase [] s :=
      frameInterval_not_in_main Q atPrefix onlyStart replyFrame resumeFrame liveFrames retAligned
        machine span (hEq ▸ inv) (hEq ▸ q) (fun s0 p => by
          have eqS0 : s0 = f.edge.after := by
            cases body with
            | nil => cases p; cases pathBody; rfl
            | cons x xs => cases p; cases pathBody; rfl
          exact eqS0 ▸ notInAfter)
    exact notInEnd ⟨_, Control.activeContext active.1 active.2,
      show 0x400980 ≤ s.RIP.toNat by rw [atPC]; decide,
      show s.RIP.toNat < 0x4011a0 by rw [atPC]; decide⟩
  have origin : f ∈ callStack [f.edge] := by
    change f ∈ adjustStack [] (stackChange f.edge)
    rw [pushed]; exact List.mem_cons_self
  obtain ⟨_, _, _, _, _, len⟩ := callStack_origin origin
  rw [atStart] at len
  have len5 : f.length = 5 :=
    (Option.some.inj ((by decide +kernel : gateCallLength (0x40000a : BitVec 64).toNat = some 5).symm.trans len)).symm
  unfold CallFrame.continuation
  rw [atStart, len5]
  decide

theorem gate_main_ret_frame
    (onlyStart : Pid1OnlyStartEntersMain)
    (replyFrame : Pid1ReplyFrame) (resumeFrame : Pid1ResumeFrame)
    (liveFrames : Coverage.Pid1LiveFramesOwn) (retAligned : Pid1RetAlignedOwn)
    (machine : ReachedMachineInv)
    {h s w f older} (inv : Invariant installed h s w) (active : Control.selected s)
    (atPC : s.RIP = 0x4009b4) (head : callStack h = f :: older) :
    f.continuation = 0x40000f :=
  gate_main_ret_frame_on (fun h s => ∃ w, Invariant installed h s w)
    (fun ⟨_, inv'⟩ split => inv_step_source inv' split)
    (fun {_ _} _ {_ _ _ _} inv' => onlyStart inv') replyFrame resumeFrame
    (fun {_ _} _ {_} inv' => liveFrames inv') (fun {_ _} _ {_} inv' => retAligned inv')
    (fun ⟨_, inv'⟩ => machine inv') inv ⟨w, inv⟩ active atPC head

/-! ### Ruling out `outstandingChild pre = some tid` at `0x400e89` -/

def prologuePCs : List (BitVec 64) :=
  [0x400e89, 0x400e90, 0x400e97, 0x400e9a, 0x400e9d, 0x400014, 0x400016, 0x400019, 0x400020]

def Pid1PhaseKeptExact (k u : KernelData) : Prop :=
  (u.task? pid1).map Task.phase = (k.task? pid1).map Task.phase ∧
    (u.task? pid1).map Task.process = (k.task? pid1).map Task.process ∧
    (k.current ≠ some pid1 → u.current ≠ some pid1)

theorem phaseExact_refl (k : KernelData) : Pid1PhaseKeptExact k k := ⟨rfl, rfl, id⟩

theorem phaseExact_trans {a b c : KernelData}
    (ab : Pid1PhaseKeptExact a b) (bc : Pid1PhaseKeptExact b c) : Pid1PhaseKeptExact a c :=
  ⟨bc.1.trans ab.1, bc.2.1.trans ab.2.1, fun h => bc.2.2 (ab.2.2 h)⟩

theorem phaseExact_modifyTask_samePhase (k : KernelData) (tid : Tid) (f : Task → Task)
    (hph : ∀ t, (f t).phase = t.phase) (hpr : ∀ t, (f t).process = t.process) :
    Pid1PhaseKeptExact k (k.modifyTask tid f) := by
  refine ⟨?_, ?_, id⟩
  · rw [task?_modifyTask]; split
    · subst tid; cases k.task? pid1 <;> simp [hph]
    · rfl
  · rw [task?_modifyTask]; split
    · subst tid; cases k.task? pid1 <;> simp [hpr]
    · rfl

theorem phaseExact_setTask_other (k : KernelData) (tid : Tid) (t : Task) (ne : tid ≠ pid1) :
    Pid1PhaseKeptExact k (k.setTask tid t) :=
  ⟨by rw [task?_setTask]; simp [ne], by rw [task?_setTask]; simp [ne], id⟩

theorem phaseExact_modifyTask_other (k : KernelData) (tid : Tid) (f : Task → Task) (ne : tid ≠ pid1) :
    Pid1PhaseKeptExact k (k.modifyTask tid f) :=
  ⟨by rw [task?_modifyTask]; simp [ne], by rw [task?_modifyTask]; simp [ne], id⟩

theorem phaseExact_modifyProcess (k : KernelData) (pid : ProcessId) (f : Process → Process) :
    Pid1PhaseKeptExact k (k.modifyProcess pid f) := by
  unfold KernelData.modifyProcess; exact phaseExact_refl _

theorem phaseExact_retarget (k : KernelData) (tid t mask) :
    Pid1PhaseKeptExact k (k.retargetSignals tid t mask) := by
  have loop {α : Type} (xs : List α) (start : BitVec 64 × KernelData)
      (body : α → BitVec 64 × KernelData → Id (ForInStep (BitVec 64 × KernelData)))
      (init : Pid1PhaseKeptExact k start.2)
      (each : ∀ x p, Pid1PhaseKeptExact k p.2 →
        match body x p with | .done r | .yield r => Pid1PhaseKeptExact k r.2) :
      Pid1PhaseKeptExact k (forIn xs start body).2 := by
    induction xs generalizing start with
    | nil => exact init
    | cons x xs ih =>
      rw [List.forIn_cons]
      have next := each x start init
      cases tag : body x start with
      | done v => rw [tag] at next; exact next
      | yield v => rw [tag] at next; exact ih _ next
  unfold KernelData.retargetSignals
  dsimp only [Id.run, bind, pure]
  split
  · exact phaseExact_refl _
  · apply loop _ _ _ (phaseExact_refl _)
    rintro ⟨id, other⟩ ⟨bits, kernel⟩ kept
    dsimp only
    by_cases noBits : (bits == 0) = true <;>
      simp only [noBits, ite_true, ite_false, Bool.false_eq_true] <;>
      first | exact kept |
      (by_cases wakes : (other.exitWork.isNone && bits &&& ~~~other.blockedSignals != 0) = true <;>
        simp only [wakes, ite_true, ite_false, Bool.false_eq_true] <;>
        first | exact kept |
        exact phaseExact_trans kept (phaseExact_modifyTask_samePhase _ _ _ (fun _ => rfl) (fun _ => rfl)))

theorem phaseExact_beginThread (k : KernelData) (tid t status pf) (ne : tid ≠ pid1) :
    Pid1PhaseKeptExact k (Syscalls.Exit.beginThread k tid t status pf) := by
  unfold Syscalls.Exit.beginThread
  dsimp only [Id.run, bind, pure]
  split
  · exact phaseExact_refl _
  · have first := phaseExact_retarget k tid t (~~~t.blockedSignals)
    split <;> split
    · exact phaseExact_trans first (phaseExact_modifyTask_other _ _ _ ne)
    · exact phaseExact_trans (phaseExact_trans first (phaseExact_modifyTask_other _ _ _ ne))
        (phaseExact_modifyProcess _ _ _)
    · exact phaseExact_trans first (phaseExact_modifyTask_other _ _ _ ne)
    · exact phaseExact_trans (phaseExact_trans first (phaseExact_modifyTask_other _ _ _ ne))
        (phaseExact_modifyProcess _ _ _)

theorem phaseExact_fatal_with_peer {ctx last : Syscalls.Context} {pid status value}
    (init : ∃ t, ctx.kernel.task? pid1 = some t ∧ t.process = .namespaceInit)
    (otherPid : pid ≠ .namespaceInit)
    (executed : (Syscalls.Exit.fatal pid status).run ctx = .ok (value, last)) :
    Pid1PhaseKeptExact ctx.kernel last.kernel := by
  unfold Syscalls.Exit.fatal at executed
  simp only [StateT.run_bind, StateT.run_get, pure_bind] at executed
  rw [Files.check_init_exit_eq] at executed
  cases allowed : pid.requireNotGlobalInit ctx.kernel.hostFacts.nestedPidNamespace with
  | error _ => rw [allowed] at executed; contradiction
  | ok x =>
    cases x
    simp only [allowed, Syscalls.liftRequire, StateT.run_pure, pure_bind] at executed
    cases commit : ((privconst% LinuxUser.Syscalls.Exit LinuxUser.Syscalls.Exit.commitGroup) pid status).run ctx with
    | error _ => rw [commit] at executed; contradiction
    | ok cpair =>
      obtain ⟨members, mid⟩ := cpair
      have ⟨memEq, midEx⟩ : members = ctx.kernel.threadsInOrder pid ∧
          Pid1PhaseKeptExact ctx.kernel mid.kernel := by
        rw [Files.commit_group_eq] at commit
        simp only [StateT.run_bind, StateT.run_get, pure_bind] at commit
        cases hp : ctx.kernel.process? pid with
        | none => rw [hp] at commit; contradiction
        | some group =>
          rw [hp] at commit; cases commit
          refine ⟨rfl, ?_⟩
          have allOther : ∀ p ∈ ctx.kernel.threadsInOrder pid, p.1 ≠ pid1 := by
            intro p mem eq1
            unfold KernelData.threadsInOrder at mem
            rw [List.mem_mergeSort, List.mem_filter] at mem
            have lookup : ctx.kernel.task? p.1 = some p.2 := Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp mem.1
            have pr : p.2.process = pid := beq_iff_eq.mp mem.2
            obtain ⟨t0, f0, pr0⟩ := init
            rw [eq1] at lookup
            cases Option.some.inj (lookup.symm.trans f0)
            exact otherPid (pr.symm.trans pr0)
          have fold (st : ExitStatus) (xs : List (Tid × Task)) (m : KernelData) (hxs : ∀ p ∈ xs, p.1 ≠ pid1) :
              Pid1PhaseKeptExact m (xs.foldl (fun cur p => Syscalls.Exit.beginThread cur p.1 p.2 st false) m) := by
            induction xs generalizing m with
            | nil => exact phaseExact_refl _
            | cons p tail ih =>
              exact phaseExact_trans (phaseExact_beginThread m p.1 p.2 st false (hxs p List.mem_cons_self))
                (ih _ (fun q hq => hxs q (List.mem_cons_of_mem _ hq)))
          have h0 : Pid1PhaseKeptExact ctx.kernel
              {ctx.kernel with pendingExecs := ctx.kernel.pendingExecs.filter (fun id _ =>
                !(ctx.kernel.task? id).any (·.process == pid))} := ⟨rfl, rfl, id⟩
          exact phaseExact_trans (phaseExact_trans h0 (phaseExact_modifyProcess _ _ _))
            (fold (group.groupExit.getD status) _ _ allOther)
      rw [commit] at executed
      dsimp only [bind, Except.bind] at executed
      have less : (ctx.kernel.threadsInOrder pid).length < ctx.kernel.tasks.size := by
        obtain ⟨t0, f0, pr0⟩ := init
        have mem := Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr f0
        unfold KernelData.threadsInOrder
        rw [List.length_mergeSort, ← Std.TreeMap.length_toList]
        apply List.length_filter_lt_length_iff_exists.mpr
        exact ⟨(pid1, t0), mem, by simp [pr0, otherPid.symm]⟩
      have midSize : mid.kernel.tasks.size = ctx.kernel.tasks.size := by
        have begSz (m : KernelData) (id task st pf) :
            (Syscalls.Exit.beginThread m id task st pf).tasks.size = m.tasks.size := by
          have retSz (m : KernelData) (id task mask) :
              (m.retargetSignals id task mask).tasks.size = m.tasks.size := by
            have loopSz {α} (xs : List α) (p : BitVec 64 × KernelData)
                (f : α → BitVec 64 × KernelData → Id (ForInStep (BitVec 64 × KernelData)))
                (each : ∀ x v, match f x v with | .done w | .yield w => w.2.tasks.size = v.2.tasks.size) :
                (forIn xs p f).2.tasks.size = p.2.tasks.size := by
              induction xs generalizing p with
              | nil => rfl
              | cons x xs ih =>
                rw [List.forIn_cons]; have h := each x p
                cases eq : f x p with
                | done v => rw [eq] at h; exact h
                | yield v => rw [eq] at h; exact (ih v).trans h
            unfold KernelData.retargetSignals; dsimp only [Id.run, bind, pure]; split
            · rfl
            · apply loopSz; rintro ⟨_, other⟩ ⟨bits, kernel⟩; dsimp only
              by_cases hb : (bits == 0) = true <;> simp only [hb, ite_true, ite_false, Bool.false_eq_true] <;>
                first | rfl | (by_cases hw : (other.exitWork.isNone && bits &&& ~~~other.blockedSignals != 0) = true <;>
                  simp only [hw, ite_true, ite_false, Bool.false_eq_true] <;> first | rfl | exact Std.TreeMap.size_modify)
          unfold Syscalls.Exit.beginThread; dsimp only [Id.run, bind, pure]; split
          · rfl
          · have r := retSz m id task (~~~task.blockedSignals)
            split <;> split <;> exact Std.TreeMap.size_modify.trans r
        rw [Files.commit_group_eq] at commit
        simp only [StateT.run_bind, StateT.run_get, pure_bind] at commit
        cases hp : ctx.kernel.process? pid with
        | none => rw [hp] at commit; contradiction
        | some group =>
          rw [hp] at commit; cases commit
          have foldSz (st : ExitStatus) (xs : List (Tid × Task)) (m : KernelData) :
              (xs.foldl (fun cur p => Syscalls.Exit.beginThread cur p.1 p.2 st false) m).tasks.size = m.tasks.size := by
            induction xs generalizing m with
            | nil => rfl
            | cons p rest ih => exact (ih _).trans (begSz _ _ _ _ _)
          exact foldSz (group.groupExit.getD status) _ _
      have noFast : (members.length == mid.kernel.tasks.size) = false := by
        rw [memEq, midSize]; exact beq_eq_false_iff_ne.mpr (Nat.ne_of_lt less)
      simp only [noFast, Bool.false_and, Bool.false_eq_true, ite_false] at executed
      cases executed
      exact phaseExact_trans midEx ⟨rfl, rfl, fun _ h => by cases h⟩

theorem phaseExact_fatal_delivery {s u : KernelState} {pid status es emitted forced}
    (_root : s.external.hostFacts.nestedPidNamespace = .known false)
    (init : ∃ t, s.external.task? pid1 = some t ∧ t.process = .namespaceInit)
    (otherPid : pid ≠ .namespaceInit)
    (step : (privconst% LinuxUser.Engine LinuxUser.Engine.killProcessStep) s pid status es forced =
      .next u emitted) : Pid1PhaseKeptExact s.external u.external := by
  let k := if forced then s.external.clearUnkillable pid else s.external
  have facts : Pid1PhaseKeptExact s.external k ∧ k.hostFacts = s.external.hostFacts ∧
      k.tasks = s.external.tasks := by
    unfold k KernelData.clearUnkillable
    repeat' first | exact ⟨phaseExact_refl _, rfl, rfl⟩ | split
  have init' : ∃ t, k.task? pid1 = some t ∧ t.process = .namespaceInit := by
    simpa only [KernelData.task?, facts.2.2] using init
  rw [Files.fatal_delivery_eq] at step
  change (match Syscalls.runOutcome k [] (Syscalls.Exit.fatal pid status) with
    | .ok r => Step.Result.next {s with external := r.kernel} (es ++ r.events)
    | .error stop => Step.Result.ofStop .unsupportedForm stop) = .next u emitted at step
  cases result : Syscalls.runOutcome k [] (Syscalls.Exit.fatal pid status) with
  | error stop => rw [result] at step; cases stop <;> contradiction
  | ok r =>
    rw [result] at step; cases step
    unfold Syscalls.runOutcome at result
    dsimp only [bind, Except.bind] at result
    split at result <;> try contradiction
    rename_i pair executed
    obtain ⟨value, last⟩ := pair
    split at result <;> try contradiction
    cases result
    exact phaseExact_trans facts.1 (phaseExact_fatal_with_peer init' otherPid executed)

private theorem phaseExact_cow_page (k : KernelData) (sid : AddressSpaceId) (page : Nat) :
    Pid1PhaseKeptExact k ((k.copyFilePage sid page).getD k) := by
  cases h : k.copyFilePage sid page with
  | none => exact phaseExact_refl _
  | some next =>
    unfold KernelData.copyFilePage at h
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨_, _, ⟨_, _⟩, _, rfl⟩ := h
    exact phaseExact_refl _

theorem phaseExact_copyToUser {k u : KernelData} {addr bytes}
    (ok : k.copyToUser addr bytes = some u) : Pid1PhaseKeptExact k u := by
  have cow_pages (sid : AddressSpaceId) (a cnt : Nat) :
      Pid1PhaseKeptExact k (k.copyFilePages sid a cnt) := by
    have go (p n : Nat) (b : KernelData) :
        Pid1PhaseKeptExact b (KernelData.copyFilePages.go sid b p n) := by
      induction n generalizing p b with
      | zero => exact phaseExact_refl _
      | succ _ ih =>
        rw [KernelData.copyFilePages.go]
        repeat' first | exact phaseExact_refl _ | exact phaseExact_trans (phaseExact_cow_page _ _ _) (ih _ _) | split
    unfold KernelData.copyFilePages
    split <;> first | exact phaseExact_refl _ | apply go
  unfold KernelData.copyToUser at ok
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at ok
  obtain ⟨task, _, _, _, _, _, rfl⟩ := ok
  exact phaseExact_trans (cow_pages task.space addr bytes.length) (phaseExact_refl _)

theorem phaseExact_deliverSignals {s u : KernelState} {t es out intr growth}
    (ready : Files.DeliveryReady s.external) (otherTid : t ≠ pid1)
    (otherProc : ∀ task, s.external.task? t = some task → task.process ≠ .namespaceInit)
    (ran : Engine.deliverSignals P s t es intr growth = .next u out) :
    Pid1PhaseKeptExact s.external u.external := by
  have fin {a b : KernelState} {e1 e2 i1}
      (h : (privconst% LinuxUser.Engine LinuxUser.Engine.finishSignalDelivery) a e1 i1 = .next b e2) :
      Pid1PhaseKeptExact a.external b.external := by
    rw [Files.finish_signal_eq] at h
    cases i1 with
    | none => cases h; exact phaseExact_refl _
    | some p => cases p; cases h; exact phaseExact_refl _
  have finWake {a b : KernelState} {e1 e2 i1}
      (h : (privconst% LinuxUser.Engine LinuxUser.Engine.finishSignalDelivery)
        {a with external := if (a.external.task? t).any (·.sharedSignalWake) then
          a.external.modifyTask t fun task => {task with sharedSignalWake := false} else a.external}
        e1 i1 = .next b e2) : Pid1PhaseKeptExact a.external b.external := by
    have hfin := fin h
    dsimp only at hfin
    split at hfin
    · exact phaseExact_trans
        (phaseExact_modifyTask_samePhase a.external t (fun task => {task with sharedSignalWake := false})
          (fun _ => rfl) (fun _ => rfl)) hfin
    · exact hfin
  have userRet {a b : KernelState} {e1 e2}
      (h : Rseq.onUserReturn t (.next a e1) = .next b e2) : Pid1PhaseKeptExact a.external b.external := by
    simp only [Rseq.onUserReturn] at h
    cases r : Rseq.refreshIfNotified a.external t with
    | error stop => rw [r] at h; cases stop <;> contradiction
    | ok k =>
      rw [r] at h; cases h
      unfold Rseq.refreshIfNotified at r
      split at r
      · exact Files.refresh_relation Pid1PhaseKeptExact phaseExact_refl
          (fun h1 h2 => phaseExact_trans h1 h2) phaseExact_copyToUser
          (fun _ _ => phaseExact_modifyTask_samePhase _ _ _ (fun _ => rfl) (fun _ => rfl))
          (fun _ _ => phaseExact_modifyTask_samePhase _ _ _ (fun _ => rfl) (fun _ => rfl)) r
      · cases r; exact phaseExact_refl _
  have upTo (fuel : Nat) : ∀ {a b : KernelState} {e1 e2},
      Files.DeliveryReady a.external →
      (∀ task, a.external.task? t = some task → task.process ≠ .namespaceInit) →
      Engine.deliverSignalsUpTo P fuel a t e1 intr growth = .next b e2 →
      Pid1PhaseKeptExact a.external b.external := by
    induction fuel with
    | zero =>
      intro a b e1 e2 _ _ h
      rw [Engine.deliverSignalsUpTo] at h
      exact finWake h
    | succ fuel ih =>
      intro a b e1 e2 rdy op h
      rw [Engine.deliverSignalsUpTo] at h
      dsimp only at h
      split at h <;> try exact finWake h
      rename_i task isTask
      split at h <;> try exact finWake h
      rename_i info _
      split at h <;> try contradiction
      rename_i proc isProc
      let k := Files.dequeueSignal a.external t task info
      obtain ⟨_, nextRdy⟩ := Files.dequeue_signal_frame (info := info) rdy isTask
      have prior : Pid1PhaseKeptExact a.external k := by
        unfold k Files.dequeueSignal
        split
        · exact phaseExact_trans (phaseExact_setTask_other _ _ _ otherTid)
            (phaseExact_modifyTask_samePhase _ _ _ (fun _ => rfl) (fun _ => rfl))
        · exact phaseExact_trans (phaseExact_modifyProcess _ _ _)
            (phaseExact_modifyTask_samePhase _ _ _ (fun _ => rfl) (fun _ => rfl))
      have nextOp : ∀ tk, k.task? t = some tk → tk.process ≠ .namespaceInit := by
        intro tk htk
        have eqPr : (k.task? t).map Task.process = (a.external.task? t).map Task.process := by
          unfold k Files.dequeueSignal
          split
          · rw [task?_modifyTask, task?_setTask]; simp [isTask]
          · rw [task?_modifyTask]; simp only [↓reduceIte]
            have mp : (a.external.modifyProcess task.process
                fun p => {p with sharedPending := p.sharedPending.erase info}).task? t = some task := isTask
            rw [mp, isTask]; rfl
        rw [htk, isTask] at eqPr
        exact (Option.some.inj eqPr) ▸ op task isTask
      split at h
      · exact phaseExact_trans prior (ih nextRdy nextOp h)
      · rename_i notIgn
        have isDef : (proc.action info.number).handler = Signal.SIG_DFL := by
          rcases rdy.actions _ _ isProc _ with d | ig
          · exact d
          · simp [Signal.Action.ignores, ig] at notIgn
        simp only [isDef, bne_self_eq_false, Bool.false_eq_true, ite_false] at h
        change (ite ((k.unkillable task.process && !Signal.unblockable info.number) = true) _ _) =
          Step.Result.next b e2 at h
        by_cases prot : (k.unkillable task.process && !Signal.unblockable info.number) = true
        · rw [ite_eq_left prot] at h
          exact phaseExact_trans prior (ih nextRdy nextOp h)
        · rw [ite_eq_right prot] at h
          cases act : Signal.defaultAction info.number <;> rw [act] at h <;> try contradiction
          exact phaseExact_trans prior (phaseExact_fatal_delivery nextRdy.root
            (Option.map_eq_some_iff.mp nextRdy.init) (op task isTask) h)
  have withRefresh {r : Step.Result}
      (ran' : Rseq.onUserReturn t r = .next u out)
      (each : ∀ v emitted, r = .next v emitted → Pid1PhaseKeptExact s.external v.external) :
      Pid1PhaseKeptExact s.external u.external := by
    cases r with
    | next v emitted => exact phaseExact_trans (each v emitted rfl) (userRet ran')
    | _ => simp [Rseq.onUserReturn] at ran'
  unfold Engine.deliverSignals at ran
  apply withRefresh ran
  intro v emitted dispatch
  split at dispatch
  · split at dispatch
    · exact upTo _ ready otherProc dispatch
    · exact fin dispatch
  · exact fin dispatch

private def attemptedStateLocal : Attempt.Result → Option KernelState
  | .completed s | .syscall s | .trap _ s => some s
  | .gap _ | .reject => none

private theorem classifiedLocal {s u : KernelState} {tid}
    (found : attemptedStateLocal (Attempt.classify tid s) = some u) : s = u := by
  unfold Attempt.classify at found
  repeat' first | exact Option.some.inj found | contradiction | split at found

private theorem attempt_other_phaseExact (platform : Files.GeneratedPlatformFrame)
    {s u : KernelState} {tid} (other : tid ≠ pid1) (i : StepInputs)
    (task : KernelData.UserExecution s.external tid)
    (ran : Attempt.run P s task i = .completed u ∨ Attempt.run P s task i = .syscall u ∨
      ∃ trap, Attempt.run P s task i = .trap trap u) :
    s.external.current ≠ some pid1 → Pid1PhaseKeptExact s.external u.external := by
  have gen {a b : KernelState} {tsc fault}
      (st : letI : X86.Machine.Bindings := {P.bindings with timestamp := fun {_} => ⟨pure tsc⟩}
        X86.Machine.step a (Attempt.translation fault) Attempt.delivery {} = some (.next b))
      (nc : a.external.current ≠ some pid1) : Pid1PhaseKeptExact a.external b.external := by
    obtain ⟨back, ch⟩ := (platform a b tsc fault st).changes
    rcases ch with heq | ⟨tid', t', trap', hcur, _, _, heq⟩
    · rw [heq]; exact phaseExact_refl _
    · have ne1 : tid' ≠ pid1 := fun eq => nc (hcur.trans (congrArg some eq))
      rw [heq]; exact phaseExact_setTask_other {a.external with backing := back} tid' _ ne1
  have cow {k v : KernelData} {trap} (h : Attempt.repairWrite? k tid trap = some v) :
      Pid1PhaseKeptExact k v := by
    unfold Attempt.repairWrite? at h
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨_, _, t, _, _, _, _, _, mid, copy, rfl⟩ := h
    have cp := phaseExact_cow_page k t.space (trap.cr2.toNat / BackingStore.pageSize)
    rw [copy, Option.getD_some] at cp
    exact phaseExact_trans cp (phaseExact_modifyTask_other _ tid _ other)
  have stk {k v : KernelData} {trap fails} (h : Attempt.growStack? k tid trap fails = some v) :
      Pid1PhaseKeptExact k v := by
    obtain ⟨_, _, _, _, _, _, _, _, _, rfl⟩ := growStack?_eq_some h
    have gr : ∀ a b c d e, Pid1PhaseKeptExact k (StackGrowth.grow k a b c d e) :=
      fun a b c d e => by unfold StackGrowth.grow; split <;> exact phaseExact_refl _
    exact phaseExact_trans (gr _ _ _ _ _) (phaseExact_modifyTask_other _ tid _ other)
  have restarting (tsc fault fuel fail bits) (a b : KernelState)
      (found : attemptedStateLocal (Attempt.runRestarting P tid tsc fault fail (fun _ _ => {}) fuel bits a) = some b)
      (nc : a.external.current ≠ some pid1) : Pid1PhaseKeptExact a.external b.external := by
    induction fuel generalizing a fail bits with
    | zero => contradiction
    | succ fuel ih =>
      rw [Attempt.runRestarting] at found
      split at found <;> try contradiction
      split at found <;> try contradiction
      rename_i after executed
      have eqExtA : (attemptState a bits).external = a.external := rfl
      have first : Pid1PhaseKeptExact a.external after.external :=
        eqExtA ▸ gen executed (eqExtA.symm ▸ nc)
      have ncAfter : after.external.current ≠ some pid1 := first.2.2 nc
      cases hk : Attempt.classify tid after with
      | reject | gap _ => simp [hk, attemptedStateLocal] at found
      | completed v =>
        have eqV : after = v := classifiedLocal (u := v) (by rw [hk]; rfl)
        simp only [hk, attemptedStateLocal, Option.some.injEq] at found
        exact found ▸ eqV ▸ first
      | syscall v =>
        have eqV : after = v := classifiedLocal (u := v) (by rw [hk]; rfl)
        simp only [hk, attemptedStateLocal, Option.some.injEq] at found
        exact found ▸ eqV ▸ first
      | trap trap stopped =>
        have eqS : after = stopped := classifiedLocal (u := stopped) (by rw [hk]; rfl)
        rw [hk] at found
        dsimp only at found
        split at found
        · rename_i fixed repaired
          have c1 : Pid1PhaseKeptExact after.external fixed := eqS ▸ cow repaired
          have rest := ih _ _ _ found (c1.2.2 ncAfter)
          exact phaseExact_trans first (phaseExact_trans c1 rest)
        · split at found
          · rename_i fixed grown
            have g1 : Pid1PhaseKeptExact after.external fixed := eqS ▸ stk grown
            have rest := ih _ _ _ found (g1.2.2 ncAfter)
            exact phaseExact_trans first (phaseExact_trans g1 rest)
          · have eqB : stopped = b := Option.some.inj found
            exact eqB ▸ eqS ▸ first
  have done_ : attemptedStateLocal (Attempt.run P s task i) = some u := by
    rcases ran with h | h | ⟨trap, h⟩ <;> simp [h, attemptedStateLocal]
  unfold Attempt.run at done_
  split at done_ <;> try contradiction
  exact restarting _ _ _ _ _ s u done_

theorem run_other_keeps_parked {h s w u es i ctx} (_inv : Invariant installed h s w)
    (mi : MachineInv s) (parked : ∃ t, s.external.task? pid1 = some t ∧ t.phase = .parked ctx)
    (notCur : s.external.current ≠ some pid1)
    (step : Engine.step P s (.run i) = .next u es) :
    (∃ t, u.external.task? pid1 = some t ∧ t.phase = .parked ctx) ∧ u.external.current ≠ some pid1 := by
  have platform := ProvableZdr.Gate.FrameProofs.generatedPlatformFrame
  obtain ⟨_, procs⟩ := mi.procs
  obtain ⟨t0, f0, ph0⟩ := parked
  have exactOf {k : KernelData} (ex : Pid1PhaseKeptExact s.external k) :
      (∃ t, k.task? pid1 = some t ∧ t.phase = .parked ctx) ∧ k.current ≠ some pid1 := by
    have m := ex.1
    simp only [f0, Option.map_some, ph0] at m
    obtain ⟨t', f', ph'⟩ := Option.map_eq_some_iff.mp m
    exact ⟨⟨t', f', ph'⟩, ex.2.2 notCur⟩
  apply exactOf
  cases curr : s.external.current with
  | none => simp [Engine.step, curr] at step
  | some tid =>
    have other : tid ≠ pid1 := fun eq => notCur (curr.trans (congrArg some eq))
    simp only [Engine.step, curr, Option.isNone_some, Bool.false_and, Bool.false_eq_true,
      ite_false] at step
    cases user : s.external.userExecution? tid with
    | none => rw [user] at step; contradiction
    | some task =>
      simp only [user] at step
      cases ran : Attempt.run P s task i with
      | completed next =>
        rw [ran] at step; cases step
        exact attempt_other_phaseExact platform other i task (.inl ran) notCur
      | syscall next =>
        simp only [ran] at step
        cases callerFound : next.external.userExecution? tid with
        | none => rw [callerFound] at step; contradiction
        | some caller =>
          rw [callerFound] at step; cases step
          exact phaseExact_trans
            (attempt_other_phaseExact platform other i task (.inr (.inl ran)) notCur)
            (phaseExact_setTask_other _ tid _ other)
      | trap fault next =>
        simp only [ran] at step
        cases reached : next.external.taskAt? tid with
        | none => rw [reached] at step; contradiction
        | some ref =>
          rw [reached] at step
          have prior := attempt_other_phaseExact platform other i task (.inr (.inr ⟨fault, ran⟩)) notCur
          obtain ⟨root, groups, threads⟩ :=
            Files.attempt_processes platform i task (.inr (.inr ⟨fault, ran⟩))
          have refProc : ref.task.process ≠ .namespaceInit := by
            have eqPr := threads tid
            rw [Option.get_mem ref.present] at eqPr
            cases orig : s.external.task? tid with
            | none => rw [orig] at eqPr; cases eqPr
            | some origT =>
              rw [orig] at eqPr
              have same := Option.some.inj eqPr
              change ((next.external.task? tid).get ref.present).process ≠ .namespaceInit
              rw [same, procs.leaders tid origT orig]
              intro eqInit
              apply other
              cases tid; exact congrArg Tid.mk (congrArg ProcessId.val eqInit)
          have trapEx : Pid1PhaseKeptExact next.external u.external := by
            unfold Engine.trapped at step
            dsimp only [Id.run, bind, pure] at step
            split at step <;> try contradiction
            rename_i proc present
            split at step <;> try contradiction
            split at step <;> try contradiction
            rename_i sig _
            have forced : Engine.forcedHandler proc ref.task sig = none := by
              have before : s.external.process? ref.task.process = some proc := by
                simpa only [KernelData.process?, groups] using present
              rcases mi.defaultActions _ _ before sig with d | ig
              · simp [Engine.forcedHandler, d]
              · simp [Engine.forcedHandler, ig]
            rw [forced] at step
            obtain ⟨t1, f1, g1, _, _⟩ := mi.pid1.pid1Process.task
            have initNext : ∃ t, next.external.task? pid1 = some t ∧ t.process = .namespaceInit := by
              have eq1 := threads pid1
              simp only [f1, Option.map_some, g1] at eq1
              exact Option.map_eq_some_iff.mp eq1
            exact phaseExact_fatal_delivery (root.trans mi.pid1.pid1Process.rootNamespace)
              initNext refProc step
          exact phaseExact_trans prior trapEx
      | reject | gap => rw [ran] at step; contradiction

theorem schedule_keeps_scrub {h s w u es tid ctx}
    (inv : Invariant installed h s w) (mi : MachineInv s)
    (step : Engine.step P s (.schedule tid) = .next u es)
    (scrub : Control.scrubContext s = some ctx) :
    Control.scrubContext u = some ctx := by
  obtain ⟨_, procs⟩ := mi.procs
  obtain ⟨t, found, tGroup, tLive, _⟩ := mi.pid1.pid1Process.task
  obtain ⟨p, pFound, pLive, _, _⟩ := mi.pid1.pid1Process.group
  have groupLives : (s.external.process? t.process).bind (·.groupExit) = none := by
    rw [tGroup, pFound]; exact pLive
  by_cases toPid1 : tid = pid1
  · subst toPid1
    by_cases cur : s.external.current = some pid1
    · have same : u = s := by
        have step' := step
        simp only [Engine.step, cur, Option.isNone_some, Bool.false_and, Bool.false_eq_true,
          ite_false, Engine.schedule, Id.run] at step'
        split at step'
        · rename_i refTask _
          simp only [beq_self_eq_true, ite_true] at step'
          cases ph : refTask.task.phase <;> simp only [ph] at step' <;> try contradiction
          all_goals exact (Step.Result.next.inj step').1.symm
        · contradiction
      rw [same, scrub]
    · have parked : t.phase = .parked ctx := by
        cases ph : t.phase <;>
          simp [Control.scrubContext, found, cur, ph, guard, bind, Option.bind, pure] at scrub
        rw [scrub]
      exact (parked_parent_context inv found parked groupLives step).2.trans scrub
  · -- Switching to `tid ≠ pid1`
    have step' := step
    simp only [Engine.step, procs.noNotification, Option.isSome_none, Bool.and_false,
      Bool.false_eq_true, ite_false] at step'
    unfold Engine.schedule at step'
    simp only [Id.run] at step'
    cases ref : s.external.taskAt? tid with
    | none => simp [ref] at step'
    | some refTask =>
      simp only [ref] at step'
      by_cases curTid : (s.external.current == some tid) = true
      · rw [ite_eq_left curTid] at step'
        cases ph : refTask.task.phase <;> simp [ph] at step'
        all_goals obtain ⟨rfl, _⟩ := step'; exact scrub
      · rw [ite_eq_right curTid] at step'
        by_cases busy : (refTask.task.phase == .exec &&
            ((s.external.process? refTask.task.process).bind (·.groupExit)).isNone &&
            !s.external.onlyThread tid refTask.task.process) = true
        · rw [ite_eq_left busy] at step'; contradiction
        · rw [ite_eq_right busy] at step'
          have tidProcNe : refTask.task.process ≠ .namespaceInit := by
            rw [procs.leaders tid refTask.task (TaskAt.lookup refTask)]
            intro eqInit; apply toPid1; cases tid; exact congrArg Tid.mk (congrArg ProcessId.val eqInit)
          have readyS : Files.DeliveryReady s.external :=
            Files.DeliveryReady.of_process mi.pid1.pid1Process mi.defaultActions
          have finishCase (k : KernelData) (incoming : Option Machine.ThreadContext)
              (intr : Option (BitVec 64 × Syscalls.Errno))
              (hParked : (k.task? pid1).map Task.phase = some (.parked ctx))
              (hInit : (k.task? pid1).map Task.process = some .namespaceInit)
              (hRdy : Files.DeliveryReady k)
              (hTid : k.task? tid = some refTask.task)
              (hf : (Id.run do
                let k := {k with current := some tid}
                if refTask.task.exitWork.isSome then return Step.Result.next {s with external := k} []
                if let some status := (s.external.process? refTask.task.process).bind (·.groupExit) then
                  match (privconst% LinuxUser.Engine LinuxUser.Engine.killProcessStep)
                      {s with external := k} refTask.task.process status [] false with
                  | .next next events =>
                    if (next.external.task? tid).any (·.exitWork.isSome) then
                      return Step.Result.next {next with external.current := some tid} events
                    return Step.Result.next next events
                  | result => return result
                match incoming with
                | none => return Step.Result.next {s with external := k} []
                | some context =>
                  let k := k.setTask tid {refTask.task with phase := .user}
                  return Engine.deliverSignals P {context.installUser s with external := k} tid [] intr) =
                .next u es) : Control.scrubContext u = some ctx := by
            have ofExactU (ex : Pid1PhaseKeptExact {k with current := some tid} u.external) :
                Control.scrubContext u = some ctx := by
              have hcur : u.external.current ≠ some pid1 :=
                ex.2.2 (fun eq => toPid1 (Option.some.inj eq))
              have ph := ex.1.trans hParked
              obtain ⟨tk, fk, phk⟩ := Option.map_eq_some_iff.mp ph
              simp [Control.scrubContext, fk, phk]
            simp only [Id.run] at hf
            split at hf
            · obtain ⟨rfl, _⟩ := Step.Result.next.inj hf
              exact ofExactU (phaseExact_refl _)
            · cases hge : (s.external.process? refTask.task.process).bind (·.groupExit) with
              | some status =>
                simp only [hge] at hf
                cases hkp : (privconst% LinuxUser.Engine LinuxUser.Engine.killProcessStep)
                    {s with external := {k with current := some tid}} refTask.task.process status [] false with
                | next next events =>
                  simp only [hkp] at hf
                  have kpEx := phaseExact_fatal_delivery hRdy.root
                    (Option.map_eq_some_iff.mp hInit) tidProcNe hkp
                  split at hf
                  · obtain ⟨rfl, _⟩ := Step.Result.next.inj hf
                    exact ofExactU (phaseExact_trans kpEx ⟨rfl, rfl, fun _ eq => toPid1 (Option.some.inj eq)⟩)
                  · obtain ⟨rfl, _⟩ := Step.Result.next.inj hf
                    exact ofExactU kpEx
                | _ => simp [hkp] at hf
              | none =>
                simp only [hge] at hf
                cases incoming with
                | none =>
                  obtain ⟨rfl, _⟩ := Step.Result.next.inj hf
                  exact ofExactU (phaseExact_refl _)
                | some context =>
                  simp only at hf
                  have setEx : Pid1PhaseKeptExact {k with current := some tid}
                      (({k with current := some tid} : KernelData).setTask tid {refTask.task with phase := .user}) :=
                    phaseExact_setTask_other _ tid _ toPid1
                  have rdySet : Files.DeliveryReady
                      (({k with current := some tid} : KernelData).setTask tid {refTask.task with phase := .user}) := by
                    refine ⟨hRdy.root, ?_, hRdy.actions⟩
                    change Option.map Task.process
                      ((({k with current := some tid} : KernelData).setTask tid {refTask.task with phase := .user}).task? pid1) =
                      some .namespaceInit
                    rw [task?_setTask]; simp only [toPid1, Ne.symm toPid1, ↓reduceIte]; exact hRdy.init
                  have opSet : ∀ tk, (({k with current := some tid} : KernelData).setTask tid
                      {refTask.task with phase := .user}).task? tid = some tk → tk.process ≠ .namespaceInit := by
                    intro tk htk
                    rw [task?_setTask] at htk; simp at htk; rw [← htk]; exact tidProcNe
                  exact ofExactU (phaseExact_trans setEx
                    (phaseExact_deliverSignals rdySet toPid1 opSet hf))
          have outgoingCase (incoming : Option Machine.ThreadContext)
              (intr : Option (BitVec 64 × Syscalls.Errno))
              (hout : (Id.run do
                let mut kernel := s.external
                if let some current := kernel.current then
                  let some task := kernel.task? current | return Step.Result.reject
                  match task.phase with
                  | .user =>
                    let out := Machine.ThreadContext.capture s
                    if out.inShadow then return Step.Result.reject
                    if Machine.debugPending s then return Step.Result.gap (.feature "a pending debug trap")
                    if s.CPL != 3 then return Step.Result.reject
                    kernel := kernel.setTask current {Rseq.scheduleRefresh task with phase := .parked out}
                  | .starting _ _ | .exiting _ | .exec => pure ()
                  | .parked _ | .syscall _ | .trapped _ | .blocked _ _ | .interrupted _ _ =>
                    return Step.Result.reject
                let k := {kernel with current := some tid}
                if refTask.task.exitWork.isSome then return Step.Result.next {s with external := k} []
                if let some status := (s.external.process? refTask.task.process).bind (·.groupExit) then
                  match (privconst% LinuxUser.Engine LinuxUser.Engine.killProcessStep)
                      {s with external := k} refTask.task.process status [] false with
                  | .next next events =>
                    if (next.external.task? tid).any (·.exitWork.isSome) then
                      return Step.Result.next {next with external.current := some tid} events
                    return Step.Result.next next events
                  | result => return result
                match incoming with
                | none => return Step.Result.next {s with external := k} []
                | some context =>
                  let k := k.setTask tid {refTask.task with phase := .user}
                  return Engine.deliverSignals P {context.installUser s with external := k} tid [] intr) =
                .next u es) : Control.scrubContext u = some ctx := by
            simp only [Id.run] at hout
            cases hcur : s.external.current with
            | none =>
              simp only [hcur] at hout
              have parked : t.phase = .parked ctx := by
                cases ph : t.phase <;>
                  simp [Control.scrubContext, found, hcur, ph, guard, bind, Option.bind, pure] at scrub
                rw [scrub]
              exact finishCase s.external incoming intr (by simp [found, parked]) (by simp [found, tGroup])
                readyS (TaskAt.lookup refTask) hout
            | some cid =>
              simp only [hcur] at hout
              cases hct : s.external.task? cid with
              | none => simp only [hct] at hout; contradiction
              | some ctask =>
                simp only [hct] at hout
                have cidNeTid : cid ≠ tid := fun eq => by simp [hcur, eq] at curTid
                by_cases cidIs1 : cid = pid1
                · subst cidIs1
                  cases Option.some.inj (hct.symm.trans found)
                  cases cph : t.phase with
                  | user =>
                    have ctxEq : Machine.ThreadContext.capture s = ctx := by
                      simpa [Control.scrubContext, found, hcur, cph, guard, bind, Option.bind, pure] using scrub
                    simp only [cph] at hout
                    split at hout <;> try contradiction
                    split at hout <;> try contradiction
                    split at hout <;> try contradiction
                    let k' := s.external.setTask pid1 {Rseq.scheduleRefresh t with phase := .parked (Machine.ThreadContext.capture s)}
                    exact finishCase k' incoming intr
                      (by simp [k', task?_setTask, ctxEq])
                      (by simp [k', task?_setTask, Rseq.scheduleRefresh, tGroup])
                      ⟨readyS.root, by simp [k', task?_setTask, Rseq.scheduleRefresh, tGroup], readyS.actions⟩
                      (by simp [k', task?_setTask, toPid1, Ne.symm toPid1, TaskAt.lookup refTask]) hout
                  | starting _ _ | exiting _ | exec =>
                    simp [Control.scrubContext, found, cph, bind, Option.bind] at scrub
                  | parked _ | syscall _ | trapped _ | blocked _ _ | interrupted _ _ =>
                    simp only [cph] at hout; contradiction
                · have parked : t.phase = .parked ctx := by
                    cases ph : t.phase <;>
                      simp [Control.scrubContext, found, hcur, cidIs1, ph, guard, bind, Option.bind, pure] at scrub
                    rw [scrub]
                  cases cph : ctask.phase with
                  | user =>
                    simp only [cph] at hout
                    split at hout <;> try contradiction
                    split at hout <;> try contradiction
                    split at hout <;> try contradiction
                    let k' := s.external.setTask cid {Rseq.scheduleRefresh ctask with phase := .parked (Machine.ThreadContext.capture s)}
                    exact finishCase k' incoming intr
                      (by simp [k', task?_setTask, cidIs1, Ne.symm cidIs1, found, parked])
                      (by simp [k', task?_setTask, cidIs1, Ne.symm cidIs1, found, tGroup])
                      ⟨readyS.root, by simp [k', task?_setTask, cidIs1, Ne.symm cidIs1, found, tGroup], readyS.actions⟩
                      (by simp [k', task?_setTask, cidNeTid, Ne.symm cidNeTid, TaskAt.lookup refTask]) hout
                  | starting _ _ | exiting _ | exec =>
                    simp only [cph] at hout
                    exact finishCase s.external incoming intr (by simp [found, parked]) (by simp [found, tGroup])
                      readyS (TaskAt.lookup refTask) hout
                  | parked _ | syscall _ | trapped _ | blocked _ _ | interrupted _ _ =>
                    simp only [cph] at hout; contradiction
          cases rph : refTask.task.phase with
          | parked pctx => simp only [rph, pure_bind] at step'; exact outgoingCase (some pctx) none step'
          | starting _ _ | exiting _ | exec => simp only [rph, pure_bind] at step'; exact outgoingCase none none step'
          | blocked _ _ =>
            simp only [rph] at step'
            by_cases ext : ((s.external.process? refTask.task.process).bind (·.groupExit)).isSome = true
            · simp only [ext, ite_true, pure_bind] at step'
              exact outgoingCase none none step'
            · simp only [ext, ite_false] at step'; contradiction
          | interrupted entry code =>
            simp only [rph, pure_bind] at step'
            exact outgoingCase (some (entry.complete code.result)) (some (entry.context.get .rax, code)) step'
          | user | syscall _ | trapped _ => simp only [rph] at step'; contradiction

private theorem prologue_run_step {h s i u es} (m : Control.MachineControl h s)
    (active : Control.selected s) (inP : s.RIP ∈ prologuePCs)
    (step : Engine.step P s (.run i) = .next u es) :
    Control.selected u ∧ (u.RIP ∈ prologuePCs ∨ u.RIP = 0x4011a0) := by
  simp only [prologuePCs, List.mem_cons, List.not_mem_nil, or_false] at inP
  rcases inP with p | p | p | p | p | p | p | p | p
  · obtain ⟨sel, rip⟩ := ReqEndRows.step400e89 m active p step; exact ⟨sel, .inl (by rw [rip]; decide)⟩
  · obtain ⟨sel, rip⟩ := ReqEndRows.step400e90 m active p step; exact ⟨sel, .inl (by rw [rip]; decide)⟩
  · obtain ⟨sel, rip⟩ := ReqEndRows.step400e97 m active p step; exact ⟨sel, .inl (by rw [rip]; decide)⟩
  · obtain ⟨sel, rip⟩ := ReqEndRows.step400e9a m active p step; exact ⟨sel, .inl (by rw [rip]; decide)⟩
  · obtain ⟨_, _, sel, rip, _, _, _⟩ :=
      direct_call_exec (dest := 0x400014) m active (by rw [p]; decide +kernel) (by rw [p]; decide +kernel) step
    exact ⟨sel, .inl (by rw [rip]; decide)⟩
  · obtain ⟨sel, rip⟩ := ReqEndRows.step400014 m active p step; exact ⟨sel, .inl (by rw [rip]; decide)⟩
  · obtain ⟨sel, rip⟩ := ReqEndRows.step400016 m active p step; exact ⟨sel, .inl (by rw [rip]; decide)⟩
  · obtain ⟨sel, rip⟩ := ReqEndRows.step400019 m active p step; exact ⟨sel, .inl (by rw [rip]; decide)⟩
  · obtain ⟨_, _, sel, rip, _, _, _⟩ :=
      direct_call_exec (dest := 0x4011a0) m active (by rw [p]; decide +kernel) (by rw [p]; decide +kernel) step
    exact ⟨sel, .inr rip⟩

theorem no_child_at_prologue
    (visibleKept : Pid1VisibleKept) (machine : ReachedMachineInv)
    {pcs : List (BitVec 64)} {outside : BitVec 64} (notWin : ¬ ChildWindow outside.toNat)
    (stepFn : ∀ {h s i u es}, Control.MachineControl h s → Control.selected s →
      s.RIP ∈ pcs → Engine.step P s (.run i) = .next u es →
      Control.selected u ∧ (u.RIP ∈ pcs ∨ u.RIP = outside))
    {pre mid : List Edge} {s w} {tid : Tid}
    (inv : Invariant installed (pre ++ mid) s w)
    (child : outstandingChild pre = some tid)
    (init : ∀ s0, DispatcherPath s0 mid s →
      ∃ ctx, Control.scrubContext s0 = some ctx ∧ ctx.RIP ∈ pcs)
    (endHidden : Control.scrubContext s = none) : False := by
  suffices h : ∃ ctx, Control.scrubContext s = some ctx ∧ ctx.RIP ∈ pcs by
    obtain ⟨_, someCtx, _⟩ := h
    rw [endHidden] at someCtx
    cases someCtx
  have walk : ∀ {a steps b} {front : List Edge} {w'},
      Invariant installed (front ++ steps) b w' →
      DispatcherPath a steps b →
      outstandingChild front = some tid →
      (∃ ctx, Control.scrubContext a = some ctx ∧ ctx.RIP ∈ pcs) →
      ∃ ctx, Control.scrubContext b = some ctx ∧ ctx.RIP ∈ pcs := by
    intro a steps b front w' invAll path
    induction path generalizing front with
    | nil =>
      intro _ ha; exact ha
    | @cons a d u es tail b step _ _ ih =>
      intro hChild ⟨ctx, scrubA, pcA⟩
      let e : Edge := ⟨a, d, u, es⟩
      have split : front ++ e :: tail = front ++ e :: tail := rfl
      obtain ⟨_, invA⟩ := inv_step_source invAll split
      obtain ⟨_, invU⟩ := archive_step invAll split
      have miA := machine invA
      have keepChild : outstandingChild (front ++ [e]) = some tid := by
        rw [outstandingChild_snoc, hChild]
        cases obs : e.call with
        | none => simp [childAfter, obs]
        | some c =>
          have ne1 : c.tid ≠ pid1 := visible_call_other ⟨ctx, scrubA, rfl⟩ obs
          simp [childAfter, obs, ne1]
      have nextScrub : ∃ ctx', Control.scrubContext u = some ctx' ∧ ctx'.RIP ∈ pcs := by
        cases d with
        | network id ev =>
          exact ⟨ctx, (scrubContext_network step).trans scrubA, pcA⟩
        | trigger id ans => exact (Pid1Phase.trigger invA miA step).elim
        | externalPipeEnd _ => external_pipe_end
        | reapExternal pid => exact (Pid1Phase.reapExternal invA miA step).elim
        | schedule t => exact ⟨ctx, schedule_keeps_scrub invA miA step scrubA, pcA⟩
        | reply ans =>
          exact ⟨ctx, visibleKept invA miA (.inl ⟨ans, rfl⟩) step scrubA, pcA⟩
        | resume t ans =>
          exact ⟨ctx, visibleKept invA miA (.inr ⟨t, ans, rfl⟩) step scrubA, pcA⟩
        | run i =>
          by_cases selA : Control.selected a
          · have ctxEq : ctx = Machine.ThreadContext.capture a :=
              Option.some.inj (scrubA.symm.trans (Control.activeContext selA.1 selA.2))
            have pcRun : a.RIP ∈ pcs := by
              have ripEq : a.RIP = ctx.RIP := by rw [ctxEq]; rfl
              rw [ripEq]; exact pcA
            obtain ⟨selU, inP | atPhase⟩ := stepFn invA.endpoint.refined.machine selA pcRun step
            · exact ⟨_, Control.activeContext selU.1 selU.2, inP⟩
            · have inWin := invU.endpoint.refined.lifetime.parent tid keepChild selU.1 selU.2
              rw [atPhase] at inWin
              exact (notWin inWin).elim
          · have ⟨parkedA, notCur⟩ : (∃ t, a.external.task? pid1 = some t ∧ t.phase = .parked ctx) ∧
                a.external.current ≠ some pid1 := by
              cases lookup : a.external.task? pid1 with
              | none => simp [Control.scrubContext, lookup] at scrubA
              | some tk =>
                cases ph : tk.phase with
                | user =>
                  by_cases cur : a.external.current = some pid1
                  · exact (selA ⟨cur, by simp [lookup, ph, Task.Phase.isUser]⟩).elim
                  · simp [Control.scrubContext, lookup, ph, cur, guard, bind, Option.bind, pure] at scrubA
                | parked saved =>
                  have eqS : saved = ctx := by
                    simpa [Control.scrubContext, lookup, ph, bind, Option.bind, pure] using scrubA
                  refine ⟨⟨tk, rfl, eqS ▸ ph⟩, ?_⟩
                  intro cur
                  simp only [Engine.step, cur, Option.isNone_some, Bool.false_and, Bool.false_eq_true,
                    ite_false] at step
                  cases hu : a.external.userExecution? pid1 with
                  | none => rw [hu] at step; cases step
                  | some ue =>
                    have h1 := TaskAt.lookup ue.toTaskAt
                    rw [lookup] at h1
                    cases Option.some.inj h1
                    have h2 := ue.user
                    rw [ph] at h2
                    cases h2
                | _ => simp [Control.scrubContext, lookup, ph, bind, Option.bind] at scrubA
            obtain ⟨⟨tk, fk, phk⟩, _⟩ := run_other_keeps_parked invA miA parkedA notCur step
            exact ⟨ctx, by simp [Control.scrubContext, fk, phk], pcA⟩
      exact ih (front := front ++ [e]) (by simpa using invAll) keepChild nextScrub
  cases mid with
  | nil => exact init s .nil
  | cons first rest =>
    obtain ⟨st, path⟩ := last_segment (e := first) inv.reached
    exact walk inv (.cons st (fun _ => trivial) path) child (init first.before (.cons st (fun _ => trivial) path))

theorem no_child_at_record_origin
    (visibleKept : Pid1VisibleKept) (machine : ReachedMachineInv)
    {pre mid : List Edge} {s w} {tid : Tid}
    (inv : Invariant installed (pre ++ mid) s w)
    (child : outstandingChild pre = some tid)
    (init : ∀ s0, DispatcherPath s0 mid s →
      ∃ ctx, Control.scrubContext s0 = some ctx ∧ ctx.RIP ∈ prologuePCs)
    (endHidden : Control.scrubContext s = none) : False :=
  no_child_at_prologue visibleKept machine (outside := 0x4011a0) (by decide +kernel)
    prologue_run_step inv child init endHidden

end ProvableZdr.Gate.Proof.Receive
