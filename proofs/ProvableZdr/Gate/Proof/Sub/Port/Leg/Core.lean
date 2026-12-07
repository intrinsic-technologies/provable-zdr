import ProvableZdr.Gate.Proof.Machine.Defs
import ProvableZdr.Gate.Contracts.CallSetup.Joint
import ProvableZdr.Gate.Contracts.CallSetup.RetOrigin
import ProvableZdr.Gate.Contracts.Coverage.KernelFrame
import ProvableZdr.Gate.Proof.Machine.ParentFrame
import ProvableZdr.Gate.Contracts.CallSetup.LastArrival
import ProvableZdr.Gate.Contracts.CallSetup.VisiblePeer
import ProvableZdr.Gate.Contracts.CallSetup.ParentVisibility
import ProvableZdr.Gate.Contracts.CallSetup.RetStep
import ProvableZdr.Gate.Contracts.CallSetup.FramesAt
import ProvableZdr.Gate.Contracts.CallSetup.LiveFrames
import ProvableZdr.Gate.Contracts.CallSetup.BlockCrypto
import ProvableZdr.Gate.Contracts.Coverage.LiveFramesOwn
import ProvableZdr.Gate.Contracts.Receive.ReqEndPrelude
import ProvableZdr.Gate.Census.RunCensus

/-! # Layer A: PID-1 legs (interface)

A *leg* is a stretch of PID 1's own code from a cut point to a boundary. This file is the
gate-level twin of `LinuxUserProofs.Bridge.Certificate` (Bridge/Call.lean): the same four
obligations, with the RAM pairing dropped, because gate code is stepped by the gate's own
kernel rows (`Census.StepSpec`, `GateEffectSite`) instead of a RAM run.

* `Certificate Live Done`: `advance` is the one SEQUENTIAL obligation (PID 1's own instruction at
  a live invariant state stays live or reaches the boundary); `frame` covers every other accepted
  decision (other tasks, network, timers, replies and resumes for PID 1's system calls).
* `Certificate.prefix`: for ANY accepted interleaving, the states before the first boundary are
  live, i.e. a prefix of the leg (twin of `Bridge.Certificate.prefix`).
* `Done` is any predicate. For call legs the boundary is widened from "RAM return" to "the
  call's frame has left PID 1's call stack" (`ActDone`): popped by its RET, or discarded when an
  exit (the panic tail's `gate_stop`) retires the stack. Legs that end at a system call add their
  boundary in `Leg/Syscall.lean`.
* `Live` and `Done` take the history, so call-stack (`callStack h`) and crypto (`LiveCrypto h s`)
  facts can be used inside a leg.
* `Backward Live Start` + `Backward.history`: for consumers that stand at the END of a leg (a
  `SourceAt` at the boundary), the last start edge and "every state since then is live". The
  forward certificate then gives the leg's result from that start.
* Outputs to consumers stay in their shape: `Cut.SourceAt` (Machine/CutProducers.lean), the
  `MachineCuts` clauses, the field-step lemmas. `callLeg_activation` is the generic way back from
  a `SourceAt` state at a call's continuation to that call's activation.
* Notes. `frame`/`advance` receive the invariant of the state after the step: fine for producing
  `SourceAt` facts (`prefix` supplies it), but a proof of a step of the invariant itself cannot run
  a leg through its own last edge. `Prefix` says "still live, or the boundary was reached on some
  prefix"; it does not say every earlier state was live: put what you need along the way in `Live`.
-/

namespace ProvableZdr.Gate.Proof.Leg
open Spec Spec.Gate LinuxUser LinuxUserProofs CallSetup CryptoBridge

/-! ## Steps and observations -/

/-- An accepted decision that is not PID 1's own instruction (the `frame` side). -/
def OtherStep (s : KernelState) (d : Decision) : Prop :=
  ∀ i, d = .run i → ¬ Control.selected s

/-! ## The certificate -/

/-- The leg certificate. `Live h s`: inside the leg; `Done h s`: the boundary. Both obligations
are stated at invariant states (with `MachineInv` there, and the invariant of the state after
the step as well). `advance` is on actual engine steps, so a SYSCALL instruction (attempt
`.syscall`) is an `advance` step and its completion (`.reply`/`.resume`) a `frame` step. -/
structure Certificate (Live Done : List Edge → KernelState → Prop) : Prop where
  frame : ∀ {h s w d u es w'}, Invariant installed h s w → MachineInv s →
    Invariant installed (h ++ [⟨s, d, u, es⟩]) u w' → Live h s → OtherStep s d →
    Engine.step P s d = .next u es → Live (h ++ [⟨s, d, u, es⟩]) u
  advance : ∀ {h s w i u es w'}, Invariant installed h s w → MachineInv s →
    Invariant installed (h ++ [⟨s, .run i, u, es⟩]) u w' → Live h s → Control.selected s →
    Engine.step P s (.run i) = .next u es →
    Live (h ++ [⟨s, .run i, u, es⟩]) u ∨ Done (h ++ [⟨s, .run i, u, es⟩]) u

/-- The conclusion of `Certificate.prefix`: after the accepted path `edges` from `a` (history
`pre` before it), either the leg is still live, or some prefix of the path ends at the first
boundary state. Nothing is said about the decisions after the boundary. -/
def Prefix (Live Done : List Edge → KernelState → Prop) (pre : List Edge) (a : KernelState)
    (edges : List Edge) (t : KernelState) : Prop :=
  Live (pre ++ edges) t ∨
    ∃ front back u, edges = front ++ back ∧ DispatcherPath a front u ∧ Done (pre ++ front) u

/-- The state after the first edge of a path inherits an invariant from the path's endpoint. -/
theorem inv_after_head {pre : List Edge} {e : Edge} {tail : List Edge} {t : KernelState} {w : Cursor}
    (inv : Invariant installed ((pre ++ [e]) ++ tail) t w) (path : DispatcherPath e.after tail t) :
    ∃ w', Invariant installed (pre ++ [e]) e.after w' := by
  cases path with
  | nil => exact ⟨w, by simpa using inv⟩
  | @cons _ d u es tail' v step allow rest =>
    obtain ⟨c, atK⟩ := inv.prefix (pre ++ [e]).length ⟨e.after, d, u, es⟩ (by simp)
    rw [List.take_left] at atK
    exact ⟨c, atK⟩

/-- **Any interleaving.** Along an accepted path from a live state, either every step kept the
leg live, or a prefix of the path reaches the boundary (twin of `Bridge.Certificate.prefix`). -/
theorem Certificate.prefix {Live Done : List Edge → KernelState → Prop} (c : Certificate Live Done)
    (rmi : ∀ {h s w}, Invariant installed h s w → MachineInv s)
    {pre : List Edge} {a : KernelState} {edges : List Edge} {t : KernelState} {w : Cursor}
    (inv : Invariant installed (pre ++ edges) t w) (path : DispatcherPath a edges t)
    (live : Live pre a) : Prefix Live Done pre a edges t := by
  induction path generalizing pre with
  | nil => exact .inl (by simpa using live)
  | @cons s d u es tail v step allow rest ih =>
    have split : pre ++ (⟨s, d, u, es⟩ :: tail) = (pre ++ [⟨s, d, u, es⟩]) ++ tail := by simp
    obtain ⟨c0, atS⟩ := inv.prefix pre.length ⟨s, d, u, es⟩ (by simp)
    have invS : Invariant installed pre s c0 := by simpa using atS
    have invRest : Invariant installed ((pre ++ [⟨s, d, u, es⟩]) ++ tail) v w := split ▸ inv
    obtain ⟨w', invU⟩ := inv_after_head (e := ⟨s, d, u, es⟩) invRest rest
    have next : Live (pre ++ [⟨s, d, u, es⟩]) u ∨ Done (pre ++ [⟨s, d, u, es⟩]) u := by
      by_cases own : (∃ i, d = .run i) ∧ Control.selected s
      · obtain ⟨⟨i, rfl⟩, sel⟩ := own
        exact c.advance invS (rmi invS) invU live sel step
      · exact .inl (c.frame invS (rmi invS) invU live (fun i hd hs => own ⟨⟨i, hd⟩, hs⟩) step)
    rcases next with liveU | doneU
    · rcases ih invRest liveU with liveT | ⟨front, back, x, eq, fp, done⟩
      · exact .inl (by rw [split]; exact liveT)
      · refine .inr ⟨⟨s, d, u, es⟩ :: front, back, x, by rw [eq]; rfl, .cons step allow fp, ?_⟩
        simpa using done
    · exact .inr ⟨[⟨s, d, u, es⟩], tail, u, rfl, .cons step allow .nil, doneU⟩

/-! ## The backward certificate (finding the start from the end) -/

/-! ## Cut legs (backward half; the forward half is `Certificate.prefix`) -/

/-! ## Shared frame fact for leaf wrappers -/

/-! ## Call legs: the frame boundary and the way back from a continuation -/

/-- The frame pushed by the CALL edge `e` (instruction length `len`) is still on PID 1's call
stack, above `callStack pre`. -/
def FrameOn (len : Nat) (pre : List Edge) (e : Edge) (h : List Edge) : Prop :=
  ∃ above, callStack h = above ++ ⟨e, len⟩ :: callStack pre

/-- The call-leg boundary: the CALL's frame has left the stack (popped by its RET, or discarded
when an exit retires the stack). Gives "first return" for free (`callLeg_activation`). -/
def ActDone (len : Nat) (pre : List Edge) (e : Edge) (h : List Edge) (_ : KernelState) : Prop :=
  ¬ FrameOn len pre e h

theorem callStack_of_interval {pre : List Edge} {f : CallFrame}
    (push : callStack (pre ++ [f.edge]) = f :: callStack pre) {body above}
    (iv : FrameInterval body above) : callStack (pre ++ f.edge :: body) = above ++ f :: callStack pre := by
  induction iv with
  | start => simpa using push
  | @keep body above e _ hk ih =>
    rw [show pre ++ f.edge :: (body ++ [e]) = (pre ++ f.edge :: body) ++ [e] by simp,
      callStack_snoc, hk, ih]; rfl
  | @push body above e g _ hp ih =>
    rw [show pre ++ f.edge :: (body ++ [e]) = (pre ++ f.edge :: body) ++ [e] by simp,
      callStack_snoc, hp, ih]; rfl
  | @pop body above e g _ hp ih =>
    rw [show pre ++ f.edge :: (body ++ [e]) = (pre ++ f.edge :: body) ++ [e] by simp,
      callStack_snoc, hp, ih]; rfl

private theorem prefix_step {body : List Edge} {e : Edge}
    (whole : ∃ above, FrameInterval (body ++ [e]) above)
    (ih : ∀ {front back}, body = front ++ back → ∃ above, FrameInterval front above)
    {front back : List Edge} (eq : body ++ [e] = front ++ back) : ∃ above, FrameInterval front above := by
  rcases List.eq_nil_or_concat back with rfl | ⟨L, z, rfl⟩
  · simp only [List.append_nil] at eq
    exact eq ▸ whole
  · exact ih (List.append_inj' (show body ++ [e] = (front ++ L) ++ [z] by simpa using eq) rfl).1

/-- Every prefix of a frame interval is a frame interval. -/
theorem FrameInterval.prefix {body above} (iv : FrameInterval body above) :
    ∀ {front back}, body = front ++ back → ∃ above', FrameInterval front above' := by
  induction iv with
  | start =>
    intro front back eq
    obtain ⟨rfl, -⟩ := List.append_eq_nil_iff.mp eq.symm
    exact ⟨[], .start⟩
  | keep prev hk ih => exact prefix_step ⟨_, .keep prev hk⟩ ih
  | push prev hp ih => exact prefix_step ⟨_, .push prev hp⟩ ih
  | pop prev hp ih => exact prefix_step ⟨_, .pop prev hp⟩ ih

theorem path_split {a : KernelState} {xs ys : List Edge} {t : KernelState}
    (p : DispatcherPath a (xs ++ ys) t) : ∃ m, DispatcherPath a xs m ∧ DispatcherPath m ys t := by
  induction xs generalizing a with
  | nil => exact ⟨a, .nil, p⟩
  | cons x xs ih =>
    cases p with
    | cons step allow rest =>
      obtain ⟨m, p1, p2⟩ := ih rest
      exact ⟨m, .cons step allow p1, p2⟩

theorem path_head {a : KernelState} {e : Edge} {rest : List Edge} {t : KernelState}
    (p : DispatcherPath a (e :: rest) t) : a = e.before ∧ DispatcherPath e.after rest t := by
  cases p with
  | cons _ _ r => exact ⟨rfl, r⟩

/-- First half of the hidden-context origin lemma, covering every scheduler decision including
`externalPipeEnd`. -/
theorem hidden_of_changed {pre w} {e : Edge} {target}
    (inv : Invariant installed pre e.before w) (clear : outstandingChild (pre ++ [e]) = none)
    (arrived : parentAt e.after target) (quiet : parentInstruction e = none)
    (step : Engine.step P e.before e.decision = .next e.after e.events)
    (changed : ¬parentAt e.before target) : Control.scrubContext e.before = none := by
  cases ctx : Control.scrubContext e.before with
  | none => rfl
  | some saved =>
    have atOld : parentAt e.before saved.RIP := ⟨_, ctx, rfl⟩
    have vis : ∀ f ∈ [e], ∃ pc, parentAt f.before pc := by simpa using Exists.intro _ atOld
    have prior : outstandingChild pre = none := (outstanding_visible_suffix vis).symm.trans clear
    have same := visible_parent_peer inv prior ctx quiet step
    obtain ⟨capture, last, rip⟩ := arrived
    exact (changed ⟨_, same ▸ last, rip⟩).elim

/-- `CallSetup.last_parent_or_kernel` with the no-child fact given directly (0x400ea2 is inside
`ChildWindow`; the C11 input supplies the fact there). -/
theorem last_parent_or_kernel_of_clear {h s w} (inv : Invariant installed h s w) (sel : Control.selected s)
    (clear : outstandingChild h = none) (away : s.RIP ≠ 0x400000) :
    ∃ pre e idle cursor, h = pre ++ e :: idle ∧ Invariant installed pre e.before cursor ∧
      Engine.step P e.before e.decision = .next e.after e.events ∧ parentAt e.after s.RIP ∧
      (∀ x ∈ idle, idleAt x s.RIP) ∧
      (parentInstruction e = some e.before.RIP ∨ Control.scrubContext e.before = none) := by
  obtain ⟨pre, e, idle, c, rfl, src, step, pos, changed, rest, _⟩ := last_arrival inv away
    ⟨_, Control.activeContext sel.1 sel.2, rfl⟩
  refine ⟨pre, e, idle, c, rfl, src, step, pos, rest, ?_⟩
  cases recorded : parentInstruction e with
  | some pc =>
    obtain ⟨_, _, _, ip⟩ := parentInstruction_source recorded
    exact .inl (congrArg some ip.symm)
  | none =>
    have vis : ∀ f ∈ idle, ∃ pc, parentAt f.before pc := fun f mem => ⟨_, (rest f mem).2.1⟩
    have after := outstanding_visible_suffix (pre := pre ++ [e]) vis
    simp only [List.append_assoc, List.cons_append, List.nil_append] at after
    exact .inr (hidden_of_changed src (after.symm.trans clear) pos recorded step
      (fun old => changed ⟨recorded, old⟩))

/-- Static facts of a direct CALL at `call` (target `dest`) whose continuation `ret` is entered
only by returns: not a fall-through target, branch target, REP or indirect target, crypto or
syscall continuation. Each field is closed by `decide +kernel` at the instance. -/
structure CallSite (call ret dest : BitVec 64) : Prop where
  prev : CallSetup.previousStart ret.toNat = some call.toNat
  len : CallSetup.gateCallLength call.toNat = some 5
  target : CallSetup.relativeBranchAt call.toNat = some dest
  dest_ne : dest ≠ ret
  direct : CallSetup.gateDirectSources ret.toNat = []
  rep : ret.toNat ∉ ReleasePC.repeatString
  ind : ret.toNat ∉ CallSetup.indirectTargets
  crypto : ∀ row ∈ ReleasePC.cryptoCalls, row.2.2 ≠ ret.toNat
  sys : (syscallPCs.map BitVec.toNat).all
    (fun n => (BitVec.add (BitVec.ofNat 64 n) 2).toNat != ret.toNat) = true
  lo : 0x400000 ≤ ret.toNat
  hi : ret.toNat < 0x407000
  away : ret ≠ 0x400000

/-- The last PID-1 arrival at the continuation `ret` of a direct CALL is a gate RET. -/
theorem call_landing_ret {call ret dest : BitVec 64} (site : CallSite call ret dest) (sb : Census.SwitchBounds) (rmi : ∀ {h s w}, Invariant installed h s w → MachineInv s)
    {h t w} (inv : Invariant installed h t w) (sel : Control.selected t) (pc : t.RIP = ret)
    (clear : outstandingChild h = none) :
    ∃ pre e idle c i, h = pre ++ e :: idle ∧ Invariant installed pre e.before c ∧
      e.decision = .run i ∧ Engine.step P e.before (.run i) = .next e.after e.events ∧
      parentAt e.after ret ∧ (∀ x ∈ idle, idleAt x ret) ∧ Control.selected e.before ∧
      0x400000 ≤ e.before.RIP.toNat ∧ e.before.RIP.toNat < 0x407000 ∧
      Qemu.image.byte (0x23000 + (e.before.RIP.toNat - 0x400000)) = 0xc3 := by
  obtain ⟨pre, e, idle, c, rfl, src, step, pos, rest, kind⟩ :=
    last_parent_or_kernel_of_clear inv sel clear (by rw [pc]; exact site.away)
  rw [pc] at pos rest
  rcases kind with own | hidden
  · obtain ⟨i, dec, selE, _⟩ := parentInstruction_source own
    have stepI : Engine.step P e.before (.run i) = .next e.after e.events := dec ▸ step
    cases Census.strict_run_census_of_switch sb src (rmi src) selE stepI with
    | syscall task entry found phase _ =>
      exfalso
      obtain ⟨ctx, sc, _⟩ := pos
      simp [Control.scrubContext, found, phase] at sc
    | ordinary row next =>
      have selU : Control.selected e.after :=
        ⟨row.current.trans selE.1, by rw [row.task]; exact selE.2⟩
      have ripU : e.after.RIP = ret := (Census.parentAt_selected_eq selU pos).symm
      rcases next with live | strict | ret
      · rcases live_gate_arrival live stepI pos site.lo site.hi with ⟨quiet, _⟩ | ⟨_, e', _, _, _, cc⟩
        · simp [parentInstruction, selE.1, selE.2] at quiet
        · exact (site.crypto _ cc.call rfl).elim
      · rcases strict with adj | ⟨lo, hi, rel⟩ | rep | ind
        · rw [ripU, site.prev] at adj
          have atCall : e.before.RIP = call := BitVec.eq_of_toNat_eq (Option.some.inj adj).symm
          obtain ⟨_, _, _, ripCall, _⟩ := Receive.direct_call_exec (dest := dest)
            src.endpoint.refined.machine selE (by rw [atCall]; exact site.len) (by rw [atCall]; exact site.target) stepI
          rw [ripU] at ripCall
          exact (site.dest_ne ripCall.symm).elim
        · rw [ripU] at rel
          have listed := relative_source_listed lo hi site.lo site.hi rel
          rw [site.direct] at listed
          simp at listed
        · rw [ripU] at rep
          exact (site.rep rep).elim
        · rw [ripU] at ind
          exact (site.ind ind).elim
      · exact ⟨pre, e, idle, c, i, rfl, src, dec, stepI, pos, rest, selE, ret⟩
  · exfalso
    obtain ⟨ctx, shown, ip⟩ := pos
    obtain ⟨p, mem, rip⟩ := hiddenContextInstall src (rmi src) step hidden shown
    rw [ip] at rip
    have no := List.all_eq_true.mp site.sys _ (List.mem_map.mpr ⟨p, mem, rfl⟩)
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq] at no
    simp only [bne_iff_ne, ne_eq] at no
    exact no (by rw [← rip])

/-- **Call legs, generic.** A reached state with PID 1 selected at the continuation `ret` of the
direct CALL at `call` splits at that CALL's edge `eCall`; for every certificate whose boundary is
`ActDone 5`, the activation is live at the RET `eR` into `ret`, and the decisions after the RET
(`idle`) ran no PID-1 instruction. Only generic call/return matching is used (the frame interval
of the RET's top frame), no per-leg history lemma. -/
theorem callLeg_activation {call ret dest : BitVec 64} (site : CallSite call ret dest)
    {Live : List Edge → Edge → List Edge → KernelState → Prop}
    (cert : ∀ pre e, Certificate (Live pre e) (ActDone 5 pre e))
    (start : ∀ {pre e w w'}, Invariant installed pre e.before w →
      Invariant installed (pre ++ [e]) e.after w' → MachineInv e.before → Control.selected e.before →
      e.before.RIP = call → (∃ i, e.decision = .run i) →
      Engine.step P e.before e.decision = .next e.after e.events → Live pre e (pre ++ [e]) e.after)
    (rmi : ∀ {h s w}, Invariant installed h s w → MachineInv s) (sb : Census.SwitchBounds)
    (liveFrames : Coverage.Pid1LiveFramesOwn) (retAligned : Receive.Pid1RetAlignedOwn)
    {h t w} (inv : Invariant installed h t w) (sel : Control.selected t) (pc : t.RIP = ret)
    (clear : outstandingChild h = none) :
    ∃ pre eCall body eR idle c c1 i,
      h = pre ++ eCall :: (body ++ eR :: idle) ∧ Invariant installed pre eCall.before c ∧
      Control.selected eCall.before ∧ eCall.before.RIP = call ∧
      Invariant installed ((pre ++ [eCall]) ++ body) eR.before c1 ∧
      Live pre eCall ((pre ++ [eCall]) ++ body) eR.before ∧
      eR.decision = .run i ∧ Engine.step P eR.before (.run i) = .next eR.after eR.events ∧
      Control.selected eR.before ∧ 0x400000 ≤ eR.before.RIP.toNat ∧ eR.before.RIP.toNat < 0x407000 ∧
      Qemu.image.byte (0x23000 + (eR.before.RIP.toNat - 0x400000)) = 0xc3 ∧
      eR.events = [] ∧ eR.after.external = eR.before.external ∧
      DispatcherPath eR.after idle t ∧ (∀ x ∈ idle, parentInstruction x = none) := by
  obtain ⟨pre1, eR, idle, c1, i, rfl, invR, decR, stepR, posR, idles, selR, lo, hi, op⟩ :=
    call_landing_ret site sb rmi inv sel pc clear
  obtain ⟨ripR, _, extR⟩ := gate_ret_step invR.endpoint.refined.machine selR lo hi op stepR
  obtain ⟨f, older, head, top⟩ := retAligned invR selR lo hi op
  have member : f ∈ callStack pre1 := head ▸ List.mem_cons_self
  have saved : SlotSaved eR.before f := liveFrames invR f member
  have selU : Control.selected eR.after := by simpa only [Control.selected, extR] using selR
  have landing : eR.after.RIP = ret := (Census.parentAt_selected_eq selU posR).symm
  have cont : f.continuation = ret :=
    (saved.stackTop_eq selR top).symm.trans (ripR.symm.trans landing)
  obtain ⟨-, j, decC, selC, _, lenC⟩ := callStack_origin member
  have prevC := frame_caller_pc member
  rw [cont, site.prev] at prevC
  have callPC : f.edge.before.RIP = call := BitVec.eq_of_toNat_eq (Option.some.inj prevC).symm
  have len5 : f.length = 5 := by
    rw [callPC, site.len] at lenC
    exact (Option.some.inj lenC).symm
  have fEq : f = ⟨f.edge, 5⟩ := by rw [← len5]
  obtain ⟨pre, body, split, pushed, _, interval⟩ := callStack_interval (above := []) head
  have push : callStack (pre ++ [f.edge]) = f :: callStack pre := by
    rw [callStack_snoc, pushed]; rfl
  have whole : pre1 ++ eR :: idle = pre ++ f.edge :: (body ++ eR :: idle) := by rw [split]; simp
  obtain ⟨stepC, pathAll⟩ := last_segment (pre := pre) (e := f.edge) (post := body ++ eR :: idle)
    (whole ▸ inv.reached)
  obtain ⟨mid, pathBody, pathRest⟩ := path_split pathAll
  obtain ⟨rfl, pathIdle⟩ := path_head pathRest
  obtain ⟨cC, atC⟩ := inv.prefix pre.length f.edge (by rw [whole]; simp)
  have invC : Invariant installed pre f.edge.before cC := by simpa [whole] using atC
  obtain ⟨cA, invA⟩ := Receive.archive_step inv whole
  have live0 := start invC invA (rmi invC) selC callPC ⟨j, decC⟩ stepC
  have invBody : Invariant installed ((pre ++ [f.edge]) ++ body) eR.before c1 := by
    simpa [split] using invR
  obtain ⟨ord, _, _, _, _⟩ := gate_ret_execution invR.endpoint.refined.machine selR lo hi op stepR
  have esNil : eR.events = [] := (Step.Result.next.inj (stepR.symm.trans ord.step)).2
  rcases (cert pre f.edge).prefix rmi invBody pathBody live0 with liveR | ⟨front, back, u, eqB, _, done⟩
  · exact ⟨pre, f.edge, body, eR, idle, cC, c1, i, whole, invC, selC, callPC, invBody, liveR, decR, stepR,
      selR, lo, hi, op, esNil, extR, pathIdle, fun x mem => (idles x mem).1⟩
  · exfalso
    obtain ⟨above', iv'⟩ := FrameInterval.prefix interval eqB
    apply done
    refine ⟨above', ?_⟩
    have stack := callStack_of_interval push iv'
    rw [fEq] at stack
    simpa using stack

end ProvableZdr.Gate.Proof.Leg
