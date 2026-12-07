import ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc.MapMaxStatement
import ProvableZdr.Gate.Proof.Sub.AttestIoctl.Key.MemcpyLeg
import ProvableZdr.Gate.Proof.Sub.Kept.FnTop
import ProvableZdr.Gate.Proof.Sub.Kept.OfInv
import ProvableZdr.Gate.Census.All
import ProvableZdr.Gate.Census.LiveCryptoDF

/-! # Crossing `map_max`'s inner CALL with `head`'s contract

`cross_leg` (adapted from `cross_call`, `TstrCross.lean`, to `LegP`): inside a
caller's frame PID 1 made the direct CALL `eC` (it pushed `⟨eC, 5⟩`), the callee's body `mid` is a
frame interval, and the edge `eR` pops the frame. Then `eR` is a RET of the callee listed in the
contract's `rets`, the contract applies at `eR` with the CALL `eC` itself, PID 1 was selected on
every edge of `eC :: mid` (`selected_suffix`: the contract's split of the history is at `eC` or
earlier), and `eR` lands on `eC`'s continuation. -/

namespace ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc.MapMaxDraft
open Spec Spec.Gate LinuxUser CallSetup Census Census.Prov

/-- A frame interval after `base` puts its open frames on top of `base`'s call stack. -/
theorem callStack_of_interval {base body : List Edge} {a : List CallFrame}
    (iv : FrameInterval body a) : callStack (base ++ body) = a ++ callStack base := by
  induction iv with
  | start => simp
  | keep _ hk ih => rw [← List.append_assoc, callStack_snoc, ih, hk]; rfl
  | push _ hp ih => rw [← List.append_assoc, callStack_snoc, ih, hp]; rfl
  | pop _ hp ih => rw [← List.append_assoc, callStack_snoc, ih, hp]; rfl

/-- The parts of a pop edge: PID 1's own selected instruction. -/
theorem pop_run {e : Edge} (pop : stackChange e = .pop) :
    ∃ i, e.decision = .run i ∧ Control.selected e.before := by
  obtain ⟨s, d, u, es⟩ := e
  cases d
  case run i =>
    refine ⟨i, rfl, Classical.byContradiction fun no => ?_⟩
    simp [stackChange, no] at pop
  all_goals simp [stackChange] at pop

theorem pop_of_holds {se : StackEffect} {s u : KernelState} {i es}
    (holds : se.Holds s u i es) (pop : stackChange ⟨s, .run i, u, es⟩ = .pop) : se = .retPop := by
  cases se <;> simp only [StackEffect.Holds] at holds
  all_goals first | rfl | (rw [holds.2] at pop; cases pop)

/-- Every reached PC of the function `callee` that pops a frame is in `rets`; none is a SYSCALL. -/
def retOk (callee : Nat) (rets : List Nat) (p : BitVec 64 × StepKind) : Bool :=
  Sub.Kept.fnOf p.1.toNat != callee ||
    match p.2 with
    | .ord .retPop _ => rets.contains p.1.toNat
    | .ord _ _ => true
    | .sys => false

/-- Each RET of `rets` is a `0xc3` in the gate text. -/
def retText (r : Nat) : Bool :=
  decide (0x400000 ≤ r) && decide (r < 0x407000) &&
    decide (Qemu.image.byte (0x23000 + (r - 0x400000)) = 0xc3)

/-- Two splits of one history at CALLs with length-5 frames: if the second is the contract's
(its frame is the top of the call stack) and the first's tail is a frame interval, the first's
`y :: mid` lies inside the second's `x :: body`. -/
theorem selected_suffix {P0 mid pre body : List Edge} {x y : Edge}
    (eq : P0 ++ y :: mid = pre ++ x :: body) (push : stackChange y = .push ⟨y, 5⟩)
    (midIv : FrameInterval mid [])
    (stk : callStack (pre ++ x :: body) = ⟨x, 5⟩ :: callStack pre) :
    ∀ z ∈ y :: mid, z ∈ x :: body := by
  have top : callStack (P0 ++ [y]) = ⟨y, 5⟩ :: callStack P0 := by
    have := callStack_of_interval (base := P0) (FrameInterval.push .start push)
    simpa using this
  have whole : callStack (P0 ++ y :: mid) = ⟨y, 5⟩ :: callStack P0 := by
    have := callStack_of_interval (base := P0 ++ [y]) midIv
    simpa [top] using this
  rcases List.append_eq_append_iff.mp eq with ⟨a', hpre, htail⟩ | ⟨c', hP0, htail⟩
  · cases a' with
    | nil =>
      simp only [List.nil_append] at htail
      rw [htail]
      exact fun z m => m
    | cons y' Y =>
      simp only [List.cons_append, List.cons.injEq] at htail
      obtain ⟨rfl, hmid⟩ := htail
      exfalso
      obtain ⟨aY, ivY⟩ := Key.FrameInterval.prefix' midIv (front := Y) (back := x :: body) hmid
      have atY : callStack ((P0 ++ [y]) ++ Y) = aY ++ ⟨y, 5⟩ :: callStack P0 := by
        rw [callStack_of_interval ivY, top]
      rw [← eq, whole, hpre] at stk
      have pre_eq : callStack (P0 ++ y :: Y) = callStack P0 := by
        have := (List.cons.inj stk).2
        exact this.symm
      rw [show P0 ++ y :: Y = (P0 ++ [y]) ++ Y by simp, atY] at pre_eq
      have := congrArg List.length pre_eq
      simp at this
      omega
  · intro z m
    rw [htail]
    exact List.mem_append_right _ m

/-- **Crossing a nested CALL** with a `LegP` contract. -/
theorem cross_leg (retAligned : Receive.Pid1RetAlignedOwn)
    (liveFrames : Coverage.Pid1LiveFramesOwn)
    {sites rets : List Nat} {R : KernelState → KernelState → Prop} (leg : LegP sites rets R)
    {callPC callee : Nat} (siteMem : callPC ∈ sites)
    (flow : (callPC, Flow.call callee (callPC + 5)) ∈ Census.Prov.successors)
    (retsOK : All.allEntries.all (retOk callee rets) = true)
    (retsText : rets.all retText = true)
    (notCrypto : ReleasePC.cryptoCalls.all (fun r => r.1 != callPC) = true)
    {P0 mid : List Edge} {eC eR : Edge} {w}
    (inv : Invariant installed (P0 ++ eC :: mid) eR.before w)
    (push : stackChange eC = .push ⟨eC, 5⟩) (midIv : FrameInterval mid [])
    (pop : stackChange eR = .pop)
    (step : Engine.step P eR.before eR.decision = .next eR.after eR.events)
    (callAt : eC.before.RIP.toNat = callPC) :
    R eC.before eR.after ∧ (∀ y ∈ eC :: mid, Control.selected y.before) ∧
      eR.after.RIP = eC.before.RIP + 5 ∧ Control.selected eR.after := by
  have stack : callStack (P0 ++ eC :: mid) = ⟨eC, 5⟩ :: callStack P0 := by
    have top : callStack (P0 ++ [eC]) = ⟨eC, 5⟩ :: callStack P0 := by
      have := callStack_of_interval (base := P0) (FrameInterval.push .start push)
      simpa using this
    have := callStack_of_interval (base := P0 ++ [eC]) midIv
    simpa [top] using this
  obtain ⟨i, dec, sel⟩ := pop_run pop
  obtain ⟨b, d, u, es⟩ := eR
  simp only at dec sel step inv ⊢
  subst dec
  have m := inv.endpoint.refined.machine
  -- The RET is one of `rets`.
  have inRets : b.RIP.toNat ∈ rets := by
    cases reached : ReleasePC.reached b.RIP.toNat with
    | true =>
      have top := Sub.Kept.selected_top_frame_flow inv (Sub.Kept.parts_of_inv inv)
        (Sub.Kept.past_of_inv inv) sel reached stack
      simp only [Sub.Pid1Stack.callPC, callAt] at top
      have fnEq : Sub.Kept.fnOf b.RIP.toNat = callee := by
        have := (Sub.Kept.flowAt_of_mem top).symm.trans (Sub.Kept.flowAt_of_mem flow)
        simp only [Option.some.injEq, Flow.call.injEq] at this
        exact this.1
      obtain ⟨k, mem, spec⟩ := All.stepSpec_of_reached reached
      have ok := List.all_eq_true.mp retsOK _ mem
      simp only [retOk, fnEq, bne_self_eq_false, Bool.false_or] at ok
      cases k with
      | sys => simp at ok
      | ord se np =>
        obtain ⟨_, holds, _⟩ := spec inv sel rfl step
        cases pop_of_holds holds pop
        simpa using ok
    | false =>
      have live : Control.LiveCrypto (P0 ++ eC :: mid) b := (m.control sel).resolve_left
        (fun gate => Bool.noConfusion (reached.symm.trans (gate_reached_of_gateInstruction gate)))
      obtain ⟨_, _, _, ⟨_, _, keep⟩ | ⟨_, e, _, _, _, _, call, cs, _⟩⟩ :=
        LiveCryptoDF.liveCrypto_step_stack inv live sel step
      · rw [keep] at pop; cases pop
      · rw [stack] at cs
        obtain ⟨rfl, -⟩ := (CallFrame.mk.inj (List.cons.inj cs).1)
        have bad := List.all_eq_true.mp notCrypto _ call.call
        simp [callAt] at bad
  have text := List.all_eq_true.mp retsText _ inRets
  simp only [retText, Bool.and_eq_true, decide_eq_true_eq] at text
  obtain ⟨⟨lo, hi⟩, op⟩ := text
  -- The contract, at the CALL `eC` itself.
  have chain : [callPC] <+: Sub.Kept.callSites (P0 ++ eC :: mid) := by
    refine ⟨Sub.Kept.callSites P0, ?_⟩
    simp [Sub.Kept.callSites, stack, callAt]
  obtain ⟨pre, call, body, _, split, cs, _, _, _, _, r, selAll⟩ :=
    leg (e0 := ⟨b, .run i, u, es⟩) inv sel inRets rfl step siteMem chain
  have stk : callStack (pre ++ call :: body) = ⟨call, 5⟩ :: callStack pre := by
    rw [← split]; exact cs
  rw [stack] at cs
  obtain ⟨rfl, -⟩ := CallFrame.mk.inj (List.cons.inj cs).1
  have inside := selected_suffix split push midIv stk
  -- The landing.
  obtain ⟨f, tl, hs, top⟩ := retAligned inv sel lo hi op
  rw [stack] at hs
  obtain ⟨rfl, -⟩ := List.cons.inj hs
  have slot := liveFrames inv _ (stack ▸ List.mem_cons_self)
  obtain ⟨rip, _, ext⟩ := gate_ret_step m sel lo hi op step
  refine ⟨r, fun y my => selAll y (inside y my), ?_, ?_⟩
  · rw [rip, SlotSaved.stackTop_eq slot sel top]
    rfl
  · exact ⟨by rw [ext]; exact sel.1, by rw [ext]; exact sel.2⟩

end ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc.MapMaxDraft
