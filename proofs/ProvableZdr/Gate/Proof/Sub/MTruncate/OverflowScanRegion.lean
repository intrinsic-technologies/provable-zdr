import ProvableZdr.Gate.Proof.Sub.Kept.OfSrc

namespace ProvableZdr.Gate.Proof.Sub.MTruncate.OverflowScan
open Spec Spec.Gate LinuxUser LinuxUser.Machine CallSetup Census Census.Prov Kept

/-- From the clock issue to the end of either six-word scan. Shared wrappers
carry their caller so their RET returns to the same scan. -/
def spans : List Span := [
  ⟨0x400328,0x40032a,[0x4036db]⟩, ⟨0x4036e0,0x4037a5,[]⟩,
  ⟨0x400200,0x400214,[0x4037a5]⟩,
  ⟨0x40398d,0x403a64,[]⟩,
  ⟨0x400280,0x400297,[0x40399c]⟩, ⟨0x400260,0x400272,[0x4039c2]⟩,
  ⟨0x400220,0x400234,[0x403a28]⟩,
  ⟨0x400400,0x4004f4,[0x403a64]⟩,
  ⟨0x400280,0x400297,[0x40041a,0x403a64]⟩,
  ⟨0x400260,0x400272,[0x400446,0x403a64]⟩,
  ⟨0x400220,0x400234,[0x4004c7,0x403a64]⟩]

/-- Both possible edges out of the inlined scan and both out of Request::cleanup. -/
def scanEnds : List (Nat × Nat) := [
  (0x403a07,0x4057dd), (0x403a4f,0x4057dd),
  (0x4004b6,0x4004f6), (0x4004e7,0x4004f6)]

def Position (h : List Edge) (ctx : ThreadContext) : Prop := ∃ p ∈ spans, onSpan h ctx p

def State (h : List Edge) (s : KernelState) : Prop := ∀ ctx, Here s ctx → Position h ctx

/-- A direct run can leave only through the scan ends. A syscall completion
can also leave through the fork wrapper, which the deadline history excludes. -/
def successorOK (pc : Nat) (chain : List Nat) : Flow → Bool
  | .next ts => ts.all fun dst => covers spans dst chain || scanEnds.contains (pc,dst)
  | .call dst _ => covers spans dst (pc :: chain)
  | .syscall dst => covers spans dst chain || (pc == 0x400214 && dst == 0x400216)
  | .ret => match chain with
    | [] => false
    | caller :: rest => match successors.lookup caller with
      | some (.call _ dst) => covers spans dst rest
      | _ => false
  | .invalid => false

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem checked : spans.all (fun p => successors.all (fun r =>
    !p.has r.1 || successorOK r.1 p.chain r.2)) = true := by decide +kernel

theorem checked_at {pc fl p} (mem : p ∈ spans) (atPC : p.has pc = true)
    (row : (pc, fl) ∈ successors) : successorOK pc p.chain fl = true := by
  have all := List.all_eq_true.mp checked _ mem
  simpa only [atPC, Bool.not_true, Bool.false_or] using List.all_eq_true.mp all _ row

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- The saved issue PC of the overflowing clock is in its sole measured caller's frame. -/
theorem at_clock_issue {h s w ctx} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (here : Here s ctx) (pc : ctx.RIP.toNat = 0x400328) : State h s := by
  intro other otherHere
  have same := Here.unique otherHere here
  subst other
  have reached : ReleasePC.reached ctx.RIP.toNat = true := by rw [pc]; decide
  have parts := parts_of_src src
  cases stack : callStack h with
  | nil =>
    have top := (fnTop_of_parts inv parts (past_of_src src)).top _ here reached
    change FnAt _ (fnOf ctx.RIP.toNat) at top
    rw [stack, pc] at top
    exact (show fnOf 0x400328 ∉ rootFns by decide) top |>.elim
  | cons f tail =>
    have row := top_frame_flow inv parts (past_of_src src) here reached stack
    rw [pc] at row
    have unique : successors.all (fun r => match r.2 with
      | .call dst _ => dst != 0x400310 || r.1 == 0x4036db | _ => true) = true := by decide +kernel
    have caller : Pid1Stack.callPC f = 0x4036db := by
      simpa only [show fnOf 0x400328 = 0x400310 by decide, bne_self_eq_false,
        Bool.false_or, beq_iff_eq] using List.all_eq_true.mp unique _ row
    refine ⟨⟨0x400328,0x40032a,[0x4036db]⟩, by decide, ?_, ?_, ?_⟩
    · exact Nat.le_of_eq pc.symm
    · rw [pc]; decide
    · change [0x4036db] <+: callSites h
      rw [callSites_of stack, List.map_cons, caller]
      exact (List.prefix_cons_inj _).mpr List.nil_prefix

end ProvableZdr.Gate.Proof.Sub.MTruncate.OverflowScan
