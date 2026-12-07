import ProvableZdr.Gate.Proof.Sub.Kept.OfSrc

/-! # Control flow from the input-pair return to its first possible close

The ordinary preparation code leads to the parent close, the overflow scan, or
Request::cleanup. The two panic branches call gate_stop. The shared syscall
wrappers keep the caller that fixes their return address.
-/

namespace ProvableZdr.Gate.Proof.Sub.Pid1FdSources.InputPath
open Spec Spec.Gate LinuxUser LinuxUser.Machine CallSetup Census Census.Prov Sub.Kept

def spans : List Span := [
  ⟨0x400083, 0x4000a7, []⟩,
  ⟨0x402c1b, 0x402d1b, []⟩,
  ⟨0x4032c7, 0x403415, []⟩,
  ⟨0x4036a8, 0x4037bc, []⟩,
  ⟨0x40398d, 0x4039c7, []⟩,
  ⟨0x403a61, 0x403a64, []⟩,
  ⟨0x405df7, 0x405e04, []⟩,
  ⟨0x4005f0, 0x400643, [0x40008a]⟩,
  ⟨0x4008e5, 0x4008e5, [0x40008a]⟩,
  ⟨0x400047, 0x400082, [0x40008f]⟩,
  ⟨0x400280, 0x400297, [0x40041a,0x403a64]⟩,
  ⟨0x400260, 0x400272, [0x400446,0x403a64]⟩,
  ⟨0x400280, 0x400297, [0x400623,0x40008a]⟩,
  ⟨0x400260, 0x400272, [0x400643,0x40008a]⟩,
  ⟨0x400117, 0x400117, [0x402c16]⟩,
  ⟨0x400100, 0x400117, [0x402c2e]⟩,
  ⟨0x400100, 0x400117, [0x402c3f]⟩,
  ⟨0x4066d0, 0x406714, [0x402c62]⟩,
  ⟨0x400160, 0x400170, [0x403379]⟩,
  ⟨0x400220, 0x400234, [0x403409]⟩,
  ⟨0x400310, 0x40032a, [0x4036db]⟩,
  ⟨0x400200, 0x400216, [0x4037a5]⟩,
  ⟨0x400280, 0x400297, [0x40399c]⟩,
  ⟨0x400260, 0x400272, [0x4039c2]⟩,
  ⟨0x400400, 0x40045d, [0x403a64]⟩,
  ⟨0x405e49, 0x405e4d, [0x405dfc]⟩,
  ⟨0x405e49, 0x405e4d, [0x405e04]⟩,
  ⟨0x4003f0, 0x4003f1, [0x405e34,0x405e4d,0x405dfc]⟩,
  ⟨0x4003f0, 0x4003f1, [0x405e34,0x405e4d,0x405e04]⟩,
  ⟨0x405e30, 0x405e34, [0x405e4d,0x405dfc]⟩,
  ⟨0x405e30, 0x405e34, [0x405e4d,0x405e04]⟩]

/-- Entries to the three scans and the direct parent close, followed by
the child branch, early-cleanup branch and terminal wipe edges. -/
def exits : List (Nat × Nat) := [
  (0x40045b,0x40045f), (0x40045d,0x40045f), (0x400272,0x400648), (0x40061e,0x400648),
  (0x4039c7,0x4039ce), (0x4037bc,0x4037c3), (0x4037b3,0x404444), (0x40060e,0x4008c9),
  (0x4000a7,0x4000a7), (0x4000a7,0x4000a9)]

def Position (h : List Edge) (ctx : ThreadContext) : Prop := ∃ p ∈ spans, onSpan h ctx p

def State (h : List Edge) (s : KernelState) : Prop := ∀ ctx, Here s ctx → Position h ctx

def successorOK (pc : Nat) (chain : List Nat) : Flow → Bool
  | .next ts => ts.all fun dst => covers spans dst chain || exits.contains (pc,dst)
  | .call dst _ => covers spans dst (pc :: chain)
  | .syscall dst => covers spans dst chain
  | .ret => match chain with
    | [] => false
    | caller :: rest => match successors.lookup caller with
      | some (.call _ dst) => covers spans dst rest || exits.contains (pc,dst)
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

end ProvableZdr.Gate.Proof.Sub.Pid1FdSources.InputPath
