import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.ParentAttestSwitch

namespace ProvableZdr.Gate.Proof.QuietRest.ParentWire.Transfer
open Spec Spec.Gate LinuxUser LinuxUserPrelude CallSetup Pid1Entries Sub.Kept

/-- The five non-READY gate_main callers of record_phase, with their site markers. -/
def leg (k : Fin 5) : Nat × Nat × Nat :=
  (#v[(0x400d32,0x400d39,0x400d48),(0x400da8,0x400daf,0x400dbe),(0x400e89,0x400e90,0x400e9d),
      (0x400eb5,0x400ebc,0x400eca),(0x400fb8,0x400fbf,0x400fce)] : Vector (Nat × Nat × Nat) 5)[k]

def transferPC (isPipe : Bool) : Nat := if isPipe then 0x403379 else 0x4031e9

def path (isPipe : Bool) (k : Fin 5) : Row where
  anchors := [.at (leg k).1]
  live := if isPipe then [
    ⟨(leg k).2.1,(leg k).2.2,[]⟩,
    ⟨0x4011a0,0x4011ba,[0x400020,(leg k).2.2]⟩,
    ⟨0x4012ad,0x4012b3,[0x400020,(leg k).2.2]⟩,
    ⟨0x402bdf,0x402d1b,[0x400020,(leg k).2.2]⟩,
    ⟨0x4032c7,0x40339a,[0x400020,(leg k).2.2]⟩,
    ⟨0x400014,0x400020,[(leg k).2.2]⟩,
    ⟨0x4066d0,0x406714,[0x402bfc,0x400020,(leg k).2.2]⟩,
    ⟨0x400100,0x400117,[0x402c16,0x400020,(leg k).2.2]⟩,
    ⟨0x400100,0x400117,[0x402c2e,0x400020,(leg k).2.2]⟩,
    ⟨0x400100,0x400117,[0x402c3f,0x400020,(leg k).2.2]⟩,
    ⟨0x4066d0,0x406714,[0x402c62,0x400020,(leg k).2.2]⟩,
    ⟨0x400160,0x400170,[0x403379,0x400020,(leg k).2.2]⟩] else [
    ⟨(leg k).2.1,(leg k).2.2,[]⟩,
    ⟨0x4011a0,0x4011c0,[0x400020,(leg k).2.2]⟩,
    ⟨0x40133a,0x4013a2,[0x400020,(leg k).2.2]⟩,
    ⟨0x403111,0x403122,[0x400020,(leg k).2.2]⟩,
    ⟨0x40312d,0x40320c,[0x400020,(leg k).2.2]⟩,
    ⟨0x400014,0x400020,[(leg k).2.2]⟩,
    ⟨0x4066d0,0x406714,[0x40313f,0x400020,(leg k).2.2]⟩,
    ⟨0x406720,0x4067ef,[0x4031bd,0x400020,(leg k).2.2]⟩,
    ⟨0x400160,0x400170,[0x4031e9,0x400020,(leg k).2.2]⟩,
    ⟨0x406820,0x40698e,[0x406789,0x4031bd,0x400020,(leg k).2.2]⟩]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem closed (isPipe : Bool) (k : Fin 5) : (path isPipe k).closed = true := by
  have «slots» : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 :=
    (show ∀ j : Fin 5, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 by decide) k
  rcases «slots» with rfl | rfl | rfl | rfl | rfl <;> cases isPipe <;> (
    refine Row.closed_of_live (by decide +kernel) (by decide +kernel) ?_
    conv => lhs; arg 1; simp only [path, Bool.false_eq_true, if_false, if_true]
    kept_spans)

end ProvableZdr.Gate.Proof.QuietRest.ParentWire.Transfer
