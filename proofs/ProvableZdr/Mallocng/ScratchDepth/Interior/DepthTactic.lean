import ProvableZdr.Mallocng.ScratchDepth.Interior.Block
import X86Proofs.Lift.Generated.Values.Add
import X86Proofs.Lift.Generated.Values.Pop
import X86Proofs.Lift.Generated.Values.Push
import X86Proofs.Lift.Generated.Values.Sub

namespace ProvableZdr.Mallocng.ScratchDepth.Interior
open X86 X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift LinuxUser

private abbrev stackSlot (map : RegMap) : Nat := (map.lookup 4).getD 0

private theorem keptAt {n m src dst d} {ops : Ops (OpOn KernelData) n m}
    (before : (4,stackSlot src) ∈ src) (after : (4,stackSlot src) ∈ dst) :
    Delta src dst ops d d := Delta.kept before after

theorem sub_eq_delta (x k : BitVec 64) (d e : Nat) (h : BitVec.ofNat 64 d + k = BitVec.ofNat 64 e) :
    x - k = x + BitVec.ofNat 64 d - BitVec.ofNat 64 e := by
  rw [← h]
  bv_omega

theorem add_eq_delta (x k : BitVec 64) (d e : Nat) (h : k + BitVec.ofNat 64 e = BitVec.ofNat 64 d) :
    x + k = x + BitVec.ofNat 64 d - BitVec.ofNat 64 e := by
  rw [← h]
  bv_omega

private def Updates {n m} (src dst : RegMap) (ops : Ops (OpOn KernelData) n m)
    (adjust : BitVec 64 → BitVec 64) : Prop :=
  ∀ {cm : CodeMap} {v : Values Value n} {w : Values Value m} {k u : KernelData},
    ops.eval (dialect cm) v k = some (w,u) → ∀ (hi : stackSlot src < n) (hj : stackSlot dst < m),
      w[stackSlot dst].get 64 = adjust (v[stackSlot src].get 64)

private theorem subAt {n m src dst d e} {ops : Ops (OpOn KernelData) n m}
    (ordered : d ≤ e) (before : (4,stackSlot src) ∈ src) (after : (4,stackSlot dst) ∈ dst)
    (effect : Updates src dst ops (· - BitVec.ofNat 64 (e-d))) : Delta src dst ops d e := by
  apply Delta.updated before after
  intro cm v w k u ran hi hj
  exact (effect ran hi hj).trans (sub_eq_delta _ _ d e (by rw [← BitVec.ofNat_add,Nat.add_sub_of_le ordered]))

private theorem addAt {n m src dst d e} {ops : Ops (OpOn KernelData) n m}
    (ordered : e ≤ d) (before : (4,stackSlot src) ∈ src) (after : (4,stackSlot dst) ∈ dst)
    (effect : Updates src dst ops (· + BitVec.ofNat 64 (d-e))) : Delta src dst ops d e := by
  apply Delta.updated before after
  intro cm v w k u ran hi hj
  exact (effect ran hi hj).trans (add_eq_delta _ _ d e (by rw [← BitVec.ofNat_add,Nat.sub_add_cancel ordered]))

macro "allocator_slot_mem" : tactic => `(tactic|
  (simp -failIfUnchanged only [InstrsOn.map]
   decide +kernel))

macro "allocator_stack_update" : tactic => `(tactic|
  (intro cm v w k u ran hi hj
   first
   | (obtain ⟨_, first⟩ := first_output (dialect cm) rfl ran
      refine Eq.trans (congrArg (Value.get 64) first) ?_
      simp -failIfUnchanged only [cfg_eval,ite_true,Value.get_mk]
      all_goals rfl)
   | (obtain ⟨_, second⟩ := second_output (dialect cm) rfl rfl ran
      refine Eq.trans (congrArg (Value.get 64) second) ?_
      simp -failIfUnchanged (disch := decide) only [cfg_eval,ite_true,Value.get_mk]
      first | rfl | exact congrArg (fun z : Value => z.get 64 + 8) (Vector.getElem_push_lt (xs := v) hi))))

/-- Find the RSP slots in the generated register maps. Kernel checks both
    memberships and the SSA expression for every changing instruction. -/
macro "instruction_depths" : tactic => `(tactic|
  (repeat' (apply Depths.cons
            · first
              | exact keptAt (by allocator_slot_mem) (by allocator_slot_mem)
              | apply subAt (by decide) (by allocator_slot_mem) (by allocator_slot_mem)
                allocator_stack_update
              | apply addAt (by decide) (by allocator_slot_mem) (by allocator_slot_mem)
                allocator_stack_update)
   exact Depths.last _))

end ProvableZdr.Mallocng.ScratchDepth.Interior
