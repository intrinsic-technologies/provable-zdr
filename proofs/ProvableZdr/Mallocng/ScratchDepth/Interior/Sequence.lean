import ProvableZdr.Mallocng.ScratchDepth.Interior.CheckEdges
import ProvableZdr.Mallocng.ScratchDepth.Interior.DepthTactic
import ProvableZdr.Llama2c.Img.Link

namespace ProvableZdr.Mallocng.ScratchDepth.Interior

open X86 X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs

/-- A checked sequence follows the same ordered instruction lists as the
    image's generated `FuncInstrs.ofBlocks` certificate. -/
def BlockCertificate (f : Sym) (b : Nat) (is : InstrsOn KernelData Target Target.sig Reg.count) : Prop :=
  (4,4) ∈ is.map → ∃ ds, CheckedBlock allocatorDepth (· ∈ allocatorNames) f b ProvableZdr.Llama2c.Img.code is ds

inductive Sequence (f : Sym) : Nat → List (InstrsOn KernelData Target Target.sig Reg.count) → Prop where
  | nil {offset} : Sequence f offset []
  | cons {offset head tail} (checked : BlockCertificate f offset head) (rest : Sequence f (offset+1) tail) :
      Sequence f offset (head :: tail)

theorem Sequence.get {f offset blocks} (seq : Sequence f offset blocks) (i : Nat) (inside : i < blocks.length)
    (default : InstrsOn KernelData Target Target.sig Reg.count) :
    BlockCertificate f (offset+i) (blocks.getD i default) := by
  induction seq generalizing i with
  | nil => simp at inside
  | cons head rest ih =>
    cases i with
    | zero => exact head
    | succ i =>
      simpa only [List.getD_cons_succ,Nat.add_right_comm,Nat.add_assoc,Nat.succ_eq_add_one] using ih i (by simpa using inside)

private theorem short_list {ds : List Nat} (short : ds.all (fun d => decide (d ≤ 248)) = true) :
    ∀ d ∈ ds, d ≤ 248 := fun d included => of_decide_eq_true (List.all_eq_true.mp short d included)

/-- Check the displacement before every instruction, then the actual final
    transfer against the successor or saved continuation. -/
macro "stack_block" ds:term " ends " edge:tacticSeq : tactic => `(tactic|
  (intro _
   refine ⟨$ds, ?_, rfl, short_list (by decide +kernel), ?_⟩
   · instruction_depths
   · $edge))

end ProvableZdr.Mallocng.ScratchDepth.Interior
