import ProvableZdr.Llama2c.MapWeights.Setup
import ProvableZdr.Llama2c.MapWeights.MallocSites

namespace ProvableZdr.Llama2c.MapWeights
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Compute.Forward Img.Fn.memory_map_weights
set_option maxRecDepth 16000

/-- The signed test of n_layers is positive even when malloc returned null.
    The query destination is moved into RDI before the common layer loop. -/
theorem queryBranchWithPrefixes {v m} (s : Frames) (layers : word v 15=32) (reload : Readable m (word v 4+8) 4) :
    ∃ w, MapperSteps 5 (block 9 (b9 π) v m s) (block 10 (b10 π) w m s) ∧
      word w 7=word v 0 ∧ word w 6=(memLoad m (word v 4+8) 32).signExtend 64 ∧
      RegistersKeptBut [6,7,19,20,21] v w := by
  have go : ∃ w, (block 9 (b9 π) v m s).blockStep Img.image=.next (block 10 (b10 π) w m s) ∧
      word w 7=word v 0 ∧ word w 6=(memLoad m (word v 4+8) 32).signExtend 64 ∧ RegistersKeptBut [6,7,19,20,21] v w := by
    unfold word at reload layers
    unfold block; rw [Thread.blockStep_enter lookup,b9_eval,ite_eq_left reload,layers,ite_eq_right (by decide),
      Thread.transfer_jump_local,Thread.enter_of_func lookup]
    exact ⟨_,rfl,rfl,rfl,by program_kept_but⟩
  obtain ⟨w,step,args⟩ := go
  exact ⟨w,MapperSteps.blockAt lookup step (by decide),args⟩

theorem queryBranch {v m} (s : Frames) (layers : word v 15=32) (reload : Readable m (word v 4+8) 4) :
    ∃ w, StepsLe Img.image 5 (block 9 (b9 π) v m s) (block 10 (b10 π) w m s) ∧
      word w 7=word v 0 ∧ word w 6=(memLoad m (word v 4+8) 32).signExtend 64 ∧
      RegistersKeptBut [6,7,19,20,21] v w := by
  obtain ⟨w,path,rdi,rsi,registers⟩ := queryBranchWithPrefixes s layers reload
  exact ⟨w,path.steps,rdi,rsi,registers⟩

def installUp (v : Regs) (m : KernelData) := memStore m (word v 12+80) (word v 0)

/-- The unshared release flag directs execution to the final malloc after
    installing the up-projection table and computing the classifier cursor. -/
theorem classifierBranchWithPrefixes {v m} (s : Frames) (flag : Readable m (word v 4+44) 1)
    (separate : memLoad m (word v 4+44) 8=0) (slot : Writable Img.image.code m (word v 12+80) 8) :
    ∃ w, MapperSteps 6 (block 30 (b30 π) v m s) (block 33 (b33 π) w (installUp v m) s) ∧
      word w 14=word v 14+word v 8+word v 5 ∧ RegistersKeptBut [14,19] v w := by
  obtain ⟨a,first,advance,bx,sp,r0,regs⟩ : ∃ a, (block 30 (b30 π) v m s).blockStep Img.image=.next (block 31 (b31 π) a m s) ∧
      word a 14=word v 14+word v 8+word v 5 ∧ word a 12=word v 12 ∧ word a 4=word v 4 ∧ word a 0=word v 0 ∧ RegistersKeptBut [14] v a := by
    unfold block; rw [Thread.blockStep_enter lookup,b30_eval,Thread.transfer_jump_local,Thread.enter_of_func lookup]
    exact ⟨_,rfl,rfl,rfl,rfl,rfl,by program_kept_but⟩
  obtain ⟨w,second,keeps,same⟩ : ∃ w, (block 31 (b31 π) a m s).blockStep Img.image=.next (block 33 (b33 π) w (installUp a m) s) ∧
      word w 14=word a 14 ∧ RegistersKeptBut [19] a w := by
    have rd : Readable m (word a 4+44) 1 := sp ▸ flag
    have wr : Writable Img.image.code m (word a 12+80) 8 := bx ▸ slot
    have shared : memLoad m (word a 4+44) 8=0 := sp ▸ separate
    unfold word at rd wr shared
    unfold block; rw [Thread.blockStep_enter lookup,b31_eval]; dsimp only
    rw [ite_eq_left rd,ite_eq_left wr,shared,ite_eq_left (by decide),Thread.transfer_jump_local,Thread.enter_of_func lookup]
    exact ⟨_,rfl,rfl,by program_kept_but⟩
  have eq : installUp a m=installUp v m := by unfold installUp; rw [r0,bx]
  rw [eq] at second
  refine ⟨w,((MapperSteps.blockAt lookup first (Nat.le_refl _)).trans (MapperSteps.blockAt lookup second (Nat.le_refl _))).mono (by decide),
    keeps.trans advance,?_⟩
  intro i hi
  exact (same i (fun h => hi (by simp_all))).trans (regs i (fun h => hi (by simp_all)))

theorem classifierBranch {v m} (s : Frames) (flag : Readable m (word v 4+44) 1)
    (separate : memLoad m (word v 4+44) 8=0) (slot : Writable Img.image.code m (word v 12+80) 8) :
    ∃ w, StepsLe Img.image 6 (block 30 (b30 π) v m s) (block 33 (b33 π) w (installUp v m) s) ∧
      word w 14=word v 14+word v 8+word v 5 ∧ RegistersKeptBut [14,19] v w := by
  obtain ⟨w,path,r14,registers⟩ := classifierBranchWithPrefixes s flag separate slot
  exact ⟨w,path.steps,r14,registers⟩

end ProvableZdr.Llama2c.MapWeights
