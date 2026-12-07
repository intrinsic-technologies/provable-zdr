import ProvableZdr.Llama2c.RunState.Check

namespace ProvableZdr.Llama2c.RunState.Guard
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img.Fn.malloc_run_state

/-- Blocks 17 through 20 branch to the ordinary epilogue exactly when all
    twelve checked results are nonzero. Both successors see the same final
    value-cache store, including when the first check already failed. -/
theorem decideGuard {p v m} (h : Snapshot p v m) (s : Frames) :
    ∃ w, word w 4=word v 4 ∧ w[22]=v[22] ∧ savedControls w=savedControls v ∧
      ((Checked p ∧ StepsLe Img.image 44 (block 17 (b17 π) v m s) (block 21 (b21 π) w (finalStore v m) s)) ∨
       (¬Checked p ∧ StepsLe Img.image 44 (block 17 (b17 π) v m s) (block 22 (b22 π) w (finalStore v m) s))) := by
  obtain ⟨a,go,dst,sp,df,ctrl⟩ := checks h s
  by_cases good : FirstEleven p
  · rw [ite_eq_left good] at go
    obtain ⟨w,step,keep⟩ := last a (finalStore v m) s
    have sp' := (congrArg (Value.get 64) (keep.get 4 (by decide) (by decide))).trans sp
    have df' := (keep.get 22 (by decide) (by decide)).trans df
    have ctrl' : savedControls w=savedControls a := savedControls_of_eq
      (congrArg (Value.get 64) (keep.get 53 (by decide) (by decide)))
      (congrArg (fun x : Value => Prelude.Execution.CallingConvention.mxcsrControlBits (x.get 32)) (keep.get 39 (by decide) (by decide)))
    refine ⟨w,sp',df',ctrl'.trans ctrl,?_⟩
    by_cases zero : p .valueCache=0
    · rw [ite_eq_left (dst.trans zero)] at step
      exact .inr ⟨fun ok => (checked_iff.mp ok).2 zero,go.trans (StepsLe.blockAt lookup step (by decide : max 1 (counts 20).length≤2))⟩
    · rw [ite_eq_right (fun z => zero (dst.symm.trans z))] at step
      exact .inl ⟨checked_iff.mpr ⟨good,zero⟩,go.trans (StepsLe.blockAt lookup step (by decide : max 1 (counts 20).length≤2))⟩
  · rw [ite_eq_right good] at go
    exact ⟨a,sp,df,ctrl,.inr ⟨fun ok => good (checked_iff.mp ok).1,go.mono (by decide)⟩⟩

end ProvableZdr.Llama2c.RunState.Guard
