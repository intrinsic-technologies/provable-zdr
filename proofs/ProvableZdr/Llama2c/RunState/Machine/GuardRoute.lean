import ProvableZdr.Llama2c.RunState.Check
import ProvableZdr.Llama2c.RunState.Machine.WrapperWalk

namespace ProvableZdr.Llama2c.RunState.Machine
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM Img
open Fn.malloc_run_state

theorem WrapperWalk.trans {n k a b c} (front : WrapperWalk n a b) (tail : WrapperWalk k b c) :
    WrapperWalk (n+k) a c := by
  induction front with
  | endAt => simpa only [Nat.zero_add] using tail
  | more fn keeps local_ step _ ih =>
    simpa only [Nat.succ_add] using WrapperWalk.more fn keeps local_ step (ih tail)

private theorem checkedBlock {i body v m stack u}
    (found : (ir π).blocks i=some body) (pos : 0 < (counts i).length)
    (step : (block i body v m stack).blockStep image=.next u) (apart : Basic.Space.FilesApart m) :
    WrapperWalk (counts i).length (block i body v m stack) u := by
  have path := StepsN.of_blockStep (F:=ir π) RunState.lookup step
  have length : max 1 (((ir π).counts i).length - 0)=(counts i).length := by
    change max 1 ((counts i).length-0)=_; omega
  exact WrapperWalk.ofBlock found (length ▸ path) (Nat.le_refl _) apart

/-- A checked interval includes every instruction of the final pointer guard,
    down to the actual choice between the return and the message call. -/
theorem guardRoute {p v m} (h : Guard.Snapshot p v m) (s : Frames)
    (initial : Basic.Space.FilesApart m) (lastStore : Basic.Space.FilesApart (Guard.finalStore v m)) :
    ∃ w, word w 4=word v 4 ∧ w[22]=v[22] ∧ savedControls w=savedControls v ∧
      ((Checked p ∧ ∃ n≤44, WrapperWalk n (block 17 (b17 π) v m s) (block 21 (b21 π) w (Guard.finalStore v m) s)) ∨
       (¬ Checked p ∧ ∃ n≤44, WrapperWalk n (block 17 (b17 π) v m s) (block 22 (b22 π) w (Guard.finalStore v m) s))) := by
  obtain ⟨a,b,z,one,two,three,dst,sp,df,ctrl⟩ := Guard.checkBlocks h s
  have pre := (checkedBlock rfl (by decide) one initial).trans (checkedBlock rfl (by decide) two lastStore)
  have through := pre.trans (checkedBlock rfl (by decide) three lastStore)
  by_cases good : Guard.FirstEleven p
  · rw [ite_eq_left good] at through
    obtain ⟨w,step,keep⟩ := Guard.last z (Guard.finalStore v m) s
    have sp' := (congrArg (Value.get 64) (keep.get 4 (by decide) (by decide))).trans sp
    have df' := (keep.get 22 (by decide) (by decide)).trans df
    have ctrl' : savedControls w=savedControls z := savedControls_of_eq
      (congrArg (Value.get 64) (keep.get 53 (by decide) (by decide)))
      (congrArg (fun x : Value => Prelude.Execution.CallingConvention.mxcsrControlBits (x.get 32)) (keep.get 39 (by decide) (by decide)))
    have full := through.trans (checkedBlock rfl (by decide) step lastStore)
    refine ⟨w,sp',df',ctrl'.trans ctrl,?_⟩
    by_cases zero : p .valueCache=0
    · rw [ite_eq_left (dst.trans zero)] at full
      exact .inr ⟨fun ok => (Guard.checked_iff.mp ok).2 zero,_,by decide,full⟩
    · rw [ite_eq_right (fun z => zero (dst.symm.trans z))] at full
      exact .inl ⟨Guard.checked_iff.mpr ⟨good,zero⟩,_,by decide,full⟩
  · rw [ite_eq_right good] at through
    exact ⟨z,sp,df,ctrl,.inr ⟨fun ok => good (Guard.checked_iff.mp ok).1,_,by decide,through⟩⟩

end ProvableZdr.Llama2c.RunState.Machine
