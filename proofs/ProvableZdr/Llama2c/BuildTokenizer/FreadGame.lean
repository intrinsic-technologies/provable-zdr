import ProvableZdr.Llama2c.BuildTokenizer.BufferedFault
import ProvableZdr.Llama2c.BuildTokenizer.EmptyGame

namespace ProvableZdr.Llama2c.BuildTokenizer.FreadNull
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img Musl.Stdio Musl.Stdio.Fread

/-- The window comparison in the real FILE selects the applicable proof.
    Both alternatives describe the same public one-item call. -/
noncomputable def spec : CallsSpec true where
  faultMap := some instrs.knows
  Ctx := Call
  pre c v m := c.Holds v m ∧ if first c=last c then EmptyInput c else BufferedInput c
  post c o rs := first c=last c ∧ emptySpec.post c o rs
  fault K c tid u rs := if first c=last c then emptySpec.fault K c tid u rs else bufferedSpec.fault K c tid u rs

/-- The two null-destination sites in build_tokenizer use this contract.
    Its only normal return is zero items, after sticky EOF or one syscall. -/
theorem budget (limit : Nat) : CallsBudgetAt image "fread" spec limit 147 := by
  rintro c v m _ ⟨args,h⟩ s
  by_cases empty : first c=last c
  · rw [ite_eq_left empty] at h
    obtain ⟨t,ent,run⟩ := emptyBudget limit c v m (Nat.zero_le _) ⟨args,h⟩ s
    refine ⟨t,ent,?_⟩
    intro K L tid cur only α obs acc
    apply Calls.mapEnd (run K L tid cur only α obs acc)
    rintro a u ((⟨F,o,rs,fn_,last,stack,out,post,log⟩|⟨_,_,no,_⟩)|⟨cert,rs,fault,log⟩)
    · exact CallsEnd.of_returnThread ⟨F,fn_,last,stack,out⟩ ⟨empty,post⟩ log
    · exact no.elim
    · exact .inr ⟨cert,rs,by simpa only [spec,ite_eq_left empty] using fault,log⟩
  · rw [ite_eq_right empty] at h
    obtain ⟨t,ent,run⟩ := bufferedBudget limit c v m (Nat.zero_le _) ⟨args,h⟩ s
    refine ⟨t,ent,?_⟩
    intro K L tid cur only α obs acc
    apply CallsSegment.mono (n:=48)
    · apply Calls.mapEnd (run K L tid cur only α obs acc)
      rintro a u ((⟨_,_,_,_,_,_,_,no,_⟩|⟨_,_,no,_⟩)|⟨cert,rs,fault,log⟩)
      · exact no.elim
      · exact no.elim
      · exact .inr ⟨cert,rs,by simpa only [spec,ite_eq_right empty] using fault,log⟩
    · decide

theorem contract : SatisfiesCalls image "fread" spec := fun limit => ⟨147,budget limit⟩

end ProvableZdr.Llama2c.BuildTokenizer.FreadNull
