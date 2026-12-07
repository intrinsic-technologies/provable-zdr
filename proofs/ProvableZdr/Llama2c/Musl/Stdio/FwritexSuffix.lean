import ProvableZdr.Llama2c.Musl.Stdio.FwritexReturn

namespace ProvableZdr.Llama2c.Musl.Stdio.Fwritex
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img

/-- The status comparison leaves all registers used by the suffix copy
or the short-write epilogue unchanged. -/
theorem lineTest {c v m} (r : Registers c v) (s : List (Frame KernelData)) :
    ∃ w, (block 15 Fn.__fwritex.b15 v m s).blockStep image=.next
      (if (word v 0).toNat<(word v 3).toNat then block 6 Fn.__fwritex.b6 w m s else block 16 Fn.__fwritex.b16 w m s) ∧
      Registers c w ∧ word w 0=word v 0 ∧ word w 3=word v 3 := by
  rw [Thread.blockStep_enter lookup,Fn.__fwritex.b15_eval]
  simp only [Refine.cmpSpec_CF,decide_eq_true_eq]
  change ∃ w, Thread.transfer _ _ _ _ (if (word v 0).toNat<(word v 3).toNat then _ else _)=_ ∧ _
  by_cases short : (word v 0).toNat<(word v 3).toNat
  all_goals
    simp only [short,↓reduceIte,Thread.transfer_jump_local,Thread.enter_of_func lookup,Fn.__fwritex.ir,
      Table.reduceGet?,Option.map_some,Thread.Outcome.ofOption_some]
    exact ⟨_,rfl,⟨r.sp,r.file,r.source,r.len,r.df,r.high,r.ctrl⟩,rfl,rfl⟩

/-- After a full line write, musl reloads the current FILE position and
advances the source by the prefix length. Only the trailing bytes go to memcpy. -/
theorem suffix {c v m n} (r : Registers c v) (splitAt : word v 3=n) (file : FileAccess m (fp c)) (s : List (Frame KernelData)) :
    ∃ w, (block 16 Fn.__fwritex.b16 v m s).blockStep image=.next (block 4 Fn.__fwritex.b4 w m s) ∧
      word w 7=writePos c m ∧ word w 5=src c+n ∧ word w 14=count c-n ∧ word w 13=count c ∧
      word w 12=fp c ∧ word w 4=c.rsp-40 ∧ w[22]=c.args[22] ∧ word w 15=word c.args 15 ∧ savedControls w=savedControls c.args := by
  have fpEq : Value.get 64 v[12]=fp c := r.file
  have srcEq : Value.get 64 v[5]=src c := r.source
  have total : Value.get 64 v[13]=count c := r.len
  change Value.get 64 v[3]=n at splitAt
  have rd := file.readAt 40 8 (by decide) (by decide)
  change Readable m (fp c+40) 8 at rd
  rw [Thread.blockStep_enter lookup,Fn.__fwritex.b16_eval,fpEq,ite_eq_left rd]
  simp only [srcEq,total,splitAt,Thread.transfer_jump_local,Thread.enter_of_func lookup,Fn.__fwritex.ir,
    Table.reduceGet?,Option.map_some,Thread.Outcome.ofOption_some]
  exact ⟨_,rfl,rfl,rfl,rfl,r.len,r.file,r.sp,r.df,r.high,r.ctrl⟩

end ProvableZdr.Llama2c.Musl.Stdio.Fwritex
