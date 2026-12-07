import ProvableZdr.Llama2c.Musl.Stdio.FwritexEntry

namespace ProvableZdr.Llama2c.Musl.Stdio.Fwritex
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img

abbrev writePos (c : Call) (m : KernelData) := field m (fp c) 40 64
abbrev lineMode (c : Call) (m : KernelData) := field m (fp c) 144 32

/-- If the complete source exceeds the current room, musl tail-dispatches
it. Otherwise RDI points to the first byte to fill in the FILE buffer. -/
theorem choose {c v m} (r : Registers c v) (file : FileAccess m (fp c)) (s : List (Frame KernelData)) :
    ∃ w, (block 1 Fn.__fwritex.b1 v m s).blockStep image = .next
      (if (word v 0-writePos c m).toNat < (count c).toNat then block 10 Fn.__fwritex.b10 w m s else block 2 Fn.__fwritex.b2 w m s) ∧
      Registers c w ∧ word w 7=writePos c m := by
  have fpEq : Value.get 64 v[12]=fp c := r.file
  have len : Value.get 64 v[13]=count c := r.len
  have rd := file.readAt 40 8 (by decide) (by decide)
  change Readable m (fp c+40) 8 at rd
  rw [Thread.blockStep_enter lookup,Fn.__fwritex.b1_eval,fpEq,ite_eq_left rd,len]
  simp only [Refine.cmpSpec_CF,decide_eq_true_eq]
  change ∃ w, Thread.transfer _ _ _ _ (if (word v 0-writePos c m).toNat < (count c).toNat then _ else _)=_ ∧ _
  by_cases overflow : (word v 0-writePos c m).toNat < (count c).toNat
  all_goals
    simp only [overflow,↓reduceIte,Thread.transfer_jump_local,Thread.enter_of_func lookup,Fn.__fwritex.ir,
      Table.reduceGet?,Option.map_some,Thread.Outcome.ofOption_some]
    exact ⟨_,rfl,⟨r.sp,r.file,r.source,r.len,r.df,r.high,r.ctrl⟩,rfl⟩

/-- A nonnegative lbf word starts the backwards LF scan. A negative one
selects the full copy, bypassing the scan. -/
theorem buffering {c v m} (r : Registers c v) (file : FileAccess m (fp c)) (s : List (Frame KernelData)) :
    ∃ w, (block 2 Fn.__fwritex.b2 v m s).blockStep image = .next
      (if (lineMode c m).msb=false then block 12 Fn.__fwritex.b12 w m s else block 3 Fn.__fwritex.b3 w m s) ∧
      Registers c w ∧ word w 7=word v 7 ∧ ((lineMode c m).msb=false → word w 3=count c) := by
  have fpEq : Value.get 64 v[12]=fp c := r.file
  have rd := file.readAt 144 4 (by decide) (by decide)
  change Readable m (fp c+144) 4 at rd
  rw [Thread.blockStep_enter lookup,Fn.__fwritex.b2_eval,fpEq,ite_eq_left rd]
  simp only [BitVec.and_self,Refine.testFlags_SF,Bool.not_eq_true']
  change ∃ w, Thread.transfer _ _ _ _ (if (lineMode c m).msb=false then _ else _)=_ ∧ _
  by_cases line : (lineMode c m).msb=false
  all_goals
    simp only [line,↓reduceIte,Thread.transfer_jump_local,Thread.enter_of_func lookup,Fn.__fwritex.ir,
      Table.reduceGet?,Option.map_some,Thread.Outcome.ofOption_some]
    refine ⟨_,rfl,⟨r.sp,r.file,r.source,r.len,r.df,r.high,r.ctrl⟩,rfl,?_⟩
    first | exact fun _ => r.len | exact r.len | intro impossible; contradiction

end ProvableZdr.Llama2c.Musl.Stdio.Fwritex
