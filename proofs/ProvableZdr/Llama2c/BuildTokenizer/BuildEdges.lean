import ProvableZdr.Llama2c.BuildTokenizer.BuildRecord

namespace ProvableZdr.Llama2c.BuildTokenizer.Build
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img.Fn.build_tokenizer
set_option maxRecDepth 12000

theorem opened (v : Regs) (m : KernelData) (s : Frames) (nonnull : word v 0≠0) :
    ∃ w, (block 7 b7 v m s).blockStep Img.image=.next (block 8 b8 w m s) ∧ RegistersKeptBut [19] v w := by
  have ne : (Value.get 64 v[0]==0)=false := beq_eq_false_iff_ne.mpr nonnull
  rw [Thread.blockStep_enter lookup,b7_eval]
  simp only [BitVec.and_self,Refine.testFlags_ZF,ne,Bool.false_eq_true,↓reduceIte,
    Thread.transfer_jump_local,Thread.enter_of_func lookup,ir,Table.reduceGet?,Option.map_some,Thread.Outcome.ofOption_some]
  exact ⟨_,rfl,by program_kept_but⟩

/-- The frozen positive vocabulary count initializes RBX to zero. The alignment
    block then falls directly into the first score read. -/
theorem firstRecord (v : Regs) (m : KernelData) (s : Frames) (count : (word v 15).setWidth 32=32000) :
    ∃ w, StepsN Img.image 4 (block 10 b10 v m s) (block 12 b12 w m s) ∧
      w[3]=⟨64,0⟩ ∧ RegistersKeptBut [3,19,20,21] v w := by
  change (Value.get 64 v[15]).setWidth 32=32000 at count
  have first : ∃ w, (block 10 b10 v m s).blockStep Img.image=.next (block 11 b11 w m s) ∧
      w[3]=⟨64,0⟩ ∧ RegistersKeptBut [3,19,20,21] v w := by
    rw [Thread.blockStep_enter lookup,b10_eval]
    simp only [count,BitVec.and_self]
    change ∃ w, Thread.transfer _ _ _ _ (.jump _) = _ ∧ _
    rw [Thread.transfer_jump_local,Thread.enter_of_func lookup]
    exact ⟨_,rfl,rfl,by program_kept_but⟩
  obtain ⟨w,init,bx,kept⟩ := first
  have pass : ∃ x, (block 11 b11 w m s).blockStep Img.image=.next (block 12 b12 x m s) ∧ RegistersKeptBut [] w x := by
    rw [Thread.blockStep_enter lookup,b11_eval,Thread.transfer_jump_local,Thread.enter_of_func lookup]
    exact ⟨_,rfl,by program_kept_but⟩
  obtain ⟨x,pass,allKept⟩ := pass
  exact ⟨x,(StepsN.of_blockStep (F:=ir Img.place_build_tokenizer) lookup init).trans
    (StepsN.of_blockStep (F:=ir Img.place_build_tokenizer) lookup pass),(allKept.get 3 (by decide) (by decide)).trans bx,
    fun i hi => (allKept i (by simp)).trans (kept i hi)⟩

/-- Stack and entry-word facts needed after fclose, before the six pops and ret. -/
structure EpilogueRoom (c : Call) (v : Regs) (m : KernelData) : Prop where
  readable : ∀ k∈[24,32,40,48,56,64,72], Readable m (word v 4+BitVec.ofNat 64 k) 8
  bounded : c.ret.toNat<Memory.userLimit
  link : memLoad m (word v 4+72) 64=c.ret
  base : word v 4+72=c.rsp
  bx : memLoad m (word v 4+24) 64=word c.args 3
  bp : memLoad m (word v 4+32) 64=word c.args 5
  r12 : memLoad m (word v 4+40) 64=word c.args 12
  r13 : memLoad m (word v 4+48) 64=word c.args 13
  r14 : memLoad m (word v 4+56) 64=word c.args 14
  r15 : memLoad m (word v 4+64) 64=word c.args 15
  controls : savedControls v=savedControls c.args

theorem epilogue (c : Call) (v : Regs) (m : KernelData) (r : EpilogueRoom c v m) :
    ∃ o, (block 21 b21 v m []).blockStep Img.image=.done o ∧ c.Returns o ∧ o.store=m ∧ o.values[22]=v[22] := by
  have rd (k : Nat) (inside : k∈[24,32,40,48,56,64,72]) :
      Readable m (Value.get 64 v[4]+BitVec.ofNat 64 k) 8 := r.readable k inside
  have low : (memLoad m (Value.get 64 v[4]+72) 64).toNat<Memory.userLimit := r.link ▸ r.bounded
  rw [Thread.blockStep_enter lookup,b21_eval]
  erw [ite_eq_left (rd 24 (by decide)),ite_eq_left (rd 32 (by decide)),ite_eq_left (rd 40 (by decide)),
    ite_eq_left (rd 48 (by decide)),ite_eq_left (rd 56 (by decide)),ite_eq_left (rd 64 (by decide)),
    ite_eq_left ⟨rd 72 (by decide),low⟩,Thread.transfer_returned,Thread.ret_nil]
  refine ⟨_,rfl,⟨congrArg (fun a : BitVec 64 => some (⟨64,a⟩:Value)) r.link,?_,
    r.bx,r.bp,r.r12,r.r13,r.r14,r.r15,r.controls⟩,rfl,rfl⟩
  change word v 4+80=c.rsp+8
  rw [←r.base,BitVec.add_assoc]
  rfl

end ProvableZdr.Llama2c.BuildTokenizer.Build
