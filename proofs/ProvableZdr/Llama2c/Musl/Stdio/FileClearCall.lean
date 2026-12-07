import ProvableZdr.Llama2c.Musl.Stdio.FileClearLoop

namespace ProvableZdr.Llama2c.Musl.Stdio.FileClear
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img

private theorem alignedMask {p : Ptr} (align : p.toNat%16=0) : p.setWidth 32 &&& 15=0 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and]
  change ((p.setWidth 32).toNat &&& (2^4-1))=0
  rw [Nat.and_two_pow_sub_one_eq_mod,BitVec.toNat_setWidth]; omega

/-- The aligned 232-byte branch sets RAX to the zero fill word, prewrites the
last word and sets RCX to 29. -/
theorem enter {c} (e : Entry c) :
    ∃ v, StepsLe image 11 (block 0 Fn.memset.b0 c.args c.mem) (repeatBlock v (clear c 0)) ∧ Live c 0 v := by
  have n : Value.get 64 c.args[2]=232 := e.size
  have byte : (Value.get 64 c.args[6]).setWidth 8=0 := e.byte
  have first : ∃ w, (block 0 Fn.memset.b0 c.args c.mem).blockStep image=.next (block 9 Fn.memset.b9 w c.mem) ∧
      word w 7=dst c ∧ word w 2=232 ∧ word w 0=0 ∧ word w 4=c.rsp ∧ w[22]=c.args[22] ∧ CalleeSavedKept c.args w := by
    rw [Thread.blockStep_enter lookup,Fn.memset.b0_eval,n,byte]
    change ∃ w, Thread.transfer image _ _ _ (.jump _)=_ ∧ _
    simp only [Thread.transfer_jump_local,Thread.enter_of_func lookup,Fn.memset.ir,Table.reduceGet?,Option.map_some,Thread.Outcome.ofOption_some]
    exact ⟨_,rfl,rfl,e.size,rfl,rfl,rfl,CalleeSavedKept.refl _⟩
  obtain ⟨w,go,ptr,size,ax,sp,df,saved⟩ := first
  have atLast : dst c+232-8=addr c 28 := by unfold addr; bv_omega
  have wr := e.file.writeAt 224 8 (by decide) (by decide)
  have aligned : (testFlags ((dst c).setWidth 32 &&& 15)).ZF.getD false=true := by
    rw [alignedMask e.aligned]; rfl
  have second : ∃ u, (block 9 Fn.memset.b9 w c.mem).blockStep image=.next (block 10 Fn.memset.b10 u (clear c 0)) ∧
      word u 1=232 ∧ word u 7=dst c ∧ word u 8=dst c ∧ word u 0=0 ∧ word u 4=c.rsp ∧ u[22]=c.args[22] ∧ CalleeSavedKept c.args u := by
    rw [Thread.blockStep_enter lookup,Fn.memset.b9_eval]
    dsimp only
    unfold word at ptr size ax
    rw [ptr,size,ax,atLast,image_code,ite_eq_left wr,aligned]
    simp only [Bool.not_true,Bool.false_eq_true,↓reduceIte,Thread.transfer_jump_local,Thread.enter_of_func lookup,
      Fn.memset.ir,Table.reduceGet?,Option.map_some,Thread.Outcome.ofOption_some]
    exact ⟨_,rfl,rfl,ptr,rfl,ax,sp,df,saved⟩
  obtain ⟨u,jump,count,p,base,zero,top,dir,keep⟩ := second
  have third : ∃ v, (block 10 Fn.memset.b10 u (clear c 0)).blockStep image=.next (repeatBlock v (clear c 0)) ∧ Live c 0 v := by
    rw [Thread.blockStep_enter lookup,Fn.memset.b10_eval]
    unfold word at count; rw [count]
    simp only [Thread.transfer_jump_local,Thread.enter_of_func lookup,Fn.memset.ir,Table.reduceGet?,Option.map_some,Thread.Outcome.ofOption_some]
    exact ⟨_,rfl,⟨by change word u 7=addr c 0; simpa [addr] using p,rfl,zero,base,top,dir,keep⟩⟩
  obtain ⟨v,next,live⟩ := third
  exact ⟨v,((StepsLe.blockAt lookup go (n:=5) (by decide)).trans (StepsLe.blockAt lookup jump (n:=5) (by decide))).trans
    (StepsLe.blockAt lookup next (n:=1) (by decide)),live⟩

def spec : FnSpec KernelData where
  Ctx := Call
  pre c v m := c.Holds v m ∧ Entry c
  post c o := c.Returns o ∧ word o.values 0=dst c ∧ o.store=clear c 29 ∧ o.values[22]=c.args[22]

theorem within : SatisfiesWithin image "memset" spec (fun _ => 42) := by
  rintro c _ _ ⟨⟨rfl,rfl⟩,e⟩
  obtain ⟨v,start,live⟩ := enter e
  obtain ⟨w,rep,filled⟩ := loop e 28 0 rfl v live
  obtain ⟨o,ret,post⟩ := finish e filled
  refine ⟨_,o,?_,start.exec (rep.exec ret),post⟩
  rw [Thread.enterFn_of_func lookup]; rfl

theorem contents {c o} (e : Entry c) (post : spec.post c o) :
    (∀ off<232, memLoad o.store (dst c+BitVec.ofNat 64 off) 8=0) ∧ KeptBytes c.mem o.store (writes c) := by
  rw [post.2.2.1]; exact ⟨byteZero e,frame e (by decide)⟩

end ProvableZdr.Llama2c.Musl.Stdio.FileClear
