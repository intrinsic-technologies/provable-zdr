import ProvableZdr.Llama2c.Main.Temperature

namespace ProvableZdr.Llama2c.Main.Temperature
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img.Fn.main Musl.Fmt
set_option maxRecDepth 12000

private theorem zeroConvert : ∀ flags : BitVec 6, let mx := (0x1f80 : BitVec 32) ||| flags.setWidth 32
    cvtsd2ssSpec mx 0 0=0 ∧ cvtsd2ssFlags mx 0 0=0 := by decide +kernel

private theorem store {v m} (value : v[23].get 64=0) (mx : MxDefault (v[39].get 32))
    (write : Writable Img.code m (word v 4+4) 4) :
    ∃ w, ScopedLe Img.image parserFns 4 (next v m) (block 11 (b11 Img.place_main) w (memStore m (word v 4+4) (0 : BitVec 32))) ∧
      Keep v w ∧ w[22]=v[22] ∧ w[39].get 32=v[39].get 32 := by
  obtain ⟨flags,eq⟩ := mx
  have masks :=  (zero_product (mx:=v[39].get 32) ⟨flags,eq⟩).1
  have facts := zeroConvert flags
  dsimp only at facts
  rw [←eq] at facts
  have zero : (v[23].get 128).setWidth 64=0 := by
    simpa only [Value.get,BitVec.setWidth_setWidth_of_le _ (by decide : 64≤128)] using value
  have step : ∃ w, (next v m).blockStep Img.image=.next (block 11 (b11 Img.place_main) w (memStore m (word v 4+4) (0 : BitVec 32))) ∧
      Keep v w ∧ w[22]=v[22] ∧ w[39].get 32=v[39].get 32 := by
    unfold word at write
    simp only [next,block,Thread.blockStep_enter lookup]
    rw [b33_eval]; dsimp only
    rw [zero,facts.1,facts.2,Musl.Fmt.mxOr_zero,ite_eq_left masks,image_code,ite_eq_left write]
    simp only [Thread.transfer_jump_local,Thread.enter_of_func lookup,ir,Table.reduceGet?,Option.map_some,Thread.Outcome.ofOption_some]
    refine ⟨_,rfl,⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,?_⟩,rfl,?_⟩
    · rfl
    · rfl
  obtain ⟨w,go,rest⟩ := step
  exact ⟨w,ScopedLe.block lookup go (by decide : max 1 (counts 33).length≤4) (by change "main"∈parserFns; decide),rest⟩

/-- After the real atof call, main narrows its binary64 positive zero and
    stores binary32 positive zero in the temperature slot for the sampler. -/
theorem storedScopedWithFrame {v m} (p : Input v m) (write : Writable Img.code m (word v 4+4) 4) :
    ∃ w n, ScopedLe Img.image parserFns 289 (start v m) (block 11 (b11 Img.place_main) w n) ∧
      memLoad n (word v 4+4) 32=0 ∧ word w 4=word v 4 ∧
      CalleeSavedKept v w ∧ w[39].get 32=v[39].get 32 ∧ w[22]=v[22] ∧
      KeptBytes m n ([(word v 4-8,8),(word v 4-8672,8664),(word v 4+4,4)] : List Range) ∧
      KeptBytes m n [(word v 4-8,8),(word v 4-8672,100),(word v 4-672,664),(word v 4+4,4)] := by
  obtain ⟨o,first,post,dir⟩ := runScopedWithFrame p
  have h := post.1
  have pushed : KeptBytes m (call v m).mem [(word v 4-8,8)] := KeptBytes.store ..
  have sp : (call v m).rsp=word v 4-8 := rfl
  have bottom : (call v m).rsp-8664=word v 4-8672 := by rw [sp]; bv_omega
  have stack : word o.values 4=word v 4 := by rw [h.1.2.1,sp]; exact BitVec.sub_add_cancel ..
  have abi : CalleeSavedKept v o.values := h.1.2.2
  obtain ⟨_,value,_,_,_,same,_,frame⟩ := h
  have mx : o.values[39].get 32=v[39].get 32 := same
  have wr := frame.writable (pushed.writable write)
  obtain ⟨w,last,kept,df,control⟩ := store value (mx ▸ p.controls.mx) (stack ▸ wr)
  rw [stack] at last
  let n := memStore o.store (word v 4+4) (0 : BitVec 32)
  have saved : KeptBytes o.store n [(word v 4+4,4)] := KeptBytes.store ..
  have finalAbi : CalleeSavedKept o.values w := by
    obtain ⟨bx,_,bp,r12,r13,r14,r15,ctrl⟩ := kept
    exact ⟨congrArg (Value.get 64) bx,congrArg (Value.get 64) bp,congrArg (Value.get 64) r12,
      congrArg (Value.get 64) r13,congrArg (Value.get 64) r14,congrArg (Value.get 64) r15,ctrl⟩
  have tight := post.2
  change KeptBytes (call v m).mem o.store [( (call v m).rsp-8664,100),((call v m).rsp-8664+8000,664)] at tight
  rw [bottom,show word v 4-8672+8000=word v 4-672 by bv_omega] at tight
  rw [bottom] at frame
  exact ⟨w,n,first.trans last,memLoad_memStore_kernel Img.code o.store _ (by decide) (by decide) _ wr,
    (congrArg (Value.get 64) kept.2.1).trans stack,abi.trans finalAbi,control.trans mx,df.trans dir,(pushed.trans frame).trans saved,
    (pushed.trans tight).trans saved⟩

theorem storedScoped {v m} (p : Input v m) (write : Writable Img.code m (word v 4+4) 4) :
    ∃ w n, ScopedLe Img.image parserFns 289 (start v m) (block 11 (b11 Img.place_main) w n) ∧
      memLoad n (word v 4+4) 32=0 ∧ word w 4=word v 4 ∧
      CalleeSavedKept v w ∧ w[39].get 32=v[39].get 32 ∧ w[22]=v[22] ∧
      KeptBytes m n ([(word v 4-8,8),(word v 4-8672,8664),(word v 4+4,4)] : List Range) := by
  obtain ⟨w,n,run,zero,sp,abi,mx,df,coarse,_⟩ := storedScopedWithFrame p write
  exact ⟨w,n,run,zero,sp,abi,mx,df,coarse⟩

theorem stored {v m} (p : Input v m) (write : Writable Img.code m (word v 4+4) 4) :
    ∃ w n, StepsLe Img.image 289 (start v m) (block 11 (b11 Img.place_main) w n) ∧
      memLoad n (word v 4+4) 32=0 ∧ word w 4=word v 4 ∧
      CalleeSavedKept v w ∧ w[39].get 32=v[39].get 32 ∧ w[22]=v[22] ∧
      KeptBytes m n ([(word v 4-8,8),(word v 4-8672,8664),(word v 4+4,4)] : List Range) := by
  obtain ⟨w,n,path,rest⟩ := storedScoped p write
  exact ⟨w,n,path.steps,rest⟩

end ProvableZdr.Llama2c.Main.Temperature
