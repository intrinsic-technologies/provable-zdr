import ProvableZdr.Llama2c.Musl.Stdio.VfprintfFreshRoute

namespace ProvableZdr.Llama2c.Musl.Stdio.Vfprintf
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img StackWords

abbrev unbuffer (c : Call) (m : KernelData) :=
  let p := stream c
  memStore (memStore (memStore (memStore m (p+96) (0 : Ptr)) (p+56) (0 : Ptr))
    (p+88) (memLoad m (oldBuffer c) 64)) (p+32) (0 : BitVec 128)

theorem unbufferFrame (c : Call) (m : KernelData) : KeptBytes m (unbuffer c m)
    [(stream c+96,8),(stream c+56,8),(stream c+88,8),(stream c+32,16)] :=
  (((KeptBytes.store m (stream c+96) (0 : Ptr)).trans (KeptBytes.store _ (stream c+56) (0 : Ptr))).trans
    (KeptBytes.store _ (stream c+88) (memLoad m (oldBuffer c) 64))).trans (KeptBytes.store _ (stream c+32) (0 : BitVec 128))

abbrev flushValue (c : Call) (m : KernelData) (val : BitVec 32) : BitVec 32 :=
  if field m (stream c) 40 64=0 then 0xffffffff else val

theorem flushValueSteps {c m v} (r : Live c v) (bp : word v 5=0) (file : FileAccess m (stream c)) :
    ∃ w, StepsLe image 4 (block 11 Fn.vfprintf.b11 v m) (block 12 Fn.vfprintf.b12 w m) ∧ Live c w ∧ word w 5=0 ∧
      (word w 15).setWidth 32=flushValue c m ((word v 15).setWidth 32) := by
  have ptr : Value.get 64 v[3]=stream c := r.stream
  have rd : Readable m (stream c+40) 8 := file.readAt 40 8 (by decide) (by decide)
  have step : ∃ x, (block 11 Fn.vfprintf.b11 v m).blockStep image=.next
      (if field m (stream c) 40 64=0 then block 23 Fn.vfprintf.b23 x m else block 12 Fn.vfprintf.b12 x m) ∧
      Live c x ∧ word x 5=0 ∧ word x 15=word v 15 := by
    rw [Thread.blockStep_enter lookup,Fn.vfprintf.b11_eval,ptr,ite_eq_left rd]
    simp only [cmpSpec_ZF,beq_iff_eq]
    change ∃ x, Thread.transfer _ _ _ _ (if memLoad m (stream c+40) 64=0 then _ else _)=
      .next (if memLoad m (stream c+40) 64=0 then block 23 Fn.vfprintf.b23 x m else block 12 Fn.vfprintf.b12 x m) ∧ _
    by_cases z : memLoad m (stream c+40) 64=0
    all_goals
      simp only [z,↓reduceIte,Thread.transfer_jump_local,Thread.enter_of_func lookup,Fn.vfprintf.ir,Table.reduceGet?,Option.map_some,Thread.Outcome.ofOption_some]
      exact ⟨_,rfl,⟨r.sp,r.stream,r.r12,r.r13,r.r14,r.ctrl⟩,bp,rfl⟩
  obtain ⟨x,test,l,b,keep⟩ := step
  by_cases zero : field m (stream c) 40 64=0
  · rw [ite_eq_left zero] at test
    have fail : ∃ w, (block 23 Fn.vfprintf.b23 x m).blockStep image=.next (block 12 Fn.vfprintf.b12 w m) ∧
        Live c w ∧ word w 5=0 ∧ (word w 15).setWidth 32=0xffffffff := by
      rw [Thread.blockStep_enter lookup,Fn.vfprintf.b23_eval]
      exact ⟨_,rfl,⟨l.sp,l.stream,l.r12,l.r13,l.r14,l.ctrl⟩,b,rfl⟩
    obtain ⟨w,go,live,lock,value⟩ := fail
    exact ⟨_,(StepsLe.blockAt lookup test (n:=2) (by decide)).trans (StepsLe.blockAt lookup go (n:=2) (by decide)),live,lock,by simpa [flushValue,zero] using value⟩
  · rw [ite_eq_right zero] at test
    exact ⟨_,StepsLe.blockAt lookup test (n:=4) (by decide),l,b,by rw [flushValue,ite_eq_right zero,keep]⟩

set_option maxRecDepth 8192 in
theorem undoTemporary {c m v} (r : Live c v) (bp : word v 5=0) (file : FileAccess m (stream c)) (rd : Readable m (oldBuffer c) 8) :
    ∃ w, (block 12 Fn.vfprintf.b12 v m).blockStep image=.next (block 13 Fn.vfprintf.b13 w (unbuffer c m)) ∧
      Live c w ∧ word w 5=0 ∧ word w 15=word v 15 := by
  have ptr : Value.get 64 v[3]=stream c := r.stream
  have sp : Value.get 64 v[4]=base c := r.sp
  have size : Writable code m (stream c+96) 8 := file.writeAt 96 8 (by decide) (by decide)
  have wb : Writable code m (stream c+56) 8 := file.writeAt 56 8 (by decide) (by decide)
  have buf : Writable code m (stream c+88) 8 := file.writeAt 88 8 (by decide) (by decide)
  have win : Writable code m (stream c+32) 16 := file.writeAt 32 16 (by decide) (by decide)
  change Readable m (base c+24) 8 at rd
  rw [Thread.blockStep_enter lookup,Fn.vfprintf.b12_eval]; dsimp only
  simp only [ptr,sp,image_code,writable_memStore_iff,ite_eq_left rd,ite_eq_left size,ite_eq_left wb,ite_eq_left buf,ite_eq_left win]
  exact ⟨_,rfl,⟨r.sp,r.stream,r.r12,r.r13,r.r14,r.ctrl⟩,bp,rfl⟩

theorem tempReturn {c m v} (r : Live c v) (bp : word v 5=0) (file : FileAccess m (stream c)) (rd : Readable m (oldBuffer c) 8)
    (foot : OutputFooter c (unbuffer c m)) :
    ∃ o, ExecWithin image 28 (block 11 Fn.vfprintf.b11 v m) o ∧ c.Returns o ∧ o.store=restored c (unbuffer c m) ∧
      word o.values 0=(status c (unbuffer c m) (flushValue c m ((word v 15).setWidth 32))).setWidth 64 := by
  obtain ⟨x,start,l,b,val⟩ := flushValueSteps r bp file
  obtain ⟨w,go,live,lock,keep⟩ := undoTemporary l b file rd
  obtain ⟨o,tail_,abi,ret,mem⟩ := stickyReturn live lock foot.file foot.error foot.footer
  exact ⟨o,(start.trans (StepsLe.blockAt lookup go (n:=6) (by decide))).exec tail_,abi,mem,by rw [ret,keep,val]⟩

end ProvableZdr.Llama2c.Musl.Stdio.Vfprintf
