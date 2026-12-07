import ProvableZdr.Llama2c.Main.Startup.Returned

namespace ProvableZdr.Llama2c.Main.Startup
open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM LinuxUserProofs.Musl
open Img.Fn.__libc_start_main

theorem stageFn : Img.image.func "libc_start_main_stage2"=some (Img.Fn.libc_start_main_stage2.ir Img.place_libc_start_main_stage2) :=
  Image.ofList_func (code:=Img.code) Img.namesNodup (e:=⟨Img.Fn.libc_start_main_stage2.fn,Img.place_libc_start_main_stage2⟩)
    (i:=Img.entries.findIdx fun e => e.fn.name=="libc_start_main_stage2") rfl

noncomputable abbrev stageThread (args : Regs) (m : KernelData) : Thread KernelData :=
  ⟨"libc_start_main_stage2",0,0,⟨args,Img.Fn.libc_start_main_stage2.b0 Img.place_libc_start_main_stage2,m⟩,Boot.frames⟩

noncomputable abbrev afterInit (o : Output Value KernelData Reg.count) : Thread KernelData :=
  ⟨"__libc_start_main",1,0,⟨o.values,b1 Img.place___libc_start_main,o.store⟩,Boot.frames⟩

structure StageArgs (s : KernelState) (o : Output Value KernelData Reg.count) (v : Regs) : Prop where
  main : word v 7=Img.link "main"
  argc : word v 6=12
  argv : word v 2=Boot.initialRsp s+8
  rsp : word v 4=Boot.initialRsp s-8
  controls : RegistersPreserved [22,39,48,50,51,53] o.values v

/-- The hardware return and three pops resume the same outer frame, then
    the checked RIP-relative tail jump enters libc_start_main_stage2. -/
theorem dispatch {s c o rs u} (h : Input s c) (done_ : Initialized s c o rs)
    (ret : ReturnThread Img.image (initFrames Boot.frames) o u) :
    ∃ v, StageArgs s o v ∧ u.step Img.image=.next (afterInit o) ∧
      StepsLe Img.image 8 (afterInit o) (stageThread v o.store) := by
  let raw := Boot.initialRsp s
  have next : u.step Img.image=.next (afterInit o) := by
    rw [ret.step,initFrames,Thread.ret_call,done_.tag,ite_eq_left (by simp [Frame.accepts]),
      Thread.enter_of_func libcFn]; rfl
  have stack := h.stack.ofSpace done_.frame.1
  have rd (i : Nat) (hi : i≤16) : Readable o.store (word o.values 4+BitVec.ofNat 64 i) 8 := by
    have pos : raw-65536+BitVec.ofNat 64 (65504+i)=(raw-32)+BitVec.ofNat 64 i := by rw [BitVec.ofNat_add]; bv_omega
    rw [done_.rsp,←pos]; exact stack.readAt _ _ (by omega) (by decide)
  have r0 : Readable o.store (o.values[4].get 64) 8 := by simpa [word] using rd 0 (by decide)
  have r8 := rd 8 (by decide); have r16 := rd 16 (by decide)
  change Readable o.store (o.values[4].get 64+8) 8 at r8
  change Readable o.store (o.values[4].get 64+16) 8 at r16
  have eq : Img.place___libc_start_main.pc code 13+7+(Img.place___libc_start_main.rel32 code 1).signExtend 64=
      Img.place___libc_start_main.sym "libc_start_main_stage2" ∧
      (Img.place___libc_start_main.pc code 13+7+(Img.place___libc_start_main.rel32 code 1).signExtend 64).toNat<Memory.userLimit := by decide +kernel
  have ex : ∃ v : Regs, (afterInit o).blockStep Img.image=.next (stageThread v o.store) ∧
      word v 7=word o.values 12 ∧ word v 6=((word o.values 5).setWidth 32).setWidth 64 ∧
      word v 2=word o.values 3 ∧ word v 4=word o.values 4+24 ∧ RegistersPreserved [22,39,48,50,51,53] o.values v := by
    unfold word
    unfold afterInit stageThread
    rw [Thread.blockStep_enter libcFn,b1_eval,ite_eq_left r0,ite_eq_left r8,ite_eq_left r16,ite_eq_left eq,
      Thread.transfer_jump_fn,Thread.enterFn_of_func stageFn,Thread.enter_of_func stageFn]
    refine ⟨_,rfl,rfl,rfl,rfl,rfl,?_⟩
    intro i hi
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with (e|e|e|e|e|e) <;> subst i <;> rfl
  obtain ⟨v,jump,a,n,p,sp,regs⟩ := ex
  obtain ⟨k,bound,steps⟩ := StepsLe.blockAt libcFn jump (by decide : max 1 (counts 1).length≤8)
  refine ⟨v,⟨a.trans done_.main,by rw [n,done_.argc]; rfl,p.trans done_.argv,?_,regs⟩,next,k,bound,steps⟩
  rw [sp,done_.rsp]; bv_omega

end ProvableZdr.Llama2c.Main.Startup
