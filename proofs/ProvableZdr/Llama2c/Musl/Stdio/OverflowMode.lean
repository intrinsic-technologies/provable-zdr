import ProvableZdr.Llama2c.Musl.Stdio.OverflowEntry

namespace ProvableZdr.Llama2c.Musl.Stdio.Overflow
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img StackWords

abbrev modePC : Ptr := 0x40eed4
abbrev modeLink (c : Call) := memStore (staged c) (childSlot c) modePC
abbrev marked (c : Call) := Towrite.markMode (modeLink c) (fp c)
abbrev opened (c : Call) := Towrite.asWriter (marked c) (fp c)
abbrev setup (c : Call) := if fresh c then opened c else staged c
abbrev modeWrites (c : Call) : List Range := [(childSlot c,8),(fp c+136,4),(fp c+8,16),(fp c+56,8),(fp c+32,16)]

theorem modeFrame (c : Call) : KeptBytes (staged c) (opened c) (modeWrites c) := by
  let k := modeLink c
  let p := fp c
  let mode := memLoad k (p+136) 32
  let a := marked c
  let b := memStore a (p+8) (0 : BitVec 128)
  let d := memStore b (p+56) (memLoad a (p+88) 64)
  exact (((((KeptBytes.store (staged c) (childSlot c) modePC).trans (KeptBytes.store k (p+136) ((mode-1) ||| mode))).trans
    (KeptBytes.store a (p+8) (0 : BitVec 128))).trans (KeptBytes.store b (p+56) (memLoad a (p+88) 64))).trans
    (KeptBytes.store d (p+32) (Towrite.writePair (memLoad a (p+96) 64+memLoad a (p+88) 64) (memLoad a (p+88) 64))))

abbrev setupWrites (c : Call) := entryWrites c++modeWrites c

theorem setupFrame (c : Call) : KeptBytes c.mem (setup c) (setupWrites c) := by
  unfold setup; split
  · exact (stageFrame c).trans (modeFrame c)
  · exact (stageFrame c).trans (KeptBytes.refl _ _)

theorem mode {c v} (h : Entry c) (r : Live c v) (arg : word v 7=fp c)
    (allowed : Towrite.denied (memLoad c.mem (fp c) 32)=false) (s : List (Frame KernelData)) :
    ∃ w, StepsLe image 21 (block 4 Fn.__overflow.b4 v (staged c) s) (block 5 Fn.__overflow.b5 w (opened c) s) ∧
      Live c w ∧ word w 0=0 := by
  have atLink : Value.get 64 v[4]-8=childSlot c := by change word v 4-8=_; rw [r.sp]; unfold childSlot slot; dsimp; bv_omega
  have hwr := (stageFrame c).writable (h.room.write 4 (by decide))
  have transfer : ∃ args, (block 4 Fn.__overflow.b4 v (staged c) s).blockStep image=
      .ofOption (Thread.enterFn image "__towrite" args (modeLink c) (.call "__overflow" 5 (some ⟨64,modePC⟩)::s)) ∧
      word args 4=childSlot c ∧ word args 7=fp c ∧ CalleeSavedKept v args := by
    rw [Thread.blockStep_enter lookup,Fn.__overflow.b4_eval,atLink,image_code,ite_eq_left hwr]
    exact ⟨_,rfl,rfl,arg,CalleeSavedKept.refl _⟩
  obtain ⟨args,call_,stack,ptr,keep⟩ := transfer
  let inner : Call := ⟨args,modeLink c⟩
  have sp : inner.rsp=childSlot c := stack
  have pc : inner.ret=modePC := by change memLoad (modeLink c) inner.rsp 64=_; rw [sp]; exact memLoad_memStore_kernel code _ _ (by decide) (by decide) _ hwr
  have fr := (stageFrame c).trans (KeptBytes.store (staged c) (childSlot c) modePC)
  have pre : Towrite.spec.pre inner args inner.mem := by
    refine ⟨⟨rfl,rfl⟩,⟨sp ▸ fr.readable (h.room.read 4),pc ▸ (by decide : modePC.toNat<Memory.userLimit)⟩,?_,?_⟩
    · rw [ptr]; exact WriteRequest.fileAccessOfSpace h.file fr.space
    · rw [sp,ptr]; exact Apart.of_space' fr.space (h.separate 4)
  obtain ⟨o,post,path⟩ := StepsLe.call Towrite.within (c:=inner) lookup call_ pre
  have abi := post.1
  have tag := abi.1.trans (congrArg (fun p : Ptr => some (⟨64,p⟩ : Value)) pc)
  have accept : Frame.accepts (some ⟨64,modePC⟩) o.tag=true := by rw [tag]; decide
  have entry : Thread.enter image "__overflow" 5 o.values o.store s=some (block 5 Fn.__overflow.b5 o.values o.store s) := by rw [Thread.enter_of_func lookup]; rfl
  have walk := path _ accept entry
  have flags : memLoad inner.mem (fp c) 32=memLoad c.mem (fp c) 32 := by
    apply fr.load (by simpa using (h.file.readAt 0 4 (by decide) (by decide)).1)
    intro w hw; simp only [entryWrites,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hw
    rcases hw with rfl|rfl|rfl
    · simpa using (h.file.apartFrame (h.separate 1) 0 4 (by decide) (by decide)).symm
    · simpa using (h.file.apartFrame h.byteApart 0 4 (by decide) (by decide)).symm
    · simpa using (h.file.apartFrame (h.separate 4) 0 4 (by decide) (by decide)).symm
  have behavior := post.2
  change (if Towrite.denied (memLoad inner.mem (word args 7) 32) then _ else _) at behavior
  rw [ptr,flags,allowed] at behavior
  have ret : o.store=opened c ∧ word o.values 0=0 := behavior
  have k := keep.trans abi.2.2
  rw [ret.1] at walk
  refine ⟨_,walk.mono (by change max 1 (Fn.__overflow.counts 4).length+(19+1)≤21; decide),
    ⟨?_,k.1.trans r.file,k.2.1.trans r.bp,k.2.2.1.trans r.r12,k.2.2.2.1.trans r.r13,k.2.2.2.2.1.trans r.r14,k.2.2.2.2.2.1.trans r.r15,k.2.2.2.2.2.2.trans r.ctrl⟩,ret.2⟩
  rw [abi.2.1,sp]; unfold childSlot slot; dsimp; bv_omega

theorem oriented {c} (h : Entry c) (allowed : Towrite.denied (memLoad c.mem (fp c) 32)=false) (s : List (Frame KernelData)) :
    ∃ t w, Thread.enterFn image "__overflow" c.args c.mem s=some t ∧ StepsLe image 32 t (block 1 Fn.__overflow.b1 w (setup c) s) ∧
      Live c w ∧ word w 0=field (setup c) (fp c) 32 64 := by
  obtain ⟨t,v,start,front,r,arg,ax⟩ := enter h s
  by_cases empty : fresh c
  · rw [ite_eq_left empty] at front
    obtain ⟨w,child,wr,zero⟩ := mode h r arg allowed s
    change Value.get 64 w[0]=0 at zero
    have test : ∃ x, (block 5 Fn.__overflow.b5 w (opened c) s).blockStep image=.next (block 6 Fn.__overflow.b6 x (opened c) s) ∧ Live c x := by
      rw [Thread.blockStep_enter lookup,Fn.__overflow.b5_eval,zero]
      change ∃ x, Thread.transfer _ _ _ _ (.jump _)=_ ∧ _
      simp only [Thread.transfer_jump_local,Thread.enter_of_func lookup,Fn.__overflow.ir,Table.reduceGet?,Option.map_some,Thread.Outcome.ofOption_some]
      exact ⟨_,rfl,⟨wr.sp,wr.file,wr.bp,wr.r12,wr.r13,wr.r14,wr.r15,wr.ctrl⟩⟩
    obtain ⟨x,step,xr⟩ := test
    have file := WriteRequest.fileAccessOfSpace h.file ((stageFrame c).trans (modeFrame c)).space
    have rd := file.readAt 32 8 (by decide) (by decide)
    change Readable (opened c) (fp c+32) 8 at rd
    have ptr : Value.get 64 x[3]=fp c := xr.file
    have load : ∃ y, (block 6 Fn.__overflow.b6 x (opened c) s).blockStep image=.next (block 1 Fn.__overflow.b1 y (opened c) s) ∧
        Live c y ∧ word y 0=field (opened c) (fp c) 32 64 := by
      rw [Thread.blockStep_enter lookup,Fn.__overflow.b6_eval,ptr,ite_eq_left rd]
      simp only [Thread.transfer_jump_local,Thread.enter_of_func lookup,Fn.__overflow.ir,Table.reduceGet?,Option.map_some,Thread.Outcome.ofOption_some]
      exact ⟨_,rfl,⟨xr.sp,xr.file,xr.bp,xr.r12,xr.r13,xr.r14,xr.r15,xr.ctrl⟩,rfl⟩
    obtain ⟨y,last,yr,val⟩ := load
    refine ⟨t,y,start,?_⟩
    simp only [setup,ite_eq_left empty]
    exact ⟨((front.trans child).trans (StepsLe.blockAt lookup step (by decide : max 1 (Fn.__overflow.counts 5).length≤2))).trans
      (StepsLe.blockAt lookup last (by decide : max 1 (Fn.__overflow.counts 6).length≤2)),yr,val⟩
  · rw [ite_eq_right empty] at front
    refine ⟨t,v,start,?_⟩
    simp only [setup,ite_eq_right empty]
    exact ⟨front.mono (by decide),r,ax.trans (h.stagedField 32 64 (by decide) (by decide)).symm⟩

end ProvableZdr.Llama2c.Musl.Stdio.Overflow
