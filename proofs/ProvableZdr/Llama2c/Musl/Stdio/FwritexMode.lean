import ProvableZdr.Llama2c.Musl.Stdio.FwritexBufferedEntry

namespace ProvableZdr.Llama2c.Musl.Stdio.Fwritex
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img StackWords

abbrev modePC : Ptr := 0x408c7d
abbrev modeLink (c : Call) (m : KernelData) := memStore m (childSlot c) modePC
abbrev marked (c : Call) (m : KernelData) := Towrite.markMode (modeLink c m) (fp c)
abbrev opened (c : Call) (m : KernelData) := Towrite.asWriter (marked c m) (fp c)
abbrev rejected (c : Call) (m : KernelData) := memStore (marked c m) (fp c) (memLoad m (fp c) 32 ||| 32)
abbrev modeMem (c : Call) (m : KernelData) := if Towrite.denied (memLoad m (fp c) 32) then rejected c m else opened c m

structure ModeRoom (c : Call) (m : KernelData) : Prop where
  read : Readable m (childSlot c) 8
  write : Writable code m (childSlot c) 8
  file : FileAccess m (fp c)
  link : Apart m (childSlot c) 8 (fp c) fileBytes

theorem Entry.modeRoom {c} (e : Entry c) : ModeRoom c (pushed c) := by
  have fr := pushFrame c
  exact ⟨fr.readable (e.room.read 6),fr.writable (e.room.write 6 (by decide)),
    WriteRequest.fileAccessOfSpace e.file fr.space,Apart.of_space' fr.space (e.apart 6)⟩

abbrev modeWrites (c : Call) : List Range :=
  [(childSlot c,8),(fp c+136,4),(fp c,4),(fp c+8,16),(fp c+56,8),(fp c+32,16)]

theorem modeFrame (c : Call) (m : KernelData) : KeptBytes m (modeMem c m) (modeWrites c) := by
  have link := KeptBytes.store m (childSlot c) modePC
  let k := modeLink c m
  let p := fp c
  let mode := memLoad k (p+136) 32
  have mark := KeptBytes.store k (p+136) ((mode-1) ||| mode)
  have before := link.trans mark
  let a := marked c m
  let b := memStore a (p+8) (0 : BitVec 128)
  let d := memStore b (p+56) (memLoad a (p+88) 64)
  unfold modeMem
  split
  · exact (before.trans (KeptBytes.store a p (memLoad m p 32 ||| 32))).trans (KeptBytes.refl _ [(p+8,16),(p+56,8),(p+32,16)])
  · have fr := before.trans (KeptBytes.refl a [(p,4)])
    exact (((fr.trans (KeptBytes.store a (p+8) (0 : BitVec 128))).trans (KeptBytes.store b (p+56) (memLoad a (p+88) 64))).trans
      (KeptBytes.store d (p+32) (Towrite.writePair (memLoad a (p+96) 64+memLoad a (p+88) 64) (memLoad a (p+88) 64))))

theorem towrite {c v m} (h : ModeRoom c m) (r : Registers c v) (arg : word v 2=fp c) (s : List (Frame KernelData)) :
    ∃ w, StepsLe image 22 (block 7 Fn.__fwritex.b7 v m s) (block 8 Fn.__fwritex.b8 w (modeMem c m) s) ∧
      Registers c w ∧ word w 0=(if Towrite.denied (memLoad m (fp c) 32) then 0xffffffff else 0) := by
  have atLink : Value.get 64 v[4]-8=childSlot c := by change word v 4-8=_; rw [r.sp]; unfold childSlot slot; dsimp; bv_omega
  have transfer : ∃ args, (block 7 Fn.__fwritex.b7 v m s).blockStep image =
      .ofOption (Thread.enterFn image "__towrite" args (modeLink c m) (.call "__fwritex" 8 (some ⟨64,modePC⟩)::s)) ∧
      word args 4=childSlot c ∧ word args 7=fp c ∧ CalleeSavedKept v args ∧ args[22]=v[22] := by
    rw [Thread.blockStep_enter lookup,Fn.__fwritex.b7_eval,atLink,image_code,ite_eq_left h.write]
    exact ⟨_,rfl,rfl,arg,CalleeSavedKept.refl _,rfl⟩
  obtain ⟨args,call_,stack,ptr,keep,df⟩ := transfer
  let inner : Call := ⟨args,modeLink c m⟩
  have sp : inner.rsp=childSlot c := stack
  have pc : inner.ret=modePC := by change memLoad (modeLink c m) inner.rsp 64=_; rw [sp]; exact memLoad_memStore_kernel code _ _ (by decide) (by decide) _ h.write
  have fr : KeptBytes m inner.mem [(childSlot c,8)] := KeptBytes.store _ _ _
  have pre : Towrite.directionSpec.pre inner args inner.mem := by
    refine ⟨⟨rfl,rfl⟩,⟨sp ▸ fr.readable h.read,pc ▸ (by decide : modePC.toNat<Memory.userLimit)⟩,?_,?_⟩
    · rw [ptr]; exact WriteRequest.fileAccessOfSpace h.file fr.space
    · rw [sp,ptr]; exact Apart.of_space' fr.space h.link
  obtain ⟨o,⟨post,dir⟩,path⟩ := StepsLe.call Towrite.withinDirection (c:=inner) lookup call_ pre
  have abi := post.1
  have tag := abi.1.trans (congrArg (fun p : Ptr => some (⟨64,p⟩ : Value)) pc)
  have accept : Frame.accepts (some ⟨64,modePC⟩) o.tag=true := by rw [tag]; decide
  have entry : Thread.enter image "__fwritex" 8 o.values o.store s=some (block 8 Fn.__fwritex.b8 o.values o.store s) := by rw [Thread.enter_of_func lookup]; rfl
  have walk := path _ accept entry
  have flagEq : memLoad inner.mem (fp c) 32=memLoad m (fp c) 32 := by
    apply fr.load (by simpa using (h.file.readAt 0 4 (by decide) (by decide)).1)
    intro w hw; obtain rfl := List.mem_singleton.mp hw; simpa using (h.file.apartFrame h.link 0 4 (by decide) (by decide)).symm
  have behavior := post.2
  change (if Towrite.denied (memLoad inner.mem (word args 7) 32) then _ else _) at behavior
  rw [ptr,flagEq] at behavior
  have ret : o.store=modeMem c m ∧ word o.values 0=(if Towrite.denied (memLoad m (fp c) 32) then 0xffffffff else 0) := by
    unfold modeMem
    by_cases denied : Towrite.denied (memLoad m (fp c) 32)=true
    all_goals simp only [denied,↓reduceIte] at behavior ⊢; exact behavior
  have kept := keep.trans abi.2.2
  rw [ret.1] at walk
  refine ⟨_,walk.mono (by change max 1 (Fn.__fwritex.counts 7).length+(19+1)≤22; decide),⟨?_,kept.2.2.1.trans r.file,kept.2.1.trans r.source,kept.2.2.2.1.trans r.len,
    dir.trans (df.trans r.df),kept.2.2.2.2.2.1.trans r.high,kept.2.2.2.2.2.2.trans r.ctrl⟩,ret.2⟩
  rw [abi.2.1,sp]; unfold childSlot slot; dsimp; bv_omega

end ProvableZdr.Llama2c.Musl.Stdio.Fwritex
