import ProvableZdr.Llama2c.Img.Evals239
import ProvableZdr.Llama2c.Img.Evals240
import ProvableZdr.Llama2c.Img.Evals241
import ProvableZdr.Llama2c.Musl.Stdio.FflushReturn
import ProvableZdr.Llama2c.Musl.Stdio.SeekInv

/-! `__fseeko_unlocked` from its entry to the indirect seek call, for SEEK_END at offset zero
on the read-only checkpoint FILE (`wpos = wbase`, so no flush). -/

namespace ProvableZdr.Llama2c.ReadCheckpoint.Fseek
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img StackWords ProvableZdr.Llama2c.Musl.Stdio

set_option maxRecDepth 8192 in
theorem lookup : image.func "__fseeko_unlocked"=some (Fn.__fseeko_unlocked.ir place___fseeko_unlocked) :=
  Image.ofList_func (code:=code) namesNodup (e:=⟨Fn.__fseeko_unlocked.fn,place___fseeko_unlocked⟩)
    (i:=entries.findIdx (fun e => e.fn.name=="__fseeko_unlocked")) rfl

noncomputable abbrev block (i : Nat) (body : Placement → Body KernelData) (v : Regs) (m : KernelData)
    (s : List (Frame KernelData) := []) : Thread KernelData :=
  ⟨"__fseeko_unlocked",i,0,⟨v,body place___fseeko_unlocked,m⟩,s⟩

abbrev fp (c : Call) := word c.args 7

/-- The registers at block 5. -/
structure Live (c : Call) (v : Regs) : Prop where
  sp : word v 4=c.rsp-24
  file : word v 3=fp c
  whence : (word v 5).setWidth 32=(word c.args 2).setWidth 32
  offset : word v 12=word c.args 6
  r13 : word v 13=word c.args 13
  r14 : word v 14=word c.args 14
  r15 : word v 15=word c.args 15
  ctrl : savedControls v=savedControls c.args

set_option maxHeartbeats 950000 in
theorem enter {c} (h : Fflush.Entry c) (rep : FileRep c.mem (fp c) .checkpoint)
    (wh : (word c.args 2).setWidth 32=2) (s : List (Frame KernelData)) :
    ∃ t w, Thread.enterFn image "__fseeko_unlocked" c.args c.mem s=some t ∧
      StepsLe image 20 t (block 5 Fn.__fseeko_unlocked.b5 w (Fflush.pushed c) s) ∧ Live c w := by
  have start : Thread.enterFn image "__fseeko_unlocked" c.args c.mem s=
      some (block 0 Fn.__fseeko_unlocked.b0 c.args c.mem s) := by
    rw [Thread.enterFn_of_func lookup]; rfl
  have wh' : BitVec.setWidth 32 (Value.get 64 c.args[2])=2 := wh
  have first : ∃ v, (block 0 Fn.__fseeko_unlocked.b0 c.args c.mem s).blockStep image=
      .next (block 1 Fn.__fseeko_unlocked.b1 v (Fflush.pushed c) s) ∧ Fflush.Kept c v ∧
      word v 7=fp c ∧ word v 6=word c.args 6 ∧ word v 2=word c.args 2 := by
    rw [Thread.blockStep_enter lookup,Fn.__fseeko_unlocked.b0_eval]
    dsimp only
    simp only [image_code,writable_memStore_iff]
    erw [ite_eq_left (h.room.write 1 (by decide)),ite_eq_left (h.room.write 2 (by decide)),ite_eq_left (h.room.write 3 (by decide))]
    rw [wh']
    simp only [(by decide : (!((cmpSpec (2 : BitVec 32) 2).CF || (cmpSpec (2 : BitVec 32) 2).ZF)) = false),
      Bool.false_eq_true,↓reduceIte,Thread.transfer_jump_local,Thread.enter_of_func lookup,
      Fn.__fseeko_unlocked.ir,Table.reduceGet?,Option.map_some,Thread.Outcome.ofOption_some]
    exact ⟨_,rfl,⟨rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl⟩
  obtain ⟨v,step0,r,ptr,off,wv⟩ := first
  have wv' : BitVec.setWidth 32 (Value.get 64 v[2])=2 := by change BitVec.setWidth 32 (word v 2)=2; rw [wv]; exact wh
  have second : ∃ u, (block 1 Fn.__fseeko_unlocked.b1 v (Fflush.pushed c) s).blockStep image=
      .next (block 2 Fn.__fseeko_unlocked.b2 u (Fflush.pushed c) s) ∧ Live c u := by
    rw [Thread.blockStep_enter lookup,Fn.__fseeko_unlocked.b1_eval]
    rw [wv']
    simp only [(by decide : (cmpSpec (2 : BitVec 32) 1).ZF = false),
      Bool.false_eq_true,↓reduceIte,Thread.transfer_jump_local,Thread.enter_of_func lookup,
      Fn.__fseeko_unlocked.ir,Table.reduceGet?,Option.map_some,Thread.Outcome.ofOption_some]
    refine ⟨_,rfl,⟨r.sp,ptr,?_,off,r.r13,r.r14,r.r15,r.ctrl⟩⟩
    change BitVec.setWidth 32 (BitVec.setWidth 64 (2 : BitVec 32))=_; rw [wh]; decide
  obtain ⟨u,step1,lu⟩ := second
  have wpos := (Fflush.pushedField h 40 64 (by decide) (by decide)).trans
    ((rep.noPendingWrite (by decide) (by decide)).trans (Fflush.pushedField h 56 64 (by decide) (by decide)).symm)
  have third : ∃ u', (block 2 Fn.__fseeko_unlocked.b2 u (Fflush.pushed c) s).blockStep image=
      .next (block 5 Fn.__fseeko_unlocked.b5 u' (Fflush.pushed c) s) ∧ Live c u' := by
    have file : Value.get 64 u[3]=fp c := lu.file
    have r38 := (Fflush.pushFrame c).readable (h.file.readAt 56 8 (by decide) (by decide))
    have r28 := (Fflush.pushFrame c).readable (h.file.readAt 40 8 (by decide) (by decide))
    have wpos' : memLoad (Fflush.pushed c) (fp c + 40) 64=memLoad (Fflush.pushed c) (fp c + 56) 64 := wpos
    have r38' : Readable (Fflush.pushed c) (fp c + 56) 8 := r38
    have r28' : Readable (Fflush.pushed c) (fp c + 40) 8 := r28
    have z : (cmpSpec (memLoad (Fflush.pushed c) (fp c + 40) 64) (memLoad (Fflush.pushed c) (fp c + 56) 64)).ZF = true := by
      rw [wpos']; simp [cmpSpec, subSpec]
    rw [Thread.blockStep_enter lookup,Fn.__fseeko_unlocked.b2_eval,file,ite_eq_left r38',ite_eq_left r28',z]
    simp only [↓reduceIte,Thread.transfer_jump_local,Thread.enter_of_func lookup,
      Fn.__fseeko_unlocked.ir,Table.reduceGet?,Option.map_some,Thread.Outcome.ofOption_some]
    exact ⟨_,rfl,⟨lu.sp,lu.file,lu.whence,lu.offset,lu.r13,lu.r14,lu.r15,lu.ctrl⟩⟩
  obtain ⟨w,step2,lw⟩ := third
  refine ⟨_,w,start,?_,lw⟩
  exact (StepsLe.blockAt lookup step0 (by decide : max 1 (Fn.__fseeko_unlocked.counts 0).length≤8)).trans
    ((StepsLe.blockAt lookup step1 (by decide : max 1 (Fn.__fseeko_unlocked.counts 1).length≤6)).trans
    (StepsLe.blockAt lookup step2 (by decide : max 1 (Fn.__fseeko_unlocked.counts 2).length≤6)))

end ProvableZdr.Llama2c.ReadCheckpoint.Fseek
