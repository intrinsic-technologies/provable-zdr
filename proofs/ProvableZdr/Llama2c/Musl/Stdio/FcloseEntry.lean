import ProvableZdr.Llama2c.Musl.Stdio.FflushEmpty
import ProvableZdr.Llama2c.Musl.Stdio.CloseCall
import ProvableZdr.Llama2c.Img.Evals225

namespace ProvableZdr.Llama2c.Musl.Stdio.Fclose
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img StackWords

set_option maxRecDepth 8192 in
theorem lookup : image.func "fclose"=some (Fn.fclose.ir place_fclose) :=
  Image.ofList_func (code:=code) namesNodup (e:=⟨Fn.fclose.fn,place_fclose⟩)
    (i:=entries.findIdx (fun e => e.fn.name=="fclose")) rfl

noncomputable abbrev block (i : Nat) (b : Placement → Body KernelData) (v : Regs) (m : KernelData)
    (s : List (Frame KernelData) := []) : Thread KernelData := ⟨"fclose",i,0,⟨v,b place_fclose,m⟩,s⟩

abbrev fp := Fflush.fp
abbrev pushed := Fflush.pushed
abbrev childSlot := Fflush.childSlot
abbrev called (c : Call) (m : KernelData) (pc : Ptr) := memStore m (childSlot c) pc
abbrev frame (b : Nat) (pc : Ptr) : Frame KernelData := .call "fclose" b (some ⟨64,pc⟩)
abbrev flushPC : Ptr := 0x408449
abbrev closePC : Ptr := 0x408451

structure Live (c : Call) (v : Regs) : Prop extends Fflush.Kept c v where
  bx : word v 3=fp c

structure Child (c inner : Call) (m : KernelData) (pc : Ptr) : Prop where
  mem : inner.mem=called c m pc
  sp : inner.rsp=childSlot c
  file : word inner.args 7=fp c
  bx : word inner.args 3=fp c
  r13 : word inner.args 13=word c.args 13
  r14 : word inner.args 14=word c.args 14
  r15 : word inner.args 15=word c.args 15
  ctrl : savedControls inner.args=savedControls c.args

theorem Child.guard {c inner m pc} (h : Child c inner m pc) (wr : Writable code m (childSlot c) 8) :
    inner.ret=pc := by
  unfold Call.ret; rw [h.mem,h.sp]; exact memLoad_memStore_kernel code _ _ (by decide) (by decide) _ wr

theorem Child.live {c inner m pc o} (h : Child c inner m pc) (ret : inner.Returns o) : Live c o.values := by
  refine ⟨⟨?_,ret.2.2.2.2.2.1.trans h.r13,ret.2.2.2.2.2.2.1.trans h.r14,ret.2.2.2.2.2.2.2.1.trans h.r15,
    ret.2.2.2.2.2.2.2.2.trans h.ctrl⟩,ret.2.2.1.trans h.bx⟩
  rw [ret.2.1,h.sp]; unfold childSlot Fflush.childSlot slot; dsimp; bv_omega

theorem enter {c} (h : Fflush.Entry c) (s : List (Frame KernelData)) :
    ∃ t v, Thread.enterFn image "fclose" c.args c.mem s=some t ∧
      StepsLe image 7 t (block 1 Fn.fclose.b1 v (pushed c) s) ∧ Live c v ∧ word v 7=fp c := by
  have start : Thread.enterFn image "fclose" c.args c.mem s=some (block 0 Fn.fclose.b0 c.args c.mem s) := by
    rw [Thread.enterFn_of_func lookup]; rfl
  have lock := (Fflush.pushedField h 140 32 (by decide) (by decide)).trans h.unlocked
  change memLoad (pushed c) (fp c+140) 32= -1 at lock
  have rd : Readable (pushed c) (fp c+140) 4 := (Fflush.pushFrame c).readable (h.file.readAt 140 4 (by decide) (by decide))
  have jump : ∃ v, (block 0 Fn.fclose.b0 c.args c.mem s).blockStep image=.next (block 1 Fn.fclose.b1 v (pushed c) s) ∧
      Live c v ∧ word v 7=fp c := by
    rw [Thread.blockStep_enter lookup,Fn.fclose.b0_eval]
    dsimp only
    simp only [image_code,writable_memStore_iff]
    erw [ite_eq_left (h.room.write 1 (by decide)),ite_eq_left (h.room.write 2 (by decide)),ite_eq_left (h.room.write 3 (by decide)),
      ite_eq_left rd,lock]
    exact ⟨_,rfl,⟨⟨rfl,rfl,rfl,rfl,rfl⟩,rfl⟩,rfl⟩
  obtain ⟨v,jump,post⟩ := jump
  exact ⟨_,v,start,StepsLe.blockAt lookup jump (by decide),post⟩

theorem flush {c v} (h : Fflush.Entry c) (r : Live c v) (di : word v 7=fp c) (s : List (Frame KernelData)) :
    ∃ inner t, Thread.enterFn image "fflush" inner.args inner.mem (frame 2 flushPC::s)=some t ∧
      StepsLe image 1 (block 1 Fn.fclose.b1 v (pushed c) s) t ∧ Child c inner (pushed c) flushPC := by
  have addr : Value.get 64 v[4]-8=childSlot c := by change word v 4-8=_; rw [r.sp]; unfold childSlot Fflush.childSlot slot; dsimp; bv_omega
  have wr := (Fflush.pushFrame c).writable (h.room.write 4 (by decide))
  have jump : ∃ a, (block 1 Fn.fclose.b1 v (pushed c) s).blockStep image=.ofOption (Thread.enterFn image "fflush" a
      (called c (pushed c) flushPC) (frame 2 flushPC::s)) ∧ Child c ⟨a,called c (pushed c) flushPC⟩ (pushed c) flushPC := by
    rw [Thread.blockStep_enter lookup,Fn.fclose.b1_eval,addr,image_code,ite_eq_left wr]
    exact ⟨_,rfl,⟨rfl,rfl,di,r.bx,r.r13,r.r14,r.r15,r.ctrl⟩⟩
  obtain ⟨a,go,child⟩ := jump
  have ent : ∃ t, Thread.enterFn image "fflush" a (called c (pushed c) flushPC) (frame 2 flushPC::s)=some t := by
    rw [Thread.enterFn_of_func Fflush.lookup]; exact ⟨_,rfl⟩
  obtain ⟨t,ent⟩ := ent; rw [ent] at go
  exact ⟨_,t,ent,StepsLe.blockAt lookup go (by decide),child⟩

end ProvableZdr.Llama2c.Musl.Stdio.Fclose
