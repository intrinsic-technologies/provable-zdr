import ProvableZdr.Llama2c.Img.Evals241
import ProvableZdr.Llama2c.Img.Evals242
import ProvableZdr.Llama2c.Musl.Stdio.FflushReturn

namespace ProvableZdr.Llama2c.ReadCheckpoint.Fseek.Public
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img StackWords ProvableZdr.Llama2c.Musl.Stdio

set_option maxRecDepth 8192 in
theorem lookup : image.func "fseek"=some (Fn.fseek.ir place_fseek) :=
  Image.ofList_func (code:=code) namesNodup (e:=⟨Fn.fseek.fn,place_fseek⟩)
    (i:=entries.findIdx (fun e => e.fn.name=="fseek")) rfl

noncomputable abbrev block (i : Nat) (body : Placement → Body KernelData) (v : Regs) (m : KernelData)
    (s : List (Frame KernelData)) : Thread KernelData := ⟨"fseek",i,0,⟨v,body place_fseek,m⟩,s⟩

/-- The registers after fseek's first block: RSP below the three pushes and the 16-byte frame. -/
structure Front (c : Call) (v : Regs) : Prop where
  sp : word v 4=c.rsp-40
  r13 : word v 13=word c.args 13
  r14 : word v 14=word c.args 14
  r15 : word v 15=word c.args 15
  ctrl : savedControls v=savedControls c.args
  rdx : word v 2=word c.args 2
  rsi : word v 6=word c.args 6

structure Tail (c inner : Call) : Prop where
  memory : inner.mem=Fflush.pushed c
  stack : inner.rsp=c.rsp
  file : word inner.args 7=word c.args 7
  saved : CalleeSavedKept c.args inner.args
  whence : word inner.args 2=word c.args 2
  offset : word inner.args 6=word c.args 6

set_option maxHeartbeats 800000 in
theorem enter {c} (h : Fflush.Entry c) (ret : c.Returnable) (s : List (Frame KernelData)) :
    ∃ t inner, Thread.enterFn image "fseek" c.args c.mem s=some t ∧ Tail c inner ∧
      ∀ u, Thread.enterFn image "__fseeko_unlocked" inner.args inner.mem s=some u → StepsLe image 14 t u := by
  have start : Thread.enterFn image "fseek" c.args c.mem s=some (block 0 Fn.fseek.b0 c.args c.mem s) := by
    rw [Thread.enterFn_of_func lookup]; rfl
  have lock := (Fflush.pushedField h 140 32 (by decide) (by decide)).trans h.unlocked
  have locked : memLoad (memStore (memStore (memStore c.mem (Value.get 64 c.args[4]-8) (Value.get 64 c.args[12]))
      (Value.get 64 c.args[4]-16) (Value.get 64 c.args[5])) (Value.get 64 c.args[4]-24) (Value.get 64 c.args[3]))
      (Value.get 64 c.args[7]+140) 32= -1 := lock
  have first : ∃ w, (block 0 Fn.fseek.b0 c.args c.mem s).blockStep image=.next (block 1 Fn.fseek.b1 w (Fflush.pushed c) s) ∧
      Front c w ∧ word w 7=word c.args 7 := by
    rw [Thread.blockStep_enter lookup,Fn.fseek.b0_eval]
    dsimp only
    simp only [image_code,writable_memStore_iff,readable_memStore_iff]
    erw [ite_eq_left (h.room.write 1 (by decide)),ite_eq_left (h.room.write 2 (by decide)),ite_eq_left (h.room.write 3 (by decide)),
      ite_eq_left (h.file.readAt 140 4 (by decide) (by decide))]
    rw [locked]
    change ∃ w, Thread.transfer _ _ _ _ (.jump _)=_ ∧ _
    simp only [Thread.transfer_jump_local,Thread.enter_of_func lookup,Fn.fseek.ir,Table.reduceGet?,Option.map_some,Thread.Outcome.ofOption_some]
    refine ⟨_,rfl,⟨?_,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl⟩
    rfl
  obtain ⟨v,step,r,ptr⟩ := first
  have e := Fflush.ExitFrame.pushed h ret
  have sp : Value.get 64 v[4]=c.rsp-40 := r.sp
  have a3 : Value.get 64 v[4]+16=StackWords.slot c (3 : Fflush.Slot) := by rw [sp]; unfold StackWords.slot; dsimp; bv_omega
  have a2 : Value.get 64 v[4]+24=StackWords.slot c (2 : Fflush.Slot) := by rw [sp]; unfold StackWords.slot; dsimp; bv_omega
  have a1 : Value.get 64 v[4]+32=StackWords.slot c (1 : Fflush.Slot) := by rw [sp]; unfold StackWords.slot; dsimp; bv_omega
  have a0 : Value.get 64 v[4]+40=c.rsp := by rw [sp]; bv_omega
  have stack : ∃ inner, Tail c inner ∧ (block 1 Fn.fseek.b1 v (Fflush.pushed c) s).blockStep image=
      .ofOption (Thread.enterFn image "__fseeko_unlocked" inner.args inner.mem s) := by
    rw [Thread.blockStep_enter lookup,Fn.fseek.b1_eval,a3,a2,a1,a0]
    simp only [e.read 3 (by decide),e.read 2 (by decide),e.read 1 (by decide),↓reduceIte,Thread.transfer_jump_fn]
    refine ⟨⟨_,Fflush.pushed c⟩,?_,rfl⟩
    refine ⟨rfl,?_,ptr,⟨e.saved 3 (by decide),e.saved 2 (by decide),e.saved 1 (by decide),r.r13,r.r14,r.r15,r.ctrl⟩,r.rdx,r.rsi⟩
    rfl
  obtain ⟨inner,child,go⟩ := stack
  refine ⟨_,inner,start,child,?_⟩
  intro u entered; rw [entered] at go
  exact (StepsLe.blockAt lookup step (by decide : max 1 (Fn.fseek.counts 0).length≤9)).trans
    (StepsLe.blockAt lookup go (by decide : max 1 (Fn.fseek.counts 1).length≤5))

end ProvableZdr.Llama2c.ReadCheckpoint.Fseek.Public
