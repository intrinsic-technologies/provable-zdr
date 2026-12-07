import ProvableZdr.Llama2c.Img.Evals226
import ProvableZdr.Llama2c.Img.Evals227
import ProvableZdr.Llama2c.Img.Evals228
import ProvableZdr.Llama2c.Img.Evals229
import ProvableZdr.Llama2c.Musl.Stdio.WriterFrame
import X86Proofs.Refine.Lemma.Norm

namespace ProvableZdr.Llama2c.Musl.Stdio.Fflush
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img StackWords

set_option maxRecDepth 8192 in
theorem lookup : image.func "fflush"=some (Fn.fflush.ir place_fflush) :=
  Image.ofList_func (code:=code) namesNodup (e:=⟨Fn.fflush.fn,place_fflush⟩)
    (i:=entries.findIdx (fun e => e.fn.name=="fflush")) rfl

noncomputable abbrev block (i : Nat) (body : Placement → Body KernelData) (v : Regs) (m : KernelData)
    (s : List (Frame KernelData) := []) : Thread KernelData := ⟨"fflush",i,0,⟨v,body place_fflush,m⟩,s⟩

abbrev Slot := Fin 5
abbrev fp (c : Call) := word c.args 7
def spills (c : Call) : List (Slot × Ptr) := [(1,word c.args 12),(2,word c.args 5),(3,word c.args 3)]
abbrev pushed (c : Call) := save c (spills c) c.mem
abbrev pushFrame (c : Call) := save_kept c (spills c) c.mem
abbrev childSlot (c : Call) := slot c (4 : Slot)

structure Entry (c : Call) : Prop where
  file : FileAccess c.mem (fp c)
  nonnull : fp c≠0
  unlocked : field c.mem (fp c) 140 32= -1
  room : Room 4 c
  apart : ∀ i : Slot, Apart c.mem (slot c i) 8 (fp c) fileBytes

theorem pushedField {c} (h : Entry c) (off bits : Nat) (hi : off+bits/8≤fileBytes) (lo : 0<bits/8) :
    field (pushed c) (fp c) off bits=field c.mem (fp c) off bits := by
  apply (pushFrame c).load (h.file.readAt off _ hi lo).1
  intro w hw; obtain ⟨pair,_,rfl⟩ := List.mem_map.mp hw
  exact (h.file.apartFrame (h.apart pair.1) off _ hi lo).symm

structure Kept (c : Call) (v : Regs) : Prop where
  sp : word v 4=c.rsp-24
  r13 : word v 13=word c.args 13
  r14 : word v 14=word c.args 14
  r15 : word v 15=word c.args 15
  ctrl : savedControls v=savedControls c.args

structure Registers (c : Call) (v : Regs) : Prop extends Kept c v where
  pointer : word v 3=fp c
  unlocked : word v 5=0

/-- The non-null release FILE skips the recursive global fflush branch and
its negative lock word skips the lockfile call. -/
theorem enter {c} (h : Entry c) (s : List (Frame KernelData)) :
    ∃ t w, Thread.enterFn image "fflush" c.args c.mem s=some t ∧ StepsLe image 10 t (block 2 Fn.fflush.b2 w (pushed c) s) ∧ Registers c w := by
  have start : Thread.enterFn image "fflush" c.args c.mem s=some (block 0 Fn.fflush.b0 c.args c.mem s) := by rw [Thread.enterFn_of_func lookup]; rfl
  have first : ∃ v, (block 0 Fn.fflush.b0 c.args c.mem s).blockStep image=.next (block 1 Fn.fflush.b1 v (pushed c) s) ∧
      Kept c v ∧ word v 7=fp c := by
    rw [Thread.blockStep_enter lookup,Fn.fflush.b0_eval]
    dsimp only
    simp only [image_code,writable_memStore_iff]
    erw [ite_eq_left (h.room.write 1 (by decide)),ite_eq_left (h.room.write 2 (by decide)),ite_eq_left (h.room.write 3 (by decide))]
    have ne : Value.get 64 c.args[7]≠0 := h.nonnull
    simp only [BitVec.and_self,Refine.testFlags_ZF,beq_iff_eq,ne,↓reduceIte,Thread.transfer_jump_local,
      Thread.enter_of_func lookup,Fn.fflush.ir,Table.reduceGet?,Option.map_some,Thread.Outcome.ofOption_some]
    exact ⟨_,rfl,⟨rfl,rfl,rfl,rfl,rfl⟩,rfl⟩
  obtain ⟨v,step,regs,ptr⟩ := first
  have lock := (pushedField h 140 32 (by decide) (by decide)).trans h.unlocked
  have rd := (pushFrame c).readable (h.file.readAt 140 4 (by decide) (by decide))
  have next : ∃ w, (block 1 Fn.fflush.b1 v (pushed c) s).blockStep image=.next (block 2 Fn.fflush.b2 w (pushed c) s) ∧ Registers c w := by
    change Value.get 64 v[7]=fp c at ptr
    change memLoad (pushed c) (fp c+140) 32= -1 at lock
    change Readable (pushed c) (fp c+140) 4 at rd
    rw [Thread.blockStep_enter lookup,Fn.fflush.b1_eval,ptr,ite_eq_left rd,lock]
    change ∃ w, Thread.transfer _ _ _ _ (.jump _) = _ ∧ _
    simp only [Thread.transfer_jump_local,Thread.enter_of_func lookup,Fn.fflush.ir,Table.reduceGet?,Option.map_some,Thread.Outcome.ofOption_some]
    exact ⟨_,rfl,⟨⟨regs.sp,regs.r13,regs.r14,regs.r15,regs.ctrl⟩,rfl,rfl⟩⟩
  obtain ⟨w,go,wr⟩ := next
  exact ⟨_,w,start,(StepsLe.blockAt lookup step (by decide : max 1 (Fn.fflush.counts 0).length≤5)).trans
    (StepsLe.blockAt lookup go (by decide : max 1 (Fn.fflush.counts 1).length≤5)),wr⟩

end ProvableZdr.Llama2c.Musl.Stdio.Fflush
