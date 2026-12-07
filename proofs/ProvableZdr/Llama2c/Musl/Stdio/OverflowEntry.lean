import ProvableZdr.Llama2c.Img.Evals425
import ProvableZdr.Llama2c.Img.Evals426
import ProvableZdr.Llama2c.Musl.Stdio.FwritexSetup
import ProvableZdr.Llama2c.Musl.Stdio.FflushEntry

namespace ProvableZdr.Llama2c.Musl.Stdio.Overflow
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img StackWords

set_option maxRecDepth 8192 in
theorem lookup : image.func "__overflow"=some (Fn.__overflow.ir place___overflow) :=
  Image.ofList_func (code:=code) namesNodup (e:=⟨Fn.__overflow.fn,place___overflow⟩)
    (i:=entries.findIdx (fun e => e.fn.name=="__overflow")) rfl

noncomputable abbrev block (i : Nat) (body : Placement → Body KernelData) (v : Regs) (m : KernelData)
    (s : List (Frame KernelData) := []) : Thread KernelData := ⟨"__overflow",i,0,⟨v,body place___overflow,m⟩,s⟩

abbrev Slot := Fin 5
abbrev fp (c : Call) := word c.args 7
abbrev byte (c : Call) := (word c.args 6).setWidth 8
abbrev value (c : Call) : Ptr := (byte c).setWidth 64
abbrev byteSlot (c : Call) := slot c (2 : Slot)+7
abbrev childSlot (c : Call) := slot c (4 : Slot)
abbrev pushed (c : Call) := memStore c.mem (slot c (1 : Slot)) (word c.args 3)
abbrev staged (c : Call) := memStore (pushed c) (byteSlot c) (byte c)
abbrev entryWrites (c : Call) : List Range := [(slot c (1 : Slot),8),(byteSlot c,1)]
theorem stageFrame (c : Call) : KeptBytes c.mem (staged c) (entryWrites c) :=
  (KeptBytes.store c.mem (slot c (1 : Slot)) (word c.args 3)).trans (KeptBytes.store (pushed c) (byteSlot c) (byte c))

structure Entry (c : Call) : Prop where
  file : FileAccess c.mem (fp c)
  room : Room 4 c
  separate : ∀ i : Slot, Apart c.mem (slot c i) 8 (fp c) fileBytes
  ret : c.Returnable

theorem Entry.byteAddr {c} (h : Entry c) : (byteSlot c).toNat=(slot c (2 : Slot)).toNat+7 :=
  toNat_add_ofNat (h.room.read 2).1 (by decide : 7<8)

theorem Entry.byteApart {c} (h : Entry c) : Apart c.mem (byteSlot c) 1 (fp c) fileBytes := by
  apply ((h.separate 2).symm.sub (h.room.read 2).1 _ _).symm <;> rw [h.byteAddr] <;> omega

theorem Entry.slotByte {c} (h : Entry c) (i : Slot) (ne : i≠2) : Apart c.mem (slot c i) 8 (byteSlot c) 1 := by
  apply (h.room.apart i 2 ne).sub (h.room.read 2).1 <;> rw [h.byteAddr] <;> omega

theorem Entry.byteWrite {c} (h : Entry c) : Writable code c.mem (byteSlot c) 1 := by
  apply (h.room.write 2 (by decide)).sub <;> rw [h.byteAddr] <;> omega

theorem Entry.byteRead {c} (h : Entry c) : Readable c.mem (byteSlot c) 1 := by
  apply (h.room.read 2).sub <;> rw [h.byteAddr] <;> omega

theorem Entry.stagedField {c} (h : Entry c) (off bits : Nat) (hi : off+bits/8≤fileBytes) (lo : 0<bits/8) :
    field (staged c) (fp c) off bits=field c.mem (fp c) off bits := by
  apply (stageFrame c).load (h.file.readAt off _ hi lo).1
  intro w hw; simp only [entryWrites,List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl|rfl
  · exact (h.file.apartFrame (h.separate 1) off _ hi lo).symm
  · exact (h.file.apartFrame h.byteApart off _ hi lo).symm

structure Live (c : Call) (v : Regs) : Prop where
  sp : word v 4=c.rsp-24
  file : word v 3=fp c
  bp : word v 5=word c.args 5
  r12 : word v 12=word c.args 12
  r13 : word v 13=word c.args 13
  r14 : word v 14=word c.args 14
  r15 : word v 15=word c.args 15
  ctrl : savedControls v=savedControls c.args

abbrev fresh (c : Call) := field c.mem (fp c) 32 64=0

set_option maxHeartbeats 800000 in
theorem enter {c} (h : Entry c) (s : List (Frame KernelData)) :
    ∃ t w, Thread.enterFn image "__overflow" c.args c.mem s=some t ∧
      StepsLe image 7 t (if fresh c then block 4 Fn.__overflow.b4 w (staged c) s else block 1 Fn.__overflow.b1 w (staged c) s) ∧
      Live c w ∧ word w 7=fp c ∧ word w 0=field c.mem (fp c) 32 64 := by
  have start : Thread.enterFn image "__overflow" c.args c.mem s=some (block 0 Fn.__overflow.b0 c.args c.mem s) := by
    rw [Thread.enterFn_of_func lookup]; rfl
  have atByte : Value.get 64 c.args[4]-9=byteSlot c := by unfold byteSlot slot Call.rsp word; dsimp; bv_omega
  have wr := h.byteWrite
  have loaded : memLoad (memStore c.mem (Value.get 64 c.args[4]-8) (Value.get 64 c.args[3]))
      (Value.get 64 c.args[7]+32) 64=field c.mem (fp c) 32 64 := by
    apply memLoad_memStore_apart_kernel c.mem _ (h.file.readAt 32 8 (by decide) (by decide)).1
    exact (h.file.apartFrame (h.separate 1) 32 8 (by decide) (by decide)).symm
  have step : ∃ w, (block 0 Fn.__overflow.b0 c.args c.mem s).blockStep image=.next
      (if fresh c then block 4 Fn.__overflow.b4 w (staged c) s else block 1 Fn.__overflow.b1 w (staged c) s) ∧
      Live c w ∧ word w 7=fp c ∧ word w 0=field c.mem (fp c) 32 64 := by
    rw [Thread.blockStep_enter lookup,Fn.__overflow.b0_eval]
    dsimp only
    simp only [image_code,writable_memStore_iff,readable_memStore_iff]
    erw [ite_eq_left (h.room.write 1 (by decide)),ite_eq_left (h.file.readAt 32 8 (by decide) (by decide))]
    rw [atByte,ite_eq_left wr,loaded]
    simp only [BitVec.and_self,Refine.testFlags_ZF,beq_iff_eq]
    by_cases zero : fresh c
    all_goals
      first | simp only [ite_eq_left zero] | simp only [ite_eq_right zero]
      simp only [Thread.transfer_jump_local,Thread.enter_of_func lookup,Fn.__overflow.ir,Table.reduceGet?,Option.map_some,Thread.Outcome.ofOption_some]
      refine ⟨?_,?step,?_⟩
      case step => rfl
      exact ⟨⟨by rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl⟩
  obtain ⟨w,go,post⟩ := step
  exact ⟨_,w,start,StepsLe.blockAt lookup go (by decide),post⟩

end ProvableZdr.Llama2c.Musl.Stdio.Overflow
