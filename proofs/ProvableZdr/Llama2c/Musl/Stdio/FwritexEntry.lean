import X86Proofs.Refine.Lemma.Norm
import ProvableZdr.Llama2c.Musl.Stdio.Inv
import ProvableZdr.Llama2c.Img.Evals244
import ProvableZdr.Llama2c.Img.Evals245
import ProvableZdr.Llama2c.Img.Evals246
import ProvableZdr.Llama2c.Musl.Stdio.Towrite
import ProvableZdr.Llama2c.Musl.Fn.StackWords

namespace ProvableZdr.Llama2c.Musl.Stdio.Fwritex
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img StackWords

set_option maxRecDepth 8192 in
theorem lookup : image.func "__fwritex"=some (Fn.__fwritex.ir place___fwritex) :=
  Image.ofList_func (code:=code) namesNodup (e:=⟨Fn.__fwritex.fn,place___fwritex⟩)
    (i:=entries.findIdx (fun e => e.fn.name=="__fwritex")) rfl

noncomputable abbrev block (i : Nat) (body : Placement → Body KernelData) (v : Regs) (m : KernelData)
    (s : List (Frame KernelData) := []) : Thread KernelData := ⟨"__fwritex",i,0,⟨v,body place___fwritex,m⟩,s⟩

abbrev Slot := Fin 7
abbrev fp (c : Call) := word c.args 2
abbrev src (c : Call) := word c.args 7
abbrev count (c : Call) := word c.args 6
abbrev limit (c : Call) := field c.mem (fp c) 32 64
def spills (c : Call) : List (Slot × Ptr) :=
  [(1,word c.args 14),(2,word c.args 13),(3,word c.args 12),(4,word c.args 5),(5,word c.args 3)]
abbrev pushed (c : Call) := save c (spills c) c.mem
abbrev pushFrame (c : Call) := save_kept c (spills c) c.mem

structure Entry (c : Call) : Prop where
  file : FileAccess c.mem (fp c)
  room : Room 6 c
  apart : ∀ i : Slot, Apart c.mem (slot c i) 8 (fp c) fileBytes

theorem pushedField {c} (h : Entry c) (off bits : Nat) (lo : 0<bits/8) (hi : off+bits/8≤fileBytes) :
    field (pushed c) (fp c) off bits=field c.mem (fp c) off bits := by
  apply (pushFrame c).load (h.file.readAt off _ hi lo).1
  intro w hw; obtain ⟨pair,_,rfl⟩ := List.mem_map.mp hw
  exact (h.file.apartFrame (h.apart pair.1) off _ hi lo).symm

structure Registers (c : Call) (v : Regs) : Prop where
  sp : word v 4=c.rsp-40
  file : word v 12=fp c
  source : word v 5=src c
  len : word v 13=count c
  df : v[22]=c.args[22]
  high : word v 15=word c.args 15
  ctrl : savedControls v=savedControls c.args

theorem enter (c : Call) (h : Entry c) (s : List (Frame KernelData)) :
    ∃ t v, Thread.enterFn image "__fwritex" c.args c.mem s=some t ∧
      StepsLe image 12 t (if limit c=0 then block 7 Fn.__fwritex.b7 v (pushed c) s else block 1 Fn.__fwritex.b1 v (pushed c) s) ∧
      Registers c v ∧ (limit c≠0 → word v 0=limit c) ∧ (limit c=0 → word v 2=fp c) := by
  have start : Thread.enterFn image "__fwritex" c.args c.mem s=some (block 0 Fn.__fwritex.b0 c.args c.mem s) := by
    rw [Thread.enterFn_of_func lookup]; rfl
  have rd := (pushFrame c).readable (h.file.readAt 32 8 (by decide) (by decide))
  have val := pushedField h 32 64 (by decide) (by decide)
  change memLoad (pushed c) (fp c+32) 64=limit c at val
  change Readable (pushed c) (fp c+32) 8 at rd
  have path : ∃ v, (block 0 Fn.__fwritex.b0 c.args c.mem s).blockStep image = .next
      (if limit c=0 then block 7 Fn.__fwritex.b7 v (pushed c) s else block 1 Fn.__fwritex.b1 v (pushed c) s) ∧
      Registers c v ∧ (limit c≠0 → word v 0=limit c) ∧ (limit c=0 → word v 2=fp c) := by
    rw [Thread.blockStep_enter lookup,Fn.__fwritex.b0_eval]
    dsimp only
    simp only [image_code,writable_memStore_iff]
    have wr (i : Slot) (nz : i≠0) := h.room.write i nz
    erw [ite_eq_left (wr 1 (by decide)),ite_eq_left (wr 2 (by decide)),ite_eq_left (wr 3 (by decide)),
      ite_eq_left (wr 4 (by decide)),ite_eq_left (wr 5 (by decide))]
    erw [ite_eq_left rd,val]
    by_cases empty : limit c=0
    all_goals
      simp only [BitVec.and_self,Refine.testFlags_ZF,beq_iff_eq,empty,↓reduceIte,Thread.transfer_jump_local,
        Thread.enter_of_func lookup,Fn.__fwritex.ir,Table.reduceGet?,Option.map_some,Thread.Outcome.ofOption_some]
      refine ⟨_,rfl,⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,?_,?_⟩ <;> intro condition <;> first | rfl | contradiction | exact False.elim (condition rfl)
  obtain ⟨v,step,regs,rax,rdx⟩ := path
  exact ⟨_,v,start,StepsLe.blockAt lookup step (by decide : max 1 (Fn.__fwritex.counts 0).length≤12),regs,rax,rdx⟩

end ProvableZdr.Llama2c.Musl.Stdio.Fwritex
