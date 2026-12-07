import ProvableZdr.Mallocng.AllocSlot.Prologue
import ProvableZdr.Llama2c.Img.Evals177

/-! The shared return restores the six callee-saved registers and pops the return address. -/

namespace ProvableZdr.Mallocng.AllocSlot

open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs ProvableZdr.Llama2c.Img
open ProvableZdr.Llama2c (Regs word Call KeptBytes Range savedControls ExecWithin)
open ProvableZdr.Llama2c.StackWords

/-- The seven words the epilogue reads. Slot zero contains the caller's return address. -/
structure SavedWords (c : Call) (m : KernelData) : Prop where
  rd : ∀ i : Fin 7, Readable m (slot c i) 8
  val : ∀ i : Fin 7, memLoad m (slot c i) 64 = readSaved i (spills c) (memLoad c.mem (slot c i) 64)

theorem SavedWords.prologue (c : Call) (room : Room 6 c) : SavedWords c (saved c) :=
  ⟨fun i => (save_kept c (spills c) c.mem).readable (room.read i),
   fun i => save_load c room i (spills c) c.mem rfl (fun _ hp => spill_positive hp)⟩

theorem SavedWords.kept {c : Call} {m m' : KernelData} {W : List Range} (h : SavedWords c m)
    (fr : KeptBytes m m' W) (apart : ∀ (i : Fin 7) w, w ∈ W → Apart m (slot c i) 8 w.1 w.2) :
    SavedWords c m' :=
  ⟨fun i => fr.readable (h.rd i), fun i => (fr.load (h.rd i).1 (apart i)).trans (h.val i)⟩

/-- Block 33 restores the entry stack and callee-saved registers, preserves DF and
returns the value already in RAX. -/
theorem slot_return (c : Call) (v : Regs) (m : KernelData) (frame : SavedWords c m)
    (sp : word v 4 = c.rsp - 88) (ret : c.Returnable) (ctl : savedControls v = savedControls c.args) :
    ∃ o, ExecWithin image 12 (blk 33 Fn.alloc_slot.b33 v m []) o ∧ c.Returns o ∧ o.store = m ∧
      word o.values 0 = word v 0 ∧ o.values[22] = v[22] := by
  have addr (i : Fin 7) : Value.get 64 v[4] + BitVec.ofNat 64 (88 - 8 * i.val) = slot c i := by
    change word v 4 + _ = _
    rw [sp, slot]
    have small : 8 * i.val ≤ 88 := by have := i.isLt; omega
    rw [← BitVec.ofNat_sub_ofNat_of_le 88 (8 * i.val) (by omega) small]
    bv_omega
  have rd (i : Fin 7) : Readable m (Value.get 64 v[4] + BitVec.ofNat 64 (88 - 8 * i.val)) 8 := addr i ▸ frame.rd i
  have val (i : Fin 7) : memLoad m (Value.get 64 v[4] + BitVec.ofNat 64 (88 - 8 * i.val)) 64 =
      readSaved i (spills c) (memLoad c.mem (slot c i) 64) := addr i ▸ frame.val i
  have zeroSlot : slot c (0 : Fin 7) = c.rsp := by change c.rsp - 0 = _; simp
  have tag : memLoad m (Value.get 64 v[4] + 88) 64 = c.ret := by
    have value : memLoad m (Value.get 64 v[4] + 88) 64 = memLoad c.mem (slot c (0 : Fin 7)) 64 := val 0
    rw [zeroSlot] at value; exact value
  have low : (memLoad m (Value.get 64 v[4] + 88) 64).toNat < Memory.userLimit := tag ▸ ret.2
  have newsp : Value.get 64 v[4] + 96 = c.rsp + 8 := by change word v 4 + _ = _; rw [sp]; bv_omega
  have done : ∃ o, (blk 33 Fn.alloc_slot.b33 v m []).blockStep image = .done o ∧ c.Returns o ∧
      o.store = m ∧ word o.values 0 = word v 0 ∧ o.values[22] = v[22] := by
    rw [Thread.blockStep_enter func_alloc_slot, Fn.alloc_slot.b33_eval]
    erw [ite_eq_left (rd 6), ite_eq_left (rd 5), ite_eq_left (rd 4), ite_eq_left (rd 3),
      ite_eq_left (rd 2), ite_eq_left (rd 1), ite_eq_left (And.intro (rd 0) low)]
    simp only [Thread.transfer_returned, Thread.ret_nil]
    refine ⟨_, rfl, ⟨?tag, newsp, ?rbx, ?rbp, ?r12, ?r13, ?r14, ?r15, ctl⟩, rfl, rfl, rfl⟩
    case tag =>
      exact congrArg (fun p : BitVec 64 => some (⟨64, p⟩ : Value)) tag
    case rbx => exact val 6
    case rbp => exact val 5
    case r12 => exact val 4
    case r13 => exact val 3
    case r14 => exact val 2
    case r15 => exact val 1
  obtain ⟨o, step, post⟩ := done
  exact ⟨o, ExecWithin.doneAt func_alloc_slot step (by decide), post⟩

end ProvableZdr.Mallocng.AllocSlot
