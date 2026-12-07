import ProvableZdr.Llama2c.Musl.Fn.QsortEntry

namespace ProvableZdr.Llama2c.Qsort
open X86 X86.Machine X86Proofs X86Proofs.Lift X86Proofs.CFG X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img StackWords

/-- The return word, all six ABI spills, and the comparator and context
remain live throughout both sorting loops. -/
def fixedSlot (i : Slot) : Prop := i.val ≤ 6 ∨ i.val = 109 ∨ i.val = 110

def slotValue (c : Call) (i : Slot) :=
  readSaved i (initWords c) (memLoad c.mem (slot c i) 64)

def Fixed (c : Call) (m : KernelData) : Prop :=
  ∀ i : Slot, fixedSlot i → Readable m (slot c i) 8 ∧ memLoad m (slot c i) 64 = slotValue c i

theorem Fixed.keep {c m m' W} (fixed : Fixed c m) (written : KeptBytes m m' W)
    (away : ∀ i : Slot, fixedSlot i → ∀ r ∈ W, Apart m (slot c i) 8 r.1 r.2) : Fixed c m' := by
  intro i hi
  obtain ⟨rd, value⟩ := fixed i hi
  exact ⟨written.readable rd, (written.load (n := 64) rd.1 (away i hi)).trans value⟩

theorem initialFixed (c : Call) (s : Stack c) : Fixed c (loopMem c) := by
  have setup := setupFrame c
  have fixed : Fixed c (setupMem c) := by
    intro i _
    refine ⟨setup.readable (s.room.read i), save_load c s.room i _ c.mem rfl ?_⟩
    intro x hx
    simp only [initWords, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> dsimp only <;> decide
  let t := header c
  have table := (initialSizes c s).2
  have store := KeptBytes.store (tableMem t (setupMem c)) (t.sp+24) (t.sp+48)
  apply fixed.keep (table.trans store)
  intro i hi r hr
  simp only [List.singleton_append, List.mem_cons, List.not_mem_nil, or_false] at hr
  have loc := s.slotNat i
  have lo := s.low
  have a : (t.sp+64).toNat=c.rsp.toNat-888+64 := s.localNat (by decide : 64 ≤ 888)
  have b : (t.sp+24).toNat=c.rsp.toNat-888+24 := s.localNat (by decide : 24 ≤ 888)
  apply Apart.of_space' setup.space
  rcases hr with rfl | rfl
  · apply s.injective.apart (s.room.read i).1 s.tableRead.1
    change (slot c i).toNat+8 ≤ (t.sp+64).toNat ∨ (t.sp+64).toNat+176 ≤ (slot c i).toNat
    unfold fixedSlot at hi; omega
  · have lim := s.tableRead.1
    change (t.sp+64).toNat+176 ≤ Memory.userLimit at lim
    apply s.injective.apart (s.room.read i).1 (show (t.sp+24).toNat+8 ≤ Memory.userLimit by omega)
    change (slot c i).toNat+8 ≤ (t.sp+24).toNat ∨ (t.sp+24).toNat+8 ≤ (slot c i).toNat
    unfold fixedSlot at hi; omega

theorem Fixed.ret {c m} (fixed : Fixed c m) : memLoad m (slot c (0 : Slot)) 64 = c.ret :=
  (fixed 0 (Or.inl (by decide))).2.trans (by simp [slotValue,initWords,readSaved,slot,Call.ret])

theorem Fixed.comparator {c m} (fixed : Fixed c m) :
    Readable m ((header c).sp+8) 8 ∧ memLoad m ((header c).sp+8) 64 = 0x40c08c := by
  rw [show (header c).sp+8=slot c (110:Slot) from localSlot c 8 110 (by decide)]
  exact fixed 110 (Or.inr (Or.inr rfl))

theorem Fixed.context {c m} (fixed : Fixed c m) :
    Readable m ((header c).sp+16) 8 ∧ memLoad m ((header c).sp+16) 64 = 0x401560 := by
  rw [show (header c).sp+16=slot c (109:Slot) from localSlot c 16 109 (by decide)]
  exact fixed 109 (Or.inr (Or.inl rfl))

end ProvableZdr.Llama2c.Qsort
