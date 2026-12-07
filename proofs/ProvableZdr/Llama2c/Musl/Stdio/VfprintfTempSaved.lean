import ProvableZdr.Llama2c.Musl.Stdio.VfprintfTempFrame

namespace ProvableZdr.Llama2c.Musl.Stdio.Vfprintf
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img StackWords

abbrev installed (c : Call) (m : KernelData) :=
  memStore (memStore (flagsSaved c m) (stream c+96) (80 : Ptr)) (stream c+56) (0 : Ptr)

abbrev savedBuffer (c : Call) (m : KernelData) := memStore (installed c m) (oldBuffer c) (field (flagsSaved c m) (stream c) 88 64)

abbrev tempTailWrites (c : Call) : List Range := [(stream c+88,8),(stream c+32,16),(coreSlot c,8)]++Towrite.writes (stream c)++[(coreSlot c,8)]

set_option maxRecDepth 8192 in
theorem tempTail (c : Call) (m : KernelData) : KeptBytes (savedBuffer c m) (freshMem .temporary c m) (tempTailWrites c) := by
  let b := savedBuffer c m
  exact ((((KeptBytes.store b (stream c+88) (scratchBuffer c)).trans (KeptBytes.store _ (stream c+32) (0 : BitVec 128))).trans
    (KeptBytes.store _ (coreSlot c) OutputSite.temporary.modePC)).trans (Towrite.frame _ (stream c))).trans
    (KeptBytes.store _ (coreSlot c) OutputSite.temporary.pc)

structure TempSlots (c : Call) (m : KernelData) : Prop where
  errorRead : Readable m (errSlot c) 4
  bufferRead : Readable m (oldBuffer c) 8
  separate : Apart m (stream c+88) 8 (errSlot c) 4
  bufferTail : ∀ w∈tempTailWrites c, Apart m (oldBuffer c) 8 w.1 w.2
  errorTail : ∀ w∈[(stream c+96,8),(stream c+56,8),(oldBuffer c,8)]++tempTailWrites c, Apart m (errSlot c) 4 w.1 w.2

theorem tempSaved {c m} (room : FreshRoom .temporary c m) (g : TempSlots c m) :
    memLoad (freshMem .temporary c m) (oldBuffer c) 64=field m (stream c) 88 64 ∧
    memLoad (freshMem .temporary c m) (errSlot c) 32=oldError c m := by
  have clear := KeptBytes.store m (stream c) (memLoad m (stream c) 32 &&& 0xffffffdf)
  have flag := KeptBytes.store (cleared c m) (errSlot c) (oldError c m)
  have front := clear.trans flag
  have set_ := (KeptBytes.store (flagsSaved c m) (stream c+96) (80 : Ptr)).trans (KeptBytes.store _ (stream c+56) (0 : Ptr))
  have slot := KeptBytes.store (installed c m) (oldBuffer c) (field (flagsSaved c m) (stream c) 88 64)
  have tail_ := tempTail c m
  constructor
  · apply (tail_.load g.bufferRead.1 ?_).trans
    · have wr := set_.writable (room.mode.old rfl)
      have stored : memLoad (savedBuffer c m) (oldBuffer c) 64=field (flagsSaved c m) (stream c) 88 64 := memLoad_memStore_kernel code _ _ (by decide) (by decide) _ wr
      apply stored.trans
      apply front.load (room.file.readAt 88 8 (by decide) (by decide)).1
      intro w hw; simp only [List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hw
      rcases hw with rfl|rfl
      · simpa using room.file.apartAt 88 8 0 4 (by decide) (by decide) (by decide) (by decide) (.inr (by decide))
      · exact g.separate
    · intro w hw; exact Apart.of_space' (front.trans (set_.trans slot)).space (g.bufferTail w hw)
  · apply (((set_.trans slot).trans tail_).load g.errorRead.1 ?_).trans
    · exact memLoad_memStore_kernel code _ _ (by decide) (by decide) _ (clear.writable room.error)
    · intro w hw; exact Apart.of_space' front.space (g.errorTail w hw)

end ProvableZdr.Llama2c.Musl.Stdio.Vfprintf
