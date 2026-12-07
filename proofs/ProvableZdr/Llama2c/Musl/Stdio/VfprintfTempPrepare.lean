import ProvableZdr.Llama2c.Musl.Stdio.OutputBalance
import ProvableZdr.Llama2c.Musl.Stdio.VfprintfTempSpec
import ProvableZdr.Llama2c.Musl.Stdio.TowriteFields

namespace ProvableZdr.Llama2c.Musl.Stdio.Vfprintf
open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img StackWords

abbrev installWrites (c : Call) : List Range :=
  [(errSlot c,4),(stream c+96,8),(stream c+56,8),(oldBuffer c,8)]++tempTailWrites c

abbrev projectWrites (c : Call) : List Range :=
  [(stream c,4)]++installWrites c++[(stream c+96,8),(stream c+56,8),(stream c+88,8),(stream c+32,16)]

abbrev projected (c : Call) (m : KernelData) := unbuffer c (freshMem .temporary c m)

set_option maxRecDepth 8192 in
theorem installFrame (c : Call) (m : KernelData) : KeptBytes (cleared c m) (freshMem .temporary c m) (installWrites c) := by
  have error := KeptBytes.store (cleared c m) (errSlot c) (oldError c m)
  have prep := (KeptBytes.store (flagsSaved c m) (stream c+96) (80 : Ptr)).trans (KeptBytes.store _ (stream c+56) (0 : Ptr))
  exact ((error.trans prep).trans (KeptBytes.store _ (oldBuffer c) (field (flagsSaved c m) (stream c) 88 64))).trans (tempTail c m)

theorem projectFrame (c : Call) (m : KernelData) : KeptBytes m (projected c m) (projectWrites c) :=
  ((KeptBytes.store m (stream c) (memLoad m (stream c) 32 &&& 0xffffffdf)).trans (installFrame c m)).trans (unbufferFrame _ _)

abbrev stableWords : List (Nat × Nat) := [(24,64),(64,64),(72,64),(80,64),(120,32),(140,32),(144,32),(168,64)]

structure ProjectRoom (c : Call) (m : KernelData) (fs : List OpenFileSlot) : Prop where
  keep : OutputRetained m (stream c) fs (projectWrites c)
  words : ∀ r∈stableWords, ∀ w∈projectWrites c, Apart m (stream c+BitVec.ofNat 64 r.1) (r.2/8) w.1 w.2
  flags : ∀ w∈installWrites c, Apart m (stream c) 4 w.1 w.2

set_option maxRecDepth 8192 in
set_option maxHeartbeats 500000 in
theorem projectRead {c m} (h : FreshRoom .temporary c m) :
    ∀ off∈[8,16], field (projected c m) (stream c) off 64=0 := by
  let p := stream c
  let head := modeLink .temporary c (flagsSaved c m)
  have file := h.mode.file
  have front := (temporaryFrame c (flagsSaved c m)).trans (KeptBytes.store _ (coreSlot c) OutputSite.temporary.modePC)
  have mark := Towrite.markFrame head p
  have f0 := WriteRequest.fileAccessOfSpace file front.space
  have z := Towrite.readZero (WriteRequest.fileAccessOfSpace f0 mark.space)
  have mode := Towrite.frame head p
  have f := WriteRequest.fileAccessOfSpace f0 mode.space
  have end_ := KeptBytes.store (Towrite.win head p) (coreSlot c) OutputSite.temporary.pc
  have final_ := WriteRequest.fileAccessOfSpace f end_.space
  have away := h.mode.apart
  intro off member
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  have hi : off+8≤fileBytes := by rcases member with rfl|rfl <;> decide
  have same : field (freshMem .temporary c m) p off 64=field (Towrite.win head p) p off 64 := by
    apply end_.load (f.readAt off 8 hi (by decide)).1
    intro w hw; obtain rfl := List.mem_singleton.mp hw
    exact Apart.of_space' (mode.space.trans front.space) ((file.apartFrame away off 8 hi (by decide)).symm)
  rcases member with rfl|rfl
  · exact (undoOther final_ 8 64 (by decide) (by decide) (by decide) (by decide) (by decide)).trans (same.trans z.1)
  · exact (undoOther final_ 16 64 (by decide) (by decide) (by decide) (by decide) (by decide)).trans (same.trans z.2)

end ProvableZdr.Llama2c.Musl.Stdio.Vfprintf
