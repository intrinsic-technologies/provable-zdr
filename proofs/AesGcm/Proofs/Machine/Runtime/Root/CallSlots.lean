import AesGcm.Spec.Program
import AesGcm.Proofs.CFG.Refine.Lemma.CallSlots

namespace AesGcm.Proofs.Machine.Runtime

open AesGcm.Spec.Program Prelude X86 X86.Machine _root_.AesGcm.CFG AesGcm.CFG.Refine _root_.X86Proofs

abbrev entryCallSlots : List (BitVec 64 × BitVec 64) :=
  [(0x31001208, 0x30003f00), (0x31001210, 0x30003880), (0x31001228, 0x30003eb0), (0x31001230, 0x30001230)]

theorem root_callSlots_span {m : FrameInfo} (hslots : m.callSlots = entryCallSlots) :
    ∀ a : BitVec 64, FrameInfo.slotsLow m.callSlots ≤ a.toNat →
      a.toNat < FrameInfo.slotsHigh m.callSlots → InProgram a := by
  have hsection : m.CallSlotSpanIn ⟨Extracted.rodataAddress, Extracted.rodataBytes⟩ := by
    simp only [FrameInfo.CallSlotSpanIn, hslots]
    decide +kernel
  exact FrameInfo.callSlotSpan_of_section
    (sections := Extracted.programSections) (by exact List.mem_cons_of_mem _ List.mem_cons_self)
    hsection

end AesGcm.Proofs.Machine.Runtime
