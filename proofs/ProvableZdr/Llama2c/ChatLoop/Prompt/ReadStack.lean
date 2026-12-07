import ProvableZdr.Llama2c.ChatLoop.Prompt.PipeGuide
import ProvableZdr.Llama2c.ChatLoop.Prompt.StickyLayout

namespace ProvableZdr.Llama2c.ChatLoop.Guide
open X86 X86Proofs LinuxUser LinuxUserProofs Musl.Stdio

/-- All six spills in the fgets admission use subranges of the same
    128-byte physical stack region. Separation from that region suffices
    both for the FILE and for each live byte between its cursors. -/
theorem readStack {site v} {s : KernelState}
    (frame : ∀ c, ReadArgs site v s.external c →
      AllInjective c.mem ∧ FgetsSticky.Room c ∧ Apart c.mem stdin fileBytes (FgetsSticky.scratch c) 128 ∧
      ∀ i, (field c.mem stdin 8 64).toNat+i < (field c.mem stdin 16 64).toNat →
        Apart c.mem (field c.mem stdin 8 64 + BitVec.ofNat 64 i) 1 (FgetsSticky.scratch c) 128) :
    ∀ c, ReadArgs site v s.external c →
      AllInjective c.mem ∧ StackWords.Room 10 c ∧
      (∀ i : Fgets.Slot, Apart c.mem (StackWords.slot c i) 8 stdin fileBytes) ∧
      (∀ i, (field c.mem stdin 8 64).toNat+i < (field c.mem stdin 16 64).toNat →
        ∀ w ∈ StackWords.ranges c (Fgets.spills c),
          Apart c.mem (field c.mem stdin 8 64 + BitVec.ofNat 64 i) 1 w.1 w.2) := by
  intro c args
  obtain ⟨inj,room,file,buffer⟩ := frame c args
  refine ⟨inj,room.words,fun i => (room.slotApart file i).symm,?_⟩
  intro i hi w member
  obtain ⟨⟨j,_⟩,_,rfl⟩ := List.mem_map.mp member
  exact room.slotApart (buffer i hi) j

end ProvableZdr.Llama2c.ChatLoop.Guide
