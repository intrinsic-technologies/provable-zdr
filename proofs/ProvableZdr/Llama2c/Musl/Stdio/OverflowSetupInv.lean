import ProvableZdr.Llama2c.Musl.Stdio.OverflowBuffered
import ProvableZdr.Llama2c.Musl.Stdio.TowriteInv

namespace ProvableZdr.Llama2c.Musl.Stdio.Overflow
open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img StackWords

structure SetupRoom (c : Call) (fs : List OpenFileSlot) : Prop where
  stream : fp c=stdout ∨ fp c=stderr
  stack : StackApart c.mem fs (entryWrites c++[(childSlot c,8)])
  mode : OutputRetained c.mem (fp c) fs (Towrite.writes (fp c))

theorem SetupRoom.preserve {c fs s H phase n} (g : SetupRoom c fs) (entry : Entry c)
    (inv : StdioInv s (FileHeap.owns H) fs phase c.mem) (room : OutputRoom s c.mem n) :
    StdioInv s (FileHeap.owns H) fs phase (setup c) ∧ OutputRoom s (setup c) n := by
  unfold setup
  by_cases yes : fresh c
  · rw [ite_eq_left yes]
    have fr : KeptBytes c.mem (modeLink c) (entryWrites c++[(childSlot c,8)]) := (stageFrame c).trans (KeptBytes.store _ _ _)
    exact Towrite.preserve (inv.afterStack fr g.stack) (WriteRequest.fileAccessOfSpace entry.file fr.space) g.stream
      (g.mode.ofSpace fr.space) (g.stack.outputRoom fr inv room)
  · rw [ite_eq_right yes]
    have g' := g.stack.restrict (m:=c.mem) rfl (fun w (mem : w∈entryWrites c) => List.mem_append_left _ mem)
    exact ⟨inv.afterStack (stageFrame c) g',g'.outputRoom (stageFrame c) inv room⟩

end ProvableZdr.Llama2c.Musl.Stdio.Overflow
