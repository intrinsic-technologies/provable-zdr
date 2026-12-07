import ProvableZdr.Llama2c.Musl.Stdio.TowriteInv
import ProvableZdr.Llama2c.Musl.Stdio.FwritexFitting

namespace ProvableZdr.Llama2c.Musl.Stdio.Fwritex
open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img StackWords

structure SetupRoom (c : Call) (fs : List OpenFileSlot) : Prop where
  stream : fp c=stdout ∨ fp c=stderr
  stack : StackApart c.mem fs (ranges c (spills c)++[(childSlot c,8)])
  mode : OutputRetained c.mem (fp c) fs (Towrite.writes (fp c))

theorem SetupRoom.preserve {c fs s H phase n} (g : SetupRoom c fs) (entry : Entry c)
    (inv : StdioInv s (FileHeap.owns H) fs phase c.mem) (room : OutputRoom s c.mem n) :
    StdioInv s (FileHeap.owns H) fs phase (setup c) ∧ OutputRoom s (setup c) n := by
  have pushedApart := g.stack.restrict (m:=c.mem) rfl (fun w (mem : w∈ranges c (spills c)) => List.mem_append_left _ mem)
  have pushedInv := inv.afterStack (pushFrame c) pushedApart
  by_cases zero : limit c=0
  · have allowed : Towrite.denied (memLoad (pushed c) (fp c) 32)=false := by
      rcases g.stream with eq|eq <;> rw [eq]
      · exact outputAllowed pushedInv.staticOut (.inl rfl)
      · exact outputAllowed pushedInv.staticErr (.inr rfl)
    simp only [setup,ite_eq_left zero,modeMem,allowed,Bool.false_eq_true,↓reduceIte]
    have fr : KeptBytes c.mem (modeLink c (pushed c)) (ranges c (spills c)++[(childSlot c,8)]) :=
      (pushFrame c).trans (KeptBytes.store _ _ _)
    exact Towrite.preserve (inv.afterStack fr g.stack) (WriteRequest.fileAccessOfSpace entry.file fr.space) g.stream
      (g.mode.ofSpace fr.space) (g.stack.outputRoom fr inv room)
  · rw [setup,ite_eq_right zero]
    exact ⟨pushedInv,pushedApart.outputRoom (pushFrame c) inv room⟩

end ProvableZdr.Llama2c.Musl.Stdio.Fwritex
