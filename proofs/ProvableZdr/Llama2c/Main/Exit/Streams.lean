import ProvableZdr.Llama2c.Game.Carry
import ProvableZdr.Llama2c.Musl.Stdio.ExitFileWindows
import ProvableZdr.Llama2c.Musl.Stdio.ExitList
import ProvableZdr.Llama2c.ReadCheckpoint.DiagnosticFile

namespace ProvableZdr.Llama2c.Main.Exit

open X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs Spec Spec.Llama2c Composition Composition.Concrete Musl.Stdio

/-- At shutdown musl may flush stdout and seek Llama2c.stdin. Its zero-capacity stderr
buffer is already drained, and neither output stream can have unread bytes. -/
theorem staticWindows {l s H} (inv : Concrete.StdioInv l s H) :
    ExitFile.drained s.external stdin ∧ ExitFile.consumed s.external stdout ∧
      ExitFile.drained s.external stderr ∧ ExitFile.consumed s.external stderr := by
  exact ⟨inv.staticIn.noPendingWrite (by decide) (by decide),
    inv.staticOut.noPendingRead (.inl rfl), (Llama2c.ReadCheckpoint.stderrBounds inv.staticErr).1,
    inv.staticErr.noPendingRead (.inr rfl)⟩

/-- Loading the reached empty head jumps straight from the linked list test
to the first static FILE, at block 5 of the actual __stdio_exit. -/
theorem skipHeapFiles {l s H c m v} (inv : Concrete.StdioInv l s H) (live : Musl.Stdio.Exit.Live c v) (ax : word v 0 = ListAdd.head)
    (read : Readable m ListAdd.head 8)
    (kept : memLoad m 0x4177c0 64 = memLoad s.external 0x4177c0 64)
    (stack : List (Frame KernelData)) :
    ∃ w, StepsLe Img.image 4 (Musl.Stdio.Exit.block 1 Img.Fn.__stdio_exit.b1 v m stack)
      (Musl.Stdio.Exit.block 5 Img.Fn.__stdio_exit.b5 w m stack) ∧ Musl.Stdio.Exit.Live c w := by
  obtain ⟨v', loaded, live', zero⟩ := Musl.Stdio.Exit.head live ax read (kept.trans inv.noFiles) stack
  obtain ⟨w, test, live'', _⟩ := Musl.Stdio.Exit.cursor (m := m) live' zero stack
  simp only [ite_true] at test
  exact ⟨w, loaded.trans (StepsLe.blockAt Musl.Stdio.Exit.lookup test (n := 2) (by decide)), live''⟩

/-- Construct the charge for a stdout retry from the observed sink growth and
the remaining byte count in its write vectors. -/
def stdoutCharge {l s e} (base : KernelState) (sent request : Nat)
    (fd : (pipeArgs e).arg1 = 1)
    (growth : (pipeBytes s l.ports.sink).length = (pipeBytes base l.ports.sink).length + sent)
    (stderrKept : stderrPending s = stderrPending base)
    (remaining : sent + request ≤ stdoutPending base)
    (budget : CutCharge l base) : WriteCharge l s e request :=
  WriteCharge.ofFlush base 0 sent growth (by simpa only [fd, ↓reduceIte] using stderrKept)
    (by simpa only [fd, ↓reduceIte, Nat.add_zero] using remaining)
    (by simpa only [Nat.add_zero, CutCharge] using budget)

end ProvableZdr.Llama2c.Main.Exit
