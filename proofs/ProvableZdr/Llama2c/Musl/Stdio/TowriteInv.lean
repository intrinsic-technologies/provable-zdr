import ProvableZdr.Llama2c.Musl.Stdio.TowriteFields
import ProvableZdr.Llama2c.Musl.Stdio.OutputHeadroom
import ProvableZdr.Llama2c.Musl.Stdio.FwritexSetup

namespace ProvableZdr.Llama2c.Musl.Stdio.Towrite
open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img

theorem preserve {s H fs phase m p n} (inv : StdioInv s (FileHeap.owns H) fs phase m)
    (file : FileAccess m p) (which : p=stdout ∨ p=stderr) (apart : OutputRetained m p fs (writes p))
    (room : OutputRoom s m n) : StdioInv s (FileHeap.owns H) fs phase (win m p) ∧ OutputRoom s (win m p) n := by
  have zero : pending (win m p) p=0 := by
    rcases which with rfl|rfl
    · exact (enabledRep file inv.staticOut).2
    · exact (enabledRep file inv.staticErr).2
  exact ⟨preserveOutputBound (n:=0) inv (frame m p) apart which (fun rep _ => (enabledRep file rep).1) (by rw [zero]; omega)
    inv.budget,apart.outputRoom (frame m p) inv which (by rw [zero]; omega) room⟩

theorem postInvariant {c o s H fs phase n} (post : spec.post c o) (inv : StdioInv s (FileHeap.owns H) fs phase c.mem)
    (file : FileAccess c.mem (word c.args 7)) (which : word c.args 7=stdout ∨ word c.args 7=stderr)
    (apart : OutputRetained c.mem (word c.args 7) fs (writes (word c.args 7))) (room : OutputRoom s c.mem n) :
    StdioInv s (FileHeap.owns H) fs phase o.store ∧ OutputRoom s o.store n := by
  have ok : denied (memLoad c.mem (word c.args 7) 32)=false := by
    rcases which with h|h <;> rw [h]
    · exact Fwritex.outputAllowed inv.staticOut (.inl rfl)
    · exact Fwritex.outputAllowed inv.staticErr (.inr rfl)
  have value := post.2
  simp only [ok,Bool.false_eq_true,↓reduceIte] at value
  rw [value.1]
  exact preserve inv file which apart room

end ProvableZdr.Llama2c.Musl.Stdio.Towrite
