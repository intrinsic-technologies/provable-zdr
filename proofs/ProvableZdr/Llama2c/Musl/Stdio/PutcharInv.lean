import ProvableZdr.Llama2c.Musl.Stdio.OverflowInv
import ProvableZdr.Llama2c.Musl.Stdio.PutcharOverflow

namespace ProvableZdr.Llama2c.Musl.Stdio.Putchar
open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img

theorem slowBufferPreserves {c o fs s H phase} (post : slowBufferSpec.post c o) (h : SlowBuffer c)
    (geometry : ∀ inner, Tail c inner → Overflow.SetupRoom inner fs ∧
      OutputRetained inner.mem (Overflow.fp inner) fs (Overflow.putWrites inner))
    (inv : StdioInv s (FileHeap.owns H) fs phase c.mem) (room : OutputRoom s c.mem 1) :
    StdioInv s (FileHeap.owns H) fs phase o.store := by
  obtain ⟨_,_,inner,tail,body⟩ := post
  obtain ⟨setup,put⟩ := geometry inner tail
  exact body.preserve (h.core inner tail) setup put (tail.memory ▸ inv) (tail.memory ▸ room)

theorem WritePost.preserve {c first o rs fs s H phase} (post : WritePost c first o rs) (h : SlowWrite c first)
    (geometry : ∀ inner, Tail c inner → Overflow.WriterRoom inner first s fs)
    (inv : StdioInv s (FileHeap.owns H) fs phase c.mem) (room : OutputRoom s c.mem 1) :
    StdioInv s (FileHeap.owns H) fs phase o.store := by
  obtain ⟨_,_,inner,tail,body⟩ := post
  exact body.preserve (h.core inner tail) (geometry inner tail) (tail.memory ▸ inv) (tail.memory ▸ room)

end ProvableZdr.Llama2c.Musl.Stdio.Putchar
