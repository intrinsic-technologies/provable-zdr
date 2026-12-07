import ProvableZdr.Llama2c.Musl.Stdio.FwritexCopyInv
import ProvableZdr.Llama2c.Musl.Stdio.FwritexDirect
import ProvableZdr.Llama2c.Musl.Stdio.WriterHeadroom

namespace ProvableZdr.Llama2c.Musl.Stdio.Fwritex
open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img StackWords

theorem FittingPost.preserve {c o fs s H phase} (post : FittingPost c o) (h : FittingRoom c) (g : SetupRoom c fs)
    (writes : OutputRetained c.mem (fp c) fs (copyTailWrites c (currentPos c) (Fwritex.count c)))
    (inv : StdioInv s (FileHeap.owns H) fs phase c.mem) (room : OutputRoom s c.mem (Fwritex.count c).toNat) :
    StdioInv s (FileHeap.owns H) fs phase o.store := by
  obtain ⟨state,cap⟩ := g.preserve h.entry inv room
  have view := (setupFrame c).space
  exact post.copy.preserve (WriteRequest.fileAccessOfSpace h.entry.file view) (Apart.of_space' view (h.entry.apart 6))
    (Apart.of_space' view h.buffer) g.stream h.fits (writes.ofSpace view) state cap

theorem DirectPost.preserve {c first o rs fs s H phase} (post : DirectPost c first o rs) (h : DirectReady c first) (g : SetupRoom c fs)
    (writer : ∀ a, TailChild c (WriterCase.caller first a) (setup c) → WriterCase.ready first a → WriterCase.Persistent first a s fs)
    (inv : StdioInv s (FileHeap.owns H) fs phase c.mem) (room : OutputRoom s c.mem (Fwritex.count c).toNat) :
    StdioInv s (FileHeap.owns H) fs phase o.store := by
  obtain ⟨_,_,_,a,tail,ready,body⟩ := post
  obtain ⟨state,cap⟩ := g.preserve h.entry inv room
  apply WriterCase.preserve ready body (writer a tail ready) (tail.memory ▸ state)
  rw [tail.memory,tail.count]; exact cap

theorem requestFits {k p kind n} (rep : FileRep k p kind) (fits : n≤(field k p 32 64-field k p 40 64).toNat) : n≤kind.capacity := by
  rcases rep.writeBounds with ⟨_,pos,last⟩|⟨lo,base,pos,last⟩
  · rw [pos,last,BitVec.sub_self] at fits
    exact Nat.le_trans (show n≤0 from fits) (Nat.zero_le _)
  · rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr pos)] at fits; omega

end ProvableZdr.Llama2c.Musl.Stdio.Fwritex
