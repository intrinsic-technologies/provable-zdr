import ProvableZdr.Llama2c.Musl.Stdio.InvMemory

namespace ProvableZdr.Llama2c.Musl.Stdio
open X86 X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.VM

/-- FILE words observed by the stable representation. The list links have
their own invariant because insertion and removal change them. -/
def repWords : List (Nat × Nat) :=
  [(0,32),(8,64),(16,64),(24,64),(32,64),(40,64),(56,64),(64,64),(72,64),(80,64),
    (88,64),(96,64),(120,32),(140,32),(144,32),(168,64)]

theorem repWordsFit : ∀ x∈repWords, 0<x.2/8 ∧ x.1+x.2/8≤fileBytes := by decide +kernel

/-- A stable FILE survives address-space updates when the represented words
and the permissions of the header and buffer are preserved. -/
theorem FileRep.words {m k p typ} (rep : FileRep m p typ) (rd : Readable k p fileBytes) (wr : Writable Img.code k p fileBytes)
    (br : Readable k (typ.buffer p) typ.capacity) (bw : Writable Img.code k (typ.buffer p) typ.capacity)
    (eq : ∀ off bits, (off,bits)∈repWords → field k p off bits=field m p off bits) : FileRep k p typ := by
  refine ⟨rep.nonnull,rd,wr,(eq 120 32 (by decide)).trans rep.descriptor,(eq 168 64 (by decide)).trans rep.getlnUnused,
    (eq 140 32 (by decide)).trans rep.lock,
    (fun err => (eq 144 32 (by decide)).trans (rep.stderrLbf err)),?_,?_,(eq 88 64 (by decide)).trans rep.buf,(eq 96 64 (by decide)).trans rep.size,
    rep.bufLow,br,bw,?_,?_,?_,?_⟩
  · rw [eq 0 32 (by decide)]; exact rep.flags
  · cases typ <;> simpa only [Callbacks,eq 24 64 (by decide),eq 80 64 (by decide),eq 64 64 (by decide),eq 72 64 (by decide)] using rep.callbacks
  · rw [eq 8 64 (by decide),eq 16 64 (by decide)]; exact rep.readBounds
  · rw [eq 56 64 (by decide),eq 40 64 (by decide),eq 32 64 (by decide)]; exact rep.writeBounds
  · rw [eq 40 64 (by decide),eq 56 64 (by decide)]; exact rep.noPendingWrite
  · rw [eq 8 64 (by decide),eq 16 64 (by decide)]; exact rep.noPendingRead

end ProvableZdr.Llama2c.Musl.Stdio
