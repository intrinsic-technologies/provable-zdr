import ProvableZdr.Llama2c.Musl.Stdio.OutputBalance
import ProvableZdr.Llama2c.Musl.Stdio.StackInv

namespace ProvableZdr.Llama2c.Musl.Stdio
open X86 X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.VM

abbrev OutputRoom (s : Session) (m : KernelData) (n : Nat) : Prop :=
  written s m+pending m stdout+pending m stderr+n≤Spec.Llama2c.outMax

theorem KeptBytes.pending {k m ws p kind} (fr : KeptBytes k m ws) (rep : FileRep k p kind)
    (away : ∀ w∈ws, Apart k p fileBytes w.1 w.2) : pending m p=pending k p := by
  have wordEq (off : Nat) (fit : off+8≤fileBytes) : field m p off 64=field k p off 64 := by
    have low := rep.readable.1
    have addr := toNat_add_ofNat low (show off<fileBytes by omega)
    apply fr.load (by rw [addr]; omega)
    intro w hw
    exact ((away w hw).symm.sub low (by rw [addr]; omega) (by rw [addr]; omega)).symm
  unfold Stdio.pending; rw [wordEq 40 (by decide),wordEq 56 (by decide)]

theorem StackApart.outputRoom {s H files phase k m ws n} (g : StackApart k files ws) (fr : KeptBytes k m ws)
    (inv : StdioInv s (FileHeap.owns H) files phase k) (room : OutputRoom s k n) : OutputRoom s m n := by
  obtain ⟨_,eq⟩ := fr.eq
  have writtenEq : written s m=written s k := by rw [eq]; rfl
  unfold OutputRoom; rw [writtenEq,KeptBytes.pending fr inv.staticOut (g.streams _ (.inr (.inl rfl))),
    KeptBytes.pending fr inv.staticErr (g.streams _ (.inr (.inr (.inl rfl))))]; exact room

theorem OutputRetained.outputRoom {s H fs phase k m ws n j p} (g : OutputRetained k p fs ws)
    (fr : KeptBytes k m ws) (inv : StdioInv s (FileHeap.owns H) fs phase k) (which : p=stdout ∨ p=stderr)
    (delta : pending m p+j≤pending k p+n) (room : OutputRoom s k n) : OutputRoom s m j := by
  obtain ⟨_,eq⟩ := fr.eq
  have writtenEq : written s m=written s k := by rw [eq]; rfl
  unfold OutputRoom at room ⊢; rw [writtenEq]
  rcases which with rfl|rfl
  · rw [KeptBytes.pending fr inv.staticErr (g.other _ (by decide) (by decide))]; omega
  · rw [KeptBytes.pending fr inv.staticOut (g.other _ (by decide) (by decide))]; omega

end ProvableZdr.Llama2c.Musl.Stdio
