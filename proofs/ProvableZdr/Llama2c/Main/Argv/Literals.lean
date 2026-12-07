import ProvableZdr.Llama2c.Main.Temperature
import ProvableZdr.Mallocng.Launch

namespace ProvableZdr.Llama2c.Main.Argv
open X86 X86Proofs LinuxUser LinuxUserProofs Musl.Fmt

structure Literals (m : KernelData) : Prop where
  jump : ∀ f : Flag, Readable m f.address 8 ∧ memLoad m f.address 64=f.target
  unit : Readable m 0x4137a0 4 ∧ memLoad m 0x4137a0 32=0x3f800000
  bits : Readable m Floatscan.bitsSlot 4
  emin : Readable m Floatscan.eminSlot 4

/-- The release jump table, validation constant and atof's two words are
    all in the loader's read-only segment. -/
theorem literalsAtLaunch {s tid input launch}
    (h : LinuxUserPrelude.LoadedWith Spec.P Img.elfBytes input launch s tid) : Literals s.external := by
  have ro := Mallocng.rodataAtLaunch h
  refine ⟨?_,⟨ro.access _ _ (by decide) (by decide),?_⟩,
    ro.access _ _ (by decide) (by decide),ro.access _ _ (by decide) (by decide)⟩
  · intro f
    refine ⟨ro.access _ _ (by cases f <;> decide) (by cases f <;> decide),?_⟩
    rw [ro.load _ _ (by cases f <;> decide) (by cases f <;> decide)]
    cases f <;> decide +kernel
  · rw [ro.load _ _ (by decide) (by decide)]; decide +kernel

theorem Literals.afterWrites {m n W} (h : Literals m) (inj : AllInjective m) (fr : KeptBytes m n W)
    (above : ∀ r∈W, 0x415de8≤r.1.toNat ∧ r.1.toNat+r.2≤Memory.userLimit) : Literals n := by
  have load {a : BitVec 64} {bits} (rd : Readable m a (bits/8)) (end_ : a.toNat+bits/8≤0x415de8) :
      memLoad n a bits=memLoad m a bits := fr.load_disj inj rd.1 (fun r hr =>
        ⟨(above r hr).2,Or.inl (Nat.le_trans end_ (above r hr).1)⟩)
  exact ⟨fun f => ⟨fr.readable (h.jump f).1,
      (load (bits:=64) (h.jump f).1 (by cases f <;> decide)).trans (h.jump f).2⟩,
    ⟨fr.readable h.unit.1,(load (bits:=32) h.unit.1 (by decide)).trans h.unit.2⟩,
    fr.readable h.bits,fr.readable h.emin⟩

end ProvableZdr.Llama2c.Main.Argv
