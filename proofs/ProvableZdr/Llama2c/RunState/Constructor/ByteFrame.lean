import ProvableZdr.Llama2c.MapWeights.ReaderFrame

/-! Range-preservation lemmas shared by the weights and run-state walks. The proofs follow
the byte frames in the mapper's Live and Content modules. They require no malloc game. -/
namespace ProvableZdr.Llama2c.RunState.ByteFrame
open X86 X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.VM Mallocng Musl.Stdio

theorem keptRefl (m : KernelData) (A : List Range) : BytesKept m m A := fun _ _ _ _ => rfl

theorem keptTrans {a b c : KernelData} {A : List Range} (h : BytesKept a b A) (k : BytesKept b c A) :
    BytesKept a c A := fun r hr i hi => (k r hr i hi).trans (h r hr i hi)

theorem keptMono {a b : KernelData} {A B : List Range} (h : BytesKept a b A) (sub : ∀ r ∈ B, r ∈ A) :
    BytesKept a b B := fun r hr => h r (sub r hr)

/-- Stores numerically apart from every protected range keep its bytes. -/
theorem keptApart {m m' : KernelData} {W : List Range} (fr : KeptBytes m m' W) (inj : AllInjective m)
    {R : List Range} (low : ∀ r ∈ R, r.1.toNat + r.2 ≤ Memory.userLimit)
    (wlow : ∀ w ∈ W, w.1.toNat + w.2 ≤ Memory.userLimit)
    (apart : ∀ r ∈ R, ∀ w ∈ W, NumDisjoint r w) : BytesKept m m' R := by
  intro r hr i hi
  have bound := low r hr
  have addr := toNat_add_ofNat bound hi
  apply fr.bytes _ (by rw [addr]; omega)
  intro w hw
  apply inj.apart (by rw [addr]; omega) (wlow w hw)
  have d := apart r hr w hw
  unfold NumDisjoint at d ⊢; dsimp only; rw [addr]; omega

/-- A load inside a kept range is unchanged. -/
theorem keptLoad {m m' : KernelData} {A : List Range} (h : BytesKept m m' A) {b : BitVec 64} {n : Nat}
    (member : (b,n)∈A) {off bits : Nat} (fits : off+bits/8≤n) :
    memLoad m' (b+BitVec.ofNat 64 off) bits=memLoad m (b+BitVec.ofNat 64 off) bits :=
  FileHeap.fieldKept h member fits

theorem withinSelf (x : Range) : Within x x := ⟨Nat.le_refl _,Nat.le_refl _⟩

/-- A byte range inside a kept range is kept. -/
theorem keptCover {m m' : KernelData} {A F : List Range} (h : BytesKept m m' A)
    (low : ∀ a∈A, a.1.toNat+a.2≤Memory.userLimit) (cover : ∀ x∈F, ∃ a∈A, Within x a) : BytesKept m m' F := by
  intro x hx i hi
  obtain ⟨a,ha,lo,up⟩ := cover x hx
  have bound := low a ha
  have e : x.1+BitVec.ofNat 64 i=a.1+BitVec.ofNat 64 (x.1.toNat-a.1.toNat+i) := by
    apply BitVec.eq_of_toNat_eq
    rw [toNat_add_ofNat (n:=x.2) (by omega) hi,toNat_add_ofNat (n:=a.2) bound (by omega)]; omega
  rw [e]; exact h a ha _ (by omega)

end ProvableZdr.Llama2c.RunState.ByteFrame
