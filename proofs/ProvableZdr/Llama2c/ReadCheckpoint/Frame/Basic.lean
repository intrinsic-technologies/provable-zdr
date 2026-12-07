import ProvableZdr.Llama2c.Basic.Common
import LinuxUserProofs.Musl.WrapperCompose

/-!
# Caller frames across a call

`Survives m m' W` is the frame clause a caller needs of a callee whose entry store is `m` and
whose return store is `m'`: every mapped byte apart from the callee's writes `W` keeps its
mapping and its value. Unlike `KeptBytes`, the address
space may change (an allocator's `brk`, the checkpoint `mmap`) and the rest of the kernel state is
not constrained.

`Window m lo len` is an injectively mapped, readable stack window. Inside it, numeric disjointness
gives the physical `Apart` that `Survives` asks for.
-/

namespace ProvableZdr.Llama2c.Basic.Frame
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM

/-- The frame clause: mapped bytes apart from `W` keep their mapping and their value. -/
structure Survives (m m' : KernelData) (W : List Range) : Prop where
  mapping : ∀ a : BitVec 64, a.toNat < Memory.userLimit → (Memory.space m).mappingAt? a.toNat ≠ none →
    (∀ w ∈ W, Apart m a 1 w.1 w.2) → (Memory.space m').mappingAt? a.toNat = (Memory.space m).mappingAt? a.toNat
  bytes : ∀ a : BitVec 64, a.toNat < Memory.userLimit → (Memory.space m).mappingAt? a.toNat ≠ none →
    (∀ w ∈ W, Apart m a 1 w.1 w.2) → memByte m' a = memByte m a

/-- Every byte of `[a, a + n)` is mapped in `m`. -/
def Mapped (m : KernelData) (a : BitVec 64) (n : Nat) : Prop :=
  a.toNat + n ≤ Memory.userLimit ∧ ∀ i < n, (Memory.space m).mappingAt? (a.toNat + i) ≠ none

theorem Mapped.of_accessible {m : KernelData} {access} {a : BitVec 64} {n : Nat} (lo : a.toNat + n ≤ Memory.userLimit)
    (h : Accessible access m a n) : Mapped m a n :=
  ⟨lo, fun i hi => by obtain ⟨mp, found, _⟩ := h i hi; rw [found]; simp⟩

theorem Mapped.of_readable {m : KernelData} {a : BitVec 64} {n : Nat} (h : Readable m a n) : Mapped m a n :=
  .of_accessible h.1 h.2

theorem Mapped.of_writable {code : UserProcess.CodeMap} {m : KernelData} {a : BitVec 64} {n : Nat}
    (h : Writable code m a n) : Mapped m a n :=
  .of_accessible h.1 h.2.1

/-- Apartness of two mapped ranges carries over to a store that keeps their bytes' locations. -/
theorem Apart.of_locations {m m' : KernelData}
    (hloc : ∀ x, (Memory.space m).mappingAt? x ≠ none → Memory.location (Memory.space m') x = Memory.location (Memory.space m) x)
    {a b : BitVec 64} {n k : Nat} (ra : Mapped m a n) (rb : Mapped m b k) (ab : Apart m a n b k) : Apart m' a n b k := by
  intro i hi j hj cell left right
  have ea : (a + BitVec.ofNat 64 i).toNat = a.toNat + i := toNat_add_ofNat ra.1 hi
  have eb : (b + BitVec.ofNat 64 j).toNat = b.toNat + j := toNat_add_ofNat rb.1 hj
  rw [ea, hloc _ (ra.2 i hi), ← ea] at left
  rw [eb, hloc _ (rb.2 j hj), ← eb] at right
  exact ab i hi j hj cell left right

namespace Survives

variable {m m₀ m₁ m₂ m' : KernelData} {W W' : List Range}

theorem refl (m : KernelData) (W : List Range) : Survives m m W :=
  ⟨fun _ _ _ _ => rfl, fun _ _ _ _ => rfl⟩

theorem ofKeptBytes (h : KeptBytes m m' W) : Survives m m' W :=
  ⟨fun _ _ _ _ => by rw [h.space], fun a lo _ hap => h.bytes a lo hap⟩

theorem memByte_congr {m₁ m₂ : KernelData} (hs : m₂.currentSpace? = m₁.currentSpace?) (hb : m₂.backing = m₁.backing)
    (a : BitVec 64) : memByte m₂ a = memByte m₁ a := by
  have := Musl.memLoad_of_memory hs hb a 8
  simp [memLoad] at this
  exact UInt8.toBitVec_inj.mp this

/-- Same selected space and backing as a store that survives. -/
theorem congr (h : Survives m m₁ W) (hs : m'.currentSpace? = m₁.currentSpace?) (hb : m'.backing = m₁.backing) :
    Survives m m' W := by
  have sp : Memory.space m' = Memory.space m₁ := by unfold Memory.space; rw [hs]
  exact ⟨fun a lo mapped hap => by rw [sp]; exact h.mapping a lo mapped hap,
    fun a lo mapped hap => (memByte_congr hs hb a).trans (h.bytes a lo mapped hap)⟩

theorem mono (h : Survives m m' W) (sub : ∀ w ∈ W, w ∈ W') : Survives m m' W' :=
  ⟨fun a lo mapped hap => h.mapping a lo mapped (fun w hw => hap w (sub w hw)),
    fun a lo mapped hap => h.bytes a lo mapped (fun w hw => hap w (sub w hw))⟩

/-- Every write lies inside a range of `W'` (numerically). -/
def Covers (W W' : List Range) : Prop :=
  ∀ w ∈ W, ∃ w' ∈ W', w'.1.toNat ≤ w.1.toNat ∧ w.1.toNat + w.2 ≤ w'.1.toNat + w'.2 ∧ w'.1.toNat + w'.2 ≤ Memory.userLimit

theorem widen (h : Survives m m' W) (cov : Covers W W') : Survives m m' W' := by
  have sub {a : BitVec 64} {n : Nat} (hap : ∀ w ∈ W', Apart m a n w.1 w.2) : ∀ w ∈ W, Apart m a n w.1 w.2 := by
    intro w hw
    obtain ⟨w', hw', h1, h2, h3⟩ := cov w hw
    exact (hap w' hw').sub h3 h1 h2
  exact ⟨fun a lo mapped hap => h.mapping a lo mapped (sub hap), fun a lo mapped hap => h.bytes a lo mapped (sub hap)⟩

/-- Composition through an intermediate store in the same address space. -/
theorem trans (h₁ : Survives m₀ m₁ W) (hs : Memory.space m₁ = Memory.space m₀) (h₂ : Survives m₁ m₂ W') :
    Survives m₀ m₂ (W ++ W') := by
  refine ⟨fun a lo mapped hap => ?_, fun a lo mapped hap => ?_⟩
  · rw [h₂.mapping a lo (by rw [hs]; exact mapped) (fun w hw => Apart.of_space hs (hap w (List.mem_append_right _ hw))), hs]
  · rw [h₂.bytes a lo (by rw [hs]; exact mapped) (fun w hw => Apart.of_space hs (hap w (List.mem_append_right _ hw))),
      h₁.bytes a lo mapped (fun w hw => hap w (List.mem_append_left _ hw))]

theorem byte_apart {a : BitVec 64} {n i : Nat} {w : Range} (hi : i < n) (h : Apart m a n w.1 w.2) :
    Apart m (a + BitVec.ofNat 64 i) 1 w.1 w.2 := by
  intro i' hi' j hj cell left
  have : i' = 0 := by omega
  subst this
  exact h i hi j hj cell (by simpa using left)

/-- The mapping of each byte of a range apart from `W`. -/
theorem mappingAt (h : Survives m m' W) {a : BitVec 64} {n : Nat} (lo : a.toNat + n ≤ Memory.userLimit)
    (hap : ∀ w ∈ W, Apart m a n w.1 w.2) {i : Nat} (hi : i < n) (mapped : (Memory.space m).mappingAt? (a.toNat + i) ≠ none) :
    (Memory.space m').mappingAt? (a.toNat + i) = (Memory.space m).mappingAt? (a.toNat + i) := by
  have e : (a + BitVec.ofNat 64 i).toNat = a.toNat + i := toNat_add_ofNat lo hi
  have := h.mapping (a + BitVec.ofNat 64 i) (by rw [e]; unfold Memory.userLimit at *; omega) (by rw [e]; exact mapped)
    (fun w hw => byte_apart hi (hap w hw))
  rwa [e] at this

/-- Loads of mapped ranges apart from `W`. -/
theorem load (h : Survives m m' W) {a : BitVec 64} {n : Nat} (ma : Mapped m a (n / 8))
    (hap : ∀ w ∈ W, Apart m a (n / 8) w.1 w.2) : memLoad m' a n = memLoad m a n := by
  apply memLoad_congr
  intro i hi
  have e : (a + BitVec.ofNat 64 i).toNat = a.toNat + i := toNat_add_ofNat ma.1 hi
  exact h.bytes _ (by rw [e]; have := ma.1; unfold Memory.userLimit at *; omega) (by rw [e]; exact ma.2 i hi)
    (fun w hw => byte_apart hi (hap w hw))

theorem accessible (h : Survives m m' W) {access} {a : BitVec 64} {n : Nat} (lo : a.toNat + n ≤ Memory.userLimit)
    (acc : Accessible access m a n) (hap : ∀ w ∈ W, Apart m a n w.1 w.2) : Accessible access m' a n := by
  intro i hi
  obtain ⟨mp, found, ok⟩ := acc i hi
  exact ⟨mp, by rw [h.mappingAt lo hap hi (by rw [found]; simp), found], ok⟩

theorem readable (h : Survives m m' W) {a : BitVec 64} {n : Nat} (rd : Readable m a n)
    (hap : ∀ w ∈ W, Apart m a n w.1 w.2) : Readable m' a n :=
  ⟨rd.1, h.accessible rd.1 rd.2 hap⟩

theorem location (h : Survives m m' W) {a : BitVec 64} {n : Nat} (lo : a.toNat + n ≤ Memory.userLimit)
    (hap : ∀ w ∈ W, Apart m a n w.1 w.2) {i : Nat} (hi : i < n) (mapped : (Memory.space m).mappingAt? (a.toNat + i) ≠ none) :
    Memory.location (Memory.space m') (a.toNat + i) = Memory.location (Memory.space m) (a.toNat + i) := by
  unfold Memory.location AddressSpace.resolve; rw [h.mappingAt lo hap hi mapped]

/-- Apartness of two readable ranges, each apart from `W`, carries over. -/
theorem apart (h : Survives m m' W) {a b : BitVec 64} {n k : Nat} (ra : Readable m a n) (rb : Readable m b k)
    (ha : ∀ w ∈ W, Apart m a n w.1 w.2) (hb : ∀ w ∈ W, Apart m b k w.1 w.2) (ab : Apart m a n b k) :
    Apart m' a n b k := by
  intro i hi j hj cell left right
  have ea : (a + BitVec.ofNat 64 i).toNat = a.toNat + i := toNat_add_ofNat ra.1 hi
  have eb : (b + BitVec.ofNat 64 j).toNat = b.toNat + j := toNat_add_ofNat rb.1 hj
  have ma : (Memory.space m).mappingAt? (a.toNat + i) ≠ none := by
    obtain ⟨mp, found, _⟩ := ra.2 i hi; rw [found]; simp
  have mb : (Memory.space m).mappingAt? (b.toNat + j) ≠ none := by
    obtain ⟨mp, found, _⟩ := rb.2 j hj; rw [found]; simp
  rw [ea, h.location ra.1 ha hi ma, ← ea] at left
  rw [eb, h.location rb.1 hb hj mb, ← eb] at right
  exact ab i hi j hj cell left right

/-- Writability carries over when every code byte keeps its location. -/
theorem writable (h : Survives m m' W) {code : UserProcess.CodeMap} {a : BitVec 64} {n : Nat} (wr : Writable code m a n)
    (hap : ∀ w ∈ W, Apart m a n w.1 w.2)
    (hcode : ∀ x ∈ code, Memory.location (Memory.space m') x.1.toNat = Memory.location (Memory.space m) x.1.toNat) :
    Writable code m' a n := by
  refine ⟨wr.1, h.accessible wr.1 wr.2.1 hap, fun x hx => ?_⟩
  intro i hi j hj cell left right
  have hi0 : i = 0 := by omega
  subst hi0
  have eb : (a + BitVec.ofNat 64 j).toNat = a.toNat + j := toNat_add_ofNat wr.1 hj
  have mb : (Memory.space m).mappingAt? (a.toNat + j) ≠ none := by
    obtain ⟨mp, found, _⟩ := wr.2.1 j hj; rw [found]; simp
  simp only [BitVec.add_zero] at left
  rw [hcode x hx] at left
  rw [eb, h.location wr.1 hap hj mb, ← eb] at right
  exact wr.2.2 x hx 0 (by omega) j hj cell (by simpa using left) right

end Survives

/-! ## Stack windows -/

/-- An injectively mapped, readable window `[lo, lo + len)`. -/
structure Window (m : KernelData) (lo : BitVec 64) (len : Nat) : Prop where
  readable : Readable m lo len
  injective : Injective m (fun x => lo.toNat ≤ x ∧ x < lo.toNat + len)

/-- `[a, a + n)` lies in the window. -/
def Inside (lo : BitVec 64) (len : Nat) (a : BitVec 64) (n : Nat) : Prop :=
  lo.toNat ≤ a.toNat ∧ a.toNat + n ≤ lo.toNat + len

namespace Window

variable {m m' : KernelData} {lo : BitVec 64} {len : Nat}

theorem low (h : Window m lo len) : lo.toNat + len ≤ Memory.userLimit := h.readable.1

theorem apart (h : Window m lo len) {a b : BitVec 64} {n k : Nat} (ha : Inside lo len a n) (hb : Inside lo len b k)
    (dis : a.toNat + n ≤ b.toNat ∨ b.toNat + k ≤ a.toNat) : Apart m a n b k := by
  have := h.low
  exact h.injective.apart (by unfold Inside at ha; omega) (by unfold Inside at hb; omega)
    (fun i hi => by unfold Inside at ha; omega) (fun j hj => by unfold Inside at hb; omega) dis

theorem readable_of (h : Window m lo len) {a : BitVec 64} {n : Nat} (ha : Inside lo len a n) : Readable m a n := by
  have lo' := h.low
  refine ⟨by unfold Inside at ha; omega, fun i hi => ?_⟩
  have e1 : (a + BitVec.ofNat 64 i).toNat = a.toNat + i := toNat_add_ofNat (n := n) (by unfold Inside at ha; omega) hi
  obtain ⟨mp, found, ok⟩ := h.readable.2 (a.toNat + i - lo.toNat) (by unfold Inside at ha; omega)
  refine ⟨mp, ?_, ok⟩
  rwa [show lo.toNat + (a.toNat + i - lo.toNat) = a.toNat + i by unfold Inside at ha; omega] at found

/-- A window whose bytes are apart from a callee's writes survives the call. -/
theorem survives (h : Window m lo len) {W : List Range} (s : Survives m m' W)
    (hap : ∀ w ∈ W, Apart m lo len w.1 w.2) : Window m' lo len := by
  refine ⟨s.readable h.readable hap, fun x y hx hy ne cell left right => ?_⟩
  have lo' := h.low
  have mapped (z : Nat) (hz : lo.toNat ≤ z ∧ z < lo.toNat + len) : (Memory.space m).mappingAt? z ≠ none := by
    obtain ⟨mp, found, _⟩ := h.readable.2 (z - lo.toNat) (by omega)
    rw [show lo.toNat + (z - lo.toNat) = z by omega] at found; rw [found]; simp
  have loc (z : Nat) (hz : lo.toNat ≤ z ∧ z < lo.toNat + len) :
      Memory.location (Memory.space m') z = Memory.location (Memory.space m) z := by
    have := s.location h.readable.1 hap (i := z - lo.toNat) (by omega)
      (by rw [show lo.toNat + (z - lo.toNat) = z by omega]; exact mapped z hz)
    rwa [show lo.toNat + (z - lo.toNat) = z by omega] at this
  rw [loc x hx] at left; rw [loc y hy] at right
  exact h.injective x y hx hy ne cell left right

end Window

end ProvableZdr.Llama2c.Basic.Frame
