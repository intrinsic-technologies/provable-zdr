import LinuxUserProofs.Bridge.Memory
import LinuxUserProofs.Step.DataModel
import X86Proofs.Program.ReadWrite.Store

namespace ProvableZdr.Gate.CryptoBridge

open X86 X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.Bridge

/-- A single write never remaps any address. This includes sub-register writes and
unaligned stores that span two pages. -/
private theorem write_space (s : KernelState) (w : Write) :
    Memory.space (w.apply s).external = Memory.space s.external := by
  obtain ⟨dst, v⟩ := w
  cases dst <;> try rfl
  case mem addr =>
    obtain ⟨backing, eq⟩ := memStore_grows s.external addr v
    change Memory.space (memStore _ _ _) = _
    rw [eq]
    rfl

/-- Apply the same evaluated write list on the RAM and process machines. Every watched
byte continues to agree, even when several writes overlap. Separation is checked in
the initial address space, only for actual written bytes against the observation. -/
theorem bytes_applyWrites {watch} (writes : List Write)
    (r : Machine.RamState) (s : KernelState)
    (observed : Bytes watch r.external (Memory.space s.external) s.external.backing)
    (separate : ∀ w ∈ writes, ∀ a, w.component.Covers a → NoWriteAlias watch (Memory.space s.external) a) :
    Bytes watch (applyWrites r writes).external (Memory.space (applyWrites s writes).external)
      (applyWrites s writes).external.backing := by
  induction writes generalizing r s with
  | nil => exact observed
  | cons w ws ih =>
    rw [applyWrites_cons, applyWrites_cons]
    apply ih
    · obtain ⟨dst, val⟩ := w
      cases dst <;> try exact observed
      case mem addr =>
        exact observed.store addr val (fun i hi => separate _ List.mem_cons_self _ ⟨i, hi, rfl⟩)
    · intro v hv a ha
      rw [write_space]
      exact separate _ (List.mem_cons_of_mem _ hv) _ ha

/-- Transfer the exact memory effects already proved by the two generator backends.
The equality on each side comes from its `StepExact` or engine instruction theorem. -/
theorem bytes_of_exact {r t : Machine.RamState} {s u : KernelState} {watch}
    (writes : List Write) (observed : Bytes watch r.external (Memory.space s.external) s.external.backing)
    (separate : ∀ w ∈ writes, ∀ a, w.component.Covers a → NoWriteAlias watch (Memory.space s.external) a)
    (ram : t.external = (applyWrites r writes).external)
    (process : u.external = (applyWrites s writes).external) :
    Bytes watch t.external (Memory.space u.external) u.external.backing := by
  rw [ram, process]
  exact bytes_applyWrites writes r s observed separate

/-- An ordinary gate step leaves each address outside its write footprint unchanged,
provided the address does not share a backing byte with a write through another mapping.
This is a statement about the process memory before and after this very instruction. -/
theorem byte_outside {s u : KernelState} {cs : List Component}
    (changes : AgreesExcept cs s u) (a : BitVec 64)
    (outside : ∀ c ∈ cs, ¬ c.Covers a)
    (separate : ∀ c ∈ cs, ∀ w, c.Covers w → NoWriteAlias (· = a) (Memory.space s.external) w) :
    Memory.byte (Memory.space u.external) u.external.backing a.toNat =
      Memory.byte (Memory.space s.external) s.external.backing a.toNat := by
  obtain ⟨backing, layout⟩ := changes.grow
  have same : Memory.space u.external = Memory.space s.external := by rw [layout]; rfl
  rw [same]
  unfold Memory.byte
  cases located : Memory.location (Memory.space s.external) a.toNat with
  | none => rfl
  | some cell =>
    obtain ⟨page, off⟩ := cell
    let key : MemoryLayout.Cell (σ := KernelData) := (page, ⟨off, Memory.location_offset _ _ _ _ located⟩)
    apply Option.some.inj (changes.memory key ?_)
    intro c hc hit
    obtain ⟨w, covered, resolved⟩ := hit
    have different : w ≠ a := fun eq => outside c hc (eq ▸ covered)
    exact separate c hc w covered a rfl different _ resolved located

end ProvableZdr.Gate.CryptoBridge
