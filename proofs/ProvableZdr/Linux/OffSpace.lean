import LinuxUserPrelude
import LinuxUserProofs.Lift.Eval
import LinuxUserProofs.Memory
import LinuxUserProofs.VM.CallSteps
import LinuxUserProofs.VM.Decisions
import LinuxUserProofs.VM.Launch
import LinuxUserProofs.VM.LoadArgs
import LinuxUserProofs.VM.LoadChunks
import LinuxUserProofs.VM.Read
import LinuxUserProofs.VM.UserMemory
import LinuxUserProofs.VM.WriteEvery
import X86Proofs.Lift.Generated.Values
import X86Proofs.VM.Frame

/-!
# Cells off the address space

`OffSpace m₀ m`: `m`'s backing store has `m₀`'s allocation bound, and every backing cell (page, in-page
offset) that no address of `m₀`'s space resolves to is as in `m₀`. An effect's writes keep it
(`applyWrites_offSpace`), and so does an operation (`op_eval_offSpace`).

The proof for a store goes through its byte-level footprint, `KeptBytes` (`KeptBytes.store`,
`KeptBytes.offSpace`).
-/

namespace ProvableZdr.Linux

open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM

/-! ## The footprint of a store -/

/-- A range of bytes: its first address and its length. -/
abbrev Range := BitVec 64 × Nat

/-- A store leaves every backing cell (page `p`, in-page offset `o`) that none of its bytes
resolves to (`memStore_cellByte`). -/
theorem read_memStore_of_not (mem : KernelData) (b : BitVec 64) {n : Nat} (v : BitVec n)
    {p o : Nat} (ho : o < BackingStore.pageSize)
    (h : ∀ j < n / 8, Memory.location (Memory.space mem) (b + BitVec.ofNat 64 j).toNat ≠
      some (p, o)) :
    (memStore mem b v).backing.read p o = mem.backing.read p o := by
  have hcell := memStore_cellByte mem b v
    (⟨p, ⟨o, ho⟩⟩ : BackingStore.PageId × Fin BackingStore.pageSize) (by
      rintro ⟨x, ⟨j, hj, rfl⟩, hx⟩
      exact h j hj hx)
  simpa [MemoryLayout.cellByte] using hcell

/-- The footprint `writes`: only the backing store changed (`eq`), every byte apart from `writes`
(in `m₀`'s address space) is as in `m₀` (`bytes`), the backing store's allocation bound is kept
(`nextPage`), and every backing cell (page, in-page offset) that no byte of `writes` resolves to is
as in `m₀` (`cells`: cells of no address, such as the file system's pages, included). -/
structure KeptBytes (m₀ m : KernelData) (writes : List Range) : Prop where
  eq : ∃ backing, m = { m₀ with backing := backing }
  bytes : ∀ a : BitVec 64, a.toNat < Memory.userLimit → (∀ w ∈ writes, Apart m₀ a 1 w.1 w.2) →
    memByte m a = memByte m₀ a
  nextPage : m.backing.nextPage = m₀.backing.nextPage
  cells : ∀ p o, o < BackingStore.pageSize →
    (∀ w ∈ writes, ∀ j < w.2,
      Memory.location (Memory.space m₀) (w.1 + BitVec.ofNat 64 j).toNat ≠ some (p, o)) →
    m.backing.read p o = m₀.backing.read p o

/-- A store of `n / 8` bytes keeps every byte apart from them. -/
theorem KeptBytes.store (m : KernelData) (b : BitVec 64) {n : Nat} (v : BitVec n) :
    KeptBytes m (memStore m b v) [(b, n / 8)] :=
  ⟨memStore_kernel_eq m b v, fun _ ha hap =>
    memByte_memStore_apart_kernel m v ha (hap (b, n / 8) (List.mem_singleton_self _)),
    nextPage_memStore m b v, fun _ _ ho hno =>
      read_memStore_of_not m b v ho (hno (b, n / 8) (List.mem_singleton_self _))⟩

/-! ## Cells off the space -/

open LinuxUser.Machine

/-- `m`'s backing store has `m₀`'s allocation bound, and every backing cell (page, in-page offset)
that no address of `m₀`'s space resolves to is as in `m₀`. -/
def OffSpace (m₀ m : KernelData) : Prop :=
  m.backing.nextPage = m₀.backing.nextPage ∧ ∀ p o, o < BackingStore.pageSize →
    (∀ a, Memory.location (Memory.space m₀) a ≠ some (p, o)) →
    m.backing.read p o = m₀.backing.read p o

theorem OffSpace.trans {m₀ m₁ m₂ : KernelData} (h₁ : OffSpace m₀ m₁) (h₂ : OffSpace m₁ m₂)
    (hs : Memory.space m₁ = Memory.space m₀) : OffSpace m₀ m₂ :=
  ⟨h₂.1.trans h₁.1, fun p o ho hno => by
    rw [h₂.2 p o ho (by rw [hs]; exact hno), h₁.2 p o ho hno]⟩

/-- A footprint keeps the cells off the space. -/
theorem KeptBytes.offSpace {m₀ m : KernelData} {W : List Range} (h : KeptBytes m₀ m W) :
    OffSpace m₀ m :=
  ⟨h.nextPage, fun p o ho hno => h.cells p o ho fun _ _ _ _ => hno _⟩

/-- So does an unchanged backing store. -/
theorem OffSpace.of_backing {m z : KernelData} (h : z.backing = m.backing) : OffSpace m z :=
  ⟨by rw [h], fun _ _ _ _ => by rw [h]⟩

theorem OffSpace.refl (m : KernelData) : OffSpace m m := ⟨rfl, fun _ _ _ _ => rfl⟩

/-- An effect's writes keep the cells off the space, and the space. -/
theorem applyWrites_offSpace (s : KernelState) (writes : List Write) :
    OffSpace s.external (applyWrites s writes).external ∧
      Memory.space (applyWrites s writes).external = Memory.space s.external := by
  induction writes generalizing s with
  | nil => exact ⟨OffSpace.refl _, rfl⟩
  | cons w ws ih =>
    rw [applyWrites_cons]
    have hw : OffSpace s.external (w.apply s).external ∧
        Memory.space (w.apply s).external = Memory.space s.external := by
      rcases w with @⟨n, op, v⟩
      cases op <;> try exact ⟨OffSpace.refl _, rfl⟩
      case mem addr =>
        show OffSpace s.external (memStore s.external addr v) ∧
          Memory.space (memStore s.external addr v) = Memory.space s.external
        exact ⟨(KeptBytes.store s.external addr v).offSpace, space_memStore _ _ _⟩
    obtain ⟨h1, h2⟩ := ih (w.apply s)
    exact ⟨hw.1.trans h1 hw.2, h2.trans hw.2⟩

/-- An operation keeps the cells off the space. -/
theorem op_eval_offSpace {n : Nat} (code : CodeMap) (op : OpOn KernelData n)
    (args : Values Value n) (k k' : KernelData) (value : Value)
    (h : op.eval code args k = some (value, k')) : OffSpace k k' := by
  cases op with
  | const v => cases h; exact OffSpace.refl _
  | pure f => cases h; exact OffSpace.refl _
  | out p e reads o => cases h; exact OffSpace.refl _
  | expect v =>
    simp only [OpOn.eval] at h
    split at h <;> cases h
    exact OffSpace.refl _
  | cut p => cases h
  | exec p pre e reads =>
    simp only [OpOn.eval] at h
    split at h
    · cases h
      simpa only [Op.state, stateOf_external] using
        (applyWrites_offSpace (Op.state p reads args k) (e (Op.state p reads args k)).writes).1
    · cases h

end ProvableZdr.Linux
