import ProvableZdr.Gate.CryptoBridge.AesGcm.MappedReach
import ProvableZdr.Gate.CryptoBridge.AesGcm.WrapperWrites

namespace ProvableZdr.Gate.CryptoBridge.AesGcm
open X86 X86.Machine X86.UserProcess _root_.X86Proofs _root_.AesGcm.CFG
open _root_.AesGcm.CFG.CFG _root_.AesGcm.CFG.Lift
open _root_.AesGcm.Proofs.Machine.LIR _root_.AesGcm.Spec.Program Proof Spec.Gate

/-- The selected RAM has the same value at every allocated byte in the partial store. -/
def ExtendsStore (partialStore full : Ram) : Prop :=
  ∀ (a : BitVec 64) (v : UInt8), partialStore[a]? = some v → full[a]? = some v

theorem restricted_extends (r : RamState) (watch : BitVec 64 → Prop) :
    ExtendsStore (watchedRAM r watch).external r.external := by
  intro a v cell
  have watched := watchedRAM_present (Option.isSome_iff_exists.mpr ⟨_, cell⟩)
  simpa only [watchedRAM_read watched] using cell

theorem ExtendsStore.load {small full} (mem : ExtendsStore small full) (addr : BitVec 64) (n : Nat)
    (readable : ∀ j < n / 8, small[addr + BitVec.ofNat 64 j]?.isSome) :
    memLoad small addr n = memLoad full addr n := by
  apply memLoad_congr
  intro i hi
  obtain ⟨b, cell⟩ := Option.isSome_iff_exists.mp (readable i hi)
  change Option.getD (small[_]?) 0 = Option.getD (full[_]?) 0
  rw [cell, mem _ b cell]

theorem ExtendsStore.write {small full} (mem : ExtendsStore small full) (addr : BitVec 64) (v : UInt8) :
    ExtendsStore (small.insert addr v) (full.insert addr v) := by
  intro a b cell
  rw [Std.ExtHashMap.getElem?_insert] at cell ⊢
  by_cases eq : addr = a
  · subst a; simpa using cell
  · simpa [eq] using mem a b (by simpa [eq] using cell)

theorem ExtendsStore.store {small full} (mem : ExtendsStore small full) (addr : BitVec 64)
    {n : Nat} (v : BitVec n) : ExtendsStore (memStore small addr v) (memStore full addr v) := by
  unfold memStore
  generalize List.range (n/8) = xs
  induction xs generalizing small full with
  | nil => exact mem
  | cons i _ tail =>
    apply tail
    exact mem.write _ _

theorem ExtendsStore.apply_writes {s t : RamState} (mem : ExtendsStore s.external t.external) (ws : List Write) :
    ExtendsStore (applyWrites s ws).external (applyWrites t ws).external := by
  induction ws generalizing s t with
  | nil => exact mem
  | cons w _ ih =>
    rw [applyWrites_cons, applyWrites_cons]
    apply ih
    rcases w with @⟨n,dst,v⟩
    cases dst <;> first | exact mem | exact mem.store _ _

/-- The caller's entry observations also hold on the restricted lifted memory. -/
noncomputable def watched_view {s r} (v : Crypto.EntryView s r) : Crypto.EntryView s (watchedRAM r v.watch) :=
  { v with
    bytes := fun a observed => by
      obtain ⟨low, m, found, perm, cell⟩ := v.bytes a observed
      exact ⟨low, m, found, perm, (watchedRAM_read observed).trans cell⟩ }

/-- One watched lifted trace supplies both the successful read guards and the
write bound. The filter preserves the call registers and the kernel entry. -/
theorem restricted_writes (w : Wrapper) {e : Edge} {r : RamState} (v : Crypto.EntryView e.after r)
    (fp : Crypto.Footprint v .aesGcm) (x : (Crypto.operation w).1)
    (image : (Crypto.operation w).2.image = .aesGcm) {ret} (call : CryptoCall .aesGcm e ret)
    (entry : e.after.RIP.toNat = (Crypto.operation w).2.entry) (observed : (Crypto.operation w).2.observed e.after x)
    (valid : (Crypto.operation w).2.valid r x) {s : lifted.State}
    (path : (program.sem (dialect Extracted.programImage)).Reaches
      ⟨lifted.locationOf (entryLabel w) (watchedRAM r v.watch), []⟩ s) {a : BitVec 64}
    (hit : blockWrites Extracted.programImage a (program.blocks s.location.label) s.location.arguments s.location.store) :
    w.writeFootprint (CryptoImage.aesGcm.output e.after) (reg e.after .rsp) (reg e.after .rsp) a.toNat :=
  wrapper_entry_writes w (watched_view v) x image (watched_valid w v fp x image entry observed valid) entry path hit

end ProvableZdr.Gate.CryptoBridge.AesGcm
