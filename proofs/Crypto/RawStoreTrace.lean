import Crypto.RawPrefix
import X86Proofs.Program.Compose

namespace Crypto
open X86 X86.Machine X86.UserProcess X86Proofs

/-- Some evaluated destination includes this byte, even when its value stays the same. -/
def WritesByte (ws : List Write) (addr : BitVec 64) : Prop :=
  ∃ w ∈ ws, w.component.Covers addr

/-- Every instruction in this exact-length raw prefix has its registered writes
and all bytes touched by those writes satisfy the given bound. -/
def StoreTrace [Bindings] (decode : RamState → Option (List Write)) (boundary : ReturnBoundary)
    (start : RamState) (length : Nat) (allowed : BitVec 64 → Prop) : Prop :=
  ∀ j < length, RawPrefix boundary start j fun s =>
    ∃ ws, decode s = some ws ∧ ∀ addr, WritesByte ws addr → allowed addr

namespace StoreTrace
variable [Bindings] {decode : RamState → Option (List Write)} {b : ReturnBoundary}
  {s t : RamState} {n m : Nat} {allowed allowed' : BitVec 64 → Prop}

theorem one {ws} (row : decode s = some ws) (bound : ∀ a, WritesByte ws a → allowed a) :
    StoreTrace decode b s 1 allowed := by
  intro j hj
  have eq : j = 0 := by omega
  subst j
  exact ⟨s, (advances_zero _ _ _).mpr rfl, ws, row, bound⟩

theorem mono (trace : StoreTrace decode b s n allowed) (bound : ∀ a, allowed a → allowed' a) :
    StoreTrace decode b s n allowed' := by
  intro j hj
  apply (trace j hj).map
  rintro _ ⟨ws, row, written⟩
  exact ⟨ws, row, fun a h => bound a (written a h)⟩

theorem append (left : StoreTrace decode b s n allowed) (run : Advances b n s t)
    (right : StoreTrace decode b t m allowed) : StoreTrace decode b s (n+m) allowed := by
  intro j hj
  by_cases earlier : j < n
  · exact left j earlier
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt earlier)
    exact (right k (by omega)).prepend run

end StoreTrace

/-- Composition retains every byte written by the first or second instruction.
The first list only discards previously written registers and control components. -/
theorem writesByte_seq {e f : RamState → Effect} {s : RamState} {addr : BitVec 64} :
    WritesByte (Effect.seq e f s).writes addr ↔
      WritesByte (e s).writes addr ∨ WritesByte (f ((e s).after s true)).writes addr := by
  let E := e s
  let F := f (E.after s true)
  let fin := applyWrites (E.after s true) F.writes
  change WritesByte (((E.writes.filter fun w => !Write.shadowed F.writes w).map (Write.reread fin)) ++
    F.writes) addr ↔ WritesByte E.writes addr ∨ WritesByte F.writes addr
  constructor
  · rintro ⟨w, mem, hit⟩
    rcases List.mem_append.mp mem with old | new
    · obtain ⟨original, present, rfl⟩ := List.mem_map.mp old
      exact .inl ⟨original, (List.mem_filter.mp present).1, hit⟩
    · exact .inr ⟨w, new, hit⟩
  · rintro (⟨w, present, hit⟩ | ⟨w, present, hit⟩)
    · by_cases dropped : Write.shadowed F.writes w = true
      · obtain ⟨w', mem, same⟩ := Write.shadowed_spec dropped
        exact ⟨w', List.mem_append_right _ mem, same ▸ hit⟩
      · refine ⟨w.reread fin, List.mem_append_left _ (List.mem_map.mpr ⟨w, ?_, rfl⟩), hit⟩
        exact List.mem_filter.mpr ⟨present, by simpa using dropped⟩
    · exact ⟨w, List.mem_append_right _ present, hit⟩

/-- The same condition used by Effect.Holds.weaken transports the per-step
byte bound through a block's exported effect. -/
theorem writesByte_weaken {e f : Effect} {s : RamState} {addr : BitVec 64}
    (keep : ∀ c ∈ e.components, c ∈ f.components ∨ c.KeptBy e s)
    (hit : WritesByte e.writes addr) : WritesByte f.writes addr := by
  obtain ⟨w, written, covers⟩ := hit
  have mem : w.component ∈ e.components := by
    simp only [Effect.components, List.mem_append]
    have h : w.component ∈ e.writes.map Write.component := List.mem_map.mpr ⟨w, written, rfl⟩
    exact Or.inl (Or.inl h)
  rcases keep _ mem with member | kept
  · have dest : w.component ∈ f.writes.map Write.component := by
      cases eq : w.component <;> simp [eq, Component.Covers] at covers
      cases flags : f.flags <;>
        simpa [Effect.components, eq, flags] using member
    obtain ⟨w', present, eq⟩ := List.mem_map.mp dest
    exact ⟨w', present, eq ▸ covers⟩
  · cases eq : w.component <;> simp [eq, Component.KeptBy] at kept <;>
      simp [eq, Component.Covers] at covers

end Crypto
