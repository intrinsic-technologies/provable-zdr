import Crypto.BlockRows

namespace Crypto
open X86 X86.Machine X86.UserProcess X86Proofs

/-- Keep the decoded writes only at PCs in this raw block. -/
def BlockRow.restrict (rows : List BlockRow) (decode : RamState → Option (List Write)) (s : RamState) :=
  if s.RIP ∈ rows.map BlockRow.pc then decode s else none

theorem BlockRow.Checked.restrictTo [Bindings] {rows allRows decode} (checked : BlockRow.Checked decode rows)
    (incl : ∀ row ∈ rows, row ∈ allRows) : BlockRow.Checked (BlockRow.restrict allRows decode) rows := by
  intro row member s pc ready pre
  obtain ⟨ws, actual, writes⟩ := checked row member s pc ready pre
  have site : s.RIP ∈ allRows.map BlockRow.pc := pc ▸ List.mem_map_of_mem (incl row member)
  exact ⟨ws, by simp only [BlockRow.restrict, site, ↓reduceIte, actual], writes⟩

theorem BlockRow.Checked.restrict [Bindings] {rows decode} (checked : BlockRow.Checked decode rows) :
    BlockRow.Checked (BlockRow.restrict rows decode) rows := checked.restrictTo (fun _ mem => mem)

theorem BlockRow.restrict_hit {rows decode s ws} (found : BlockRow.restrict rows decode s = some ws) :
    s.RIP ∈ rows.map BlockRow.pc ∧ decode s = some ws := by
  unfold BlockRow.restrict at found
  split at found <;> simp_all

theorem StoreTrace.of_restrict [Bindings] {rows decode b s length allowed}
    (trace : StoreTrace (BlockRow.restrict rows decode) b s length allowed) : StoreTrace decode b s length allowed := by
  intro j index
  apply (trace j index).map
  intro t ht
  obtain ⟨ws, hit, bound⟩ := ht
  exact ⟨ws, (BlockRow.restrict_hit hit).2, bound⟩

/-- Every owned tick of a raw prefix belongs to one of the given instruction sites. -/
def SiteTrace [Bindings] (b : ReturnBoundary) (s : RamState) (length : Nat) (sites : List (BitVec 64)) : Prop :=
  ∀ j < length, RawPrefix b s j (fun r => r.RIP ∈ sites)

namespace SiteTrace
variable [Bindings] {b : ReturnBoundary} {s t : RamState} {n m : Nat} {sites more : List (BitVec 64)}

theorem one (site : s.RIP ∈ sites) : SiteTrace b s 1 sites := by
  intro j bound
  obtain rfl : j = 0 := by omega
  exact ⟨s, (advances_zero _ _ _).mpr rfl, site⟩

theorem mono (trace : SiteTrace b s n sites) (incl : ∀ pc ∈ sites, pc ∈ more) : SiteTrace b s n more :=
  fun j hj => (trace j hj).map (fun r found => incl r.RIP found)

theorem append (left : SiteTrace b s n sites) (run : Advances b n s t)
    (right : SiteTrace b t m sites) : SiteTrace b s (n+m) sites := by
  intro j hj
  by_cases earlier : j < n
  · exact left j earlier
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt earlier)
    exact (right k (by omega)).prepend run

theorem ofMarked {rows decode allowed}
    (trace : StoreTrace (BlockRow.restrict rows decode) b s n allowed) :
    SiteTrace b s n (rows.map BlockRow.pc) := by
  intro j index
  apply (trace j index).map
  rintro _ ⟨_, hit, _⟩
  exact (BlockRow.restrict_hit hit).1

end SiteTrace
end Crypto
