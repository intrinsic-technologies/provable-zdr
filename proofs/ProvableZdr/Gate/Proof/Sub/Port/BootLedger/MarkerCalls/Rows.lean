import ProvableZdr.Gate.Proof.Sub.Port.BootLedger.MarkerCalls.Fresh
import ProvableZdr.Gate.Proof.Sub.Pid1Stack.Parked

/-! # Boot ledger: the wrapper rows of the marker group

For a call chain in `markerChains` the boot row is a `wrapperRow` whose content is a PC range,
`Stage.fresh` and (except at the NSM `open`) `MarkerOnly`, plus the call number at the `SYSCALL`.

* `MarkerSite chain pc nr`: the `SYSCALL` PC and call number of each marker-group wrapper.
* `site_of_row`: a measured `SYSCALL` (`syscallRows`) inside a marker-group row is that site.
* `row_fresh`, `row_marker`: the stage and the marker part of a row.
* `row_transport`: the row of a carried call across an edge (the call chain is kept).
* `row_complete`: the row at the wrapper's `ret`, two bytes after the `SYSCALL`. -/

namespace ProvableZdr.Gate.Proof.Boot
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUser.Machine CallSetup

namespace K2a

/-- The NSM `open` chain (its row has no `MarkerOnly`). -/
abbrev nsmChain : List Nat := [0x400a88, 0x40000a]

/-- The `SYSCALL` PC and the call number of each marker-group wrapper, by call chain. -/
def MarkerSite (chain : List Nat) (pc nr : Nat) : Prop :=
  (chain = [0x400990, 0x40000a] ∧ pc = 0x400386 ∧ nr = 2) ∨
  ((chain = [0x4009e9, 0x40000a] ∨ chain = [0x400a4b, 0x40000a]) ∧ pc = 0x4000ce ∧ nr = 0) ∨
  (chain = [0x400a6c, 0x40000a] ∧ pc = 0x400232 ∧ nr = 3) ∨
  (chain = [0x400a7a, 0x40000a] ∧ pc = 0x400306 ∧ nr = 9) ∨
  (chain = nsmChain ∧ pc = 0x4003a6 ∧ nr = 2)

theorem MarkerSite.not_socket {chain pc nr} (site : MarkerSite chain pc nr) : nr ≠ 41 := by
  unfold MarkerSite at site; omega

theorem MarkerSite.pc_lt {chain pc nr} (site : MarkerSite chain pc nr) :
    pc + 2 < 18446744073709551616 := by
  unfold MarkerSite at site; omega

/-- The row of a marker-group chain, unfolded. -/
theorem row_unfold {h s mode ctx} (chain : callers h ∈ markerChains)
    (row : bootRow h s mode ctx) :
    Stage.fresh.Holds h ∧ (callers h ≠ nsmChain → MarkerOnly s) ∧
      ((callers h = [0x400990, 0x40000a] ∧ 0x400370 ≤ ctx.RIP.toNat ∧ ctx.RIP.toNat ≤ 0x400388) ∨
       ((callers h = [0x4009e9, 0x40000a] ∨ callers h = [0x400a4b, 0x40000a]) ∧
          0x4000c0 ≤ ctx.RIP.toNat ∧ ctx.RIP.toNat ≤ 0x4000d0) ∨
       (callers h = [0x400a6c, 0x40000a] ∧ 0x400220 ≤ ctx.RIP.toNat ∧ ctx.RIP.toNat ≤ 0x400234) ∨
       (callers h = [0x400a7a, 0x40000a] ∧ 0x4002e0 ≤ ctx.RIP.toNat ∧ ctx.RIP.toNat ≤ 0x400308) ∨
       (callers h = nsmChain ∧ 0x400390 ≤ ctx.RIP.toNat ∧ ctx.RIP.toNat ≤ 0x4003a8)) := by
  simp only [markerChains, List.mem_cons, List.not_mem_nil, or_false] at chain
  unfold bootRow at row
  rcases chain with c | c | c | c | c | c <;> rw [c] at row ⊢ <;>
    simp only [wrapperRow] at row <;>
    obtain ⟨lo, hi, fresh, rest⟩ := row
  · exact ⟨fresh, fun _ => rest.1, .inl ⟨rfl, lo, hi⟩⟩
  · exact ⟨fresh, fun _ => rest.1, .inr (.inl ⟨.inl rfl, lo, hi⟩)⟩
  · exact ⟨fresh, fun _ => rest.1, .inr (.inl ⟨.inr rfl, lo, hi⟩)⟩
  · exact ⟨fresh, fun _ => rest.1, .inr (.inr (.inl ⟨rfl, lo, hi⟩))⟩
  · exact ⟨fresh, fun _ => rest.1, .inr (.inr (.inr (.inl ⟨rfl, lo, hi⟩)))⟩
  · exact ⟨fresh, fun ne => (ne rfl).elim, .inr (.inr (.inr (.inr ⟨rfl, lo, hi⟩)))⟩

/-- Socket history is still fresh in every marker wrapper. -/
theorem row_fresh {h s mode ctx} (chain : callers h ∈ markerChains)
    (row : bootRow h s mode ctx) : Stage.fresh.Holds h :=
  (row_unfold chain row).1

/-- Before the NSM open, every descriptor in a marker wrapper names the marker. -/
theorem row_marker {h s mode ctx} (chain : callers h ∈ markerChains)
    (row : bootRow h s mode ctx) (marker : callers h ≠ nsmChain) : MarkerOnly s :=
  (row_unfold chain row).2.1 marker

/-- A marker-group row is never in blocked mode. -/
theorem row_settled {h s mode ctx} (chain : callers h ∈ markerChains)
    (row : bootRow h s mode ctx) : mode.blocked? = false := by
  simp only [markerChains, List.mem_cons, List.not_mem_nil, or_false] at chain
  unfold bootRow at row
  rcases chain with c | c | c | c | c | c <;> rw [c] at row <;>
    simp only [wrapperRow] at row
  all_goals grind only

/-- A measured `SYSCALL` inside a marker-group row is the wrapper's. -/
theorem site_of_row {h s mode ctx nr} (chain : callers h ∈ markerChains)
    (row : bootRow h s mode ctx) (measured : (ctx.RIP.toNat, nr) ∈ Coverage.syscallRows) :
    MarkerSite (callers h) ctx.RIP.toNat nr := by
  obtain ⟨_, _, range⟩ := row_unfold chain row
  simp only [Coverage.syscallRows, List.mem_cons, Prod.mk.injEq, List.not_mem_nil,
    or_false] at measured
  unfold MarkerSite
  rcases range with ⟨c, lo, hi⟩ | ⟨c, lo, hi⟩ | ⟨c, lo, hi⟩ | ⟨c, lo, hi⟩ | ⟨c, lo, hi⟩
  · have : ctx.RIP.toNat = 0x400386 ∧ nr = 2 := by omega
    exact .inl ⟨c, this⟩
  · have : ctx.RIP.toNat = 0x4000ce ∧ nr = 0 := by omega
    exact .inr (.inl ⟨c, this⟩)
  · have : ctx.RIP.toNat = 0x400232 ∧ nr = 3 := by omega
    exact .inr (.inr (.inl ⟨c, this⟩))
  · have : ctx.RIP.toNat = 0x400306 ∧ nr = 9 := by omega
    exact .inr (.inr (.inr (.inl ⟨c, this⟩)))
  · have : ctx.RIP.toNat = 0x4003a6 ∧ nr = 2 := by omega
    exact .inr (.inr (.inr (.inr ⟨c, this⟩)))

/-- The row of a carried call across an edge that keeps the call chain, given the stage and
the marker part after it. -/
theorem row_transport {h h' s u mode mode' ctx} (chain : callers h ∈ markerChains)
    (same : callers h' = callers h) (fresh : Stage.fresh.Holds h')
    (marker : callers h ≠ nsmChain → MarkerOnly s → MarkerOnly u) (row : bootRow h s mode ctx)
    (ok : mode'.blocked? = false) :
    bootRow h' u mode' ctx := by
  simp only [markerChains, List.mem_cons, List.not_mem_nil, or_false] at chain
  unfold bootRow at row ⊢
  rw [same]
  rcases chain with c | c | c | c | c | c <;> rw [c] at row ⊢ <;> rw [c] at marker <;>
    simp only [wrapperRow] at row ⊢
  all_goals first
    | exact ⟨row.1, row.2.1, fresh, marker (by decide) row.2.2.2.1, row.2.2.2.2.1, ok⟩
    | exact ⟨row.1, row.2.1, fresh, row.2.2.2.1, ok⟩

/-- The row at the wrapper's `ret`: the context two bytes after the `SYSCALL`. -/
theorem row_complete {h h' s u mode ctx ctx' nr} (chain : callers h ∈ markerChains)
    (same : callers h' = callers h) (fresh : Stage.fresh.Holds h')
    (marker : callers h ≠ nsmChain → MarkerOnly s → MarkerOnly u) (row : bootRow h s mode ctx)
    (site : MarkerSite (callers h) ctx.RIP.toNat nr) (ret : ctx'.RIP.toNat = ctx.RIP.toNat + 2) :
    bootRow h' u .running ctx' := by
  have full := row_unfold chain row
  obtain ⟨_, markerS, _⟩ := full
  unfold bootRow
  rw [same]
  unfold MarkerSite at site
  rcases site with ⟨c, pc, -⟩ | ⟨c | c, pc, -⟩ | ⟨c, pc, -⟩ | ⟨c, pc, -⟩ | ⟨c, pc, -⟩ <;>
    rw [c] at markerS marker ⊢ <;> simp only [wrapperRow] <;> rw [ret, pc]
  all_goals first
    | exact ⟨by decide, by decide, fresh, marker (by decide) (markerS (by decide)), fun h => by omega, rfl⟩
    | exact ⟨by decide, by decide, fresh, fun h => by omega, rfl⟩

end K2a
end ProvableZdr.Gate.Proof.Boot
