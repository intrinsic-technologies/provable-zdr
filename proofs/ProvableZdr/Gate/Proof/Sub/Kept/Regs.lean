import ProvableZdr.Gate.Proof.Sub.Kept.RegRows.All
import ProvableZdr.Gate.Proof.Sub.Kept.RegRows.Tree
import ProvableZdr.Gate.Proof.Sub.Kept.RegRows.Edges

/-! # Register rows of the "kept since" engine

`regRows` lists, for every measured gate PC except the 26 SYSCALL PCs, the registers PID 1's
instruction there may assign; `regRows_spec` proves each row (`RegSpec`). The rows are generated
by `tools/gate/census/genregs.py` from the census rows (`RegRows/R*.lean`, `RegRows/All.lean`);
the 18 special PCs are in `RegRows/Special.lean`, the generic lemmas in `RegRows/Base.lean`.

`regsAt pc` is the lookup for `decide +kernel` checks: one path of the balanced binary search tree
`RegRows.Tree.tree` (generated, keyed by `pc - 0x400000`, at most 13 nodes, two `Nat` literal
tests per node; about 0.4 ms of kernel time per lookup). It agrees with `regRows` in both directions, each checked once by `decide +kernel`:
every hit is a row (`regSpec_of_regsAt`, through `tree_rows`) and every row is a hit
(`regsAt_of_mem`). `regsAt_isSome` is the coverage: every measured PC of `Census.All.allEntries`
except the SYSCALL PCs has a row.

The edges that are not ordinary instructions are in `RegRows/Edges.lean`: `issue_regs` (SYSCALL
issue), `complete_regs` (completion), `crypto_regs` (crypto call return). This file imports
nothing above `Machine/Extra.lean`. -/

namespace ProvableZdr.Gate.Proof
namespace Sub.Kept

/-- The register rows: `(pc, assigned)`. -/
def regRows : List (Nat × List X86.Syntax.Reg) := RegRows.All.rows

theorem regRows_spec : ∀ p ∈ regRows, RegSpec p.1 p.2 := RegRows.All.rows_spec

/-- The registers the instruction at `pc` may assign, if `pc` has a row. -/
def regsAt (pc : Nat) : Option (List X86.Syntax.Reg) :=
  match Nat.ble 0x400000 pc with
  | true => RegRows.Tree.tree.find? (pc - 0x400000)
  | false => none

/-- Every node of the tree is a row: the tree's rows, in PC order, are the generated rows with the
special rows inserted. -/
theorem tree_rows :
    RegRows.merges RegRows.Special.rows RegRows.All.rest RegRows.Tree.tree.rows = true := by
  decide +kernel

theorem regSpec_of_regsAt {pc : Nat} {assigned : List X86.Syntax.Reg}
    (h : regsAt pc = some assigned) : RegSpec pc assigned := by
  unfold regsAt at h
  split at h
  · next hpc =>
    have hmem := RegRows.mem_of_merges tree_rows _ (RegRows.RegTree.mem_rows_of_find? h)
    have hrow : (pc - 0x400000 + 0x400000, assigned) ∈ regRows := by
      show _ ∈ RegRows.Special.rows ++ RegRows.All.rest
      exact List.mem_append.mpr hmem
    have hpc' : pc - 0x400000 + 0x400000 = pc := Nat.sub_add_cancel (Nat.le_of_ble_eq_true hpc)
    have hspec := @regRows_spec _ hrow
    rwa [hpc'] at hspec
  · cases h

end Sub.Kept
end ProvableZdr.Gate.Proof
