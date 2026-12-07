import ProvableZdr.Llama2c.Musl.Fn.SiftStep

namespace ProvableZdr.Llama2c.Sift
open X86 X86.Machine X86Proofs X86Proofs.Lift X86Proofs.CFG X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img SortTree

private theorem footprint_low {t m} (layout : Layout t m) {w : Range} (hw : w ∈ t.writes) :
    w.1.toNat + w.2 ≤ Memory.userLimit := by
  simp only [Table.writes, List.mem_cons, List.mem_ofFn] at hw
  rcases hw with rfl | ⟨i, eq⟩
  · exact (layout.read .pc).1
  · rw [← eq]; exact (layout.read (.path i)).1

/-- The first tree is the current root; the last member of each suffix is reached
by comparing the original token with the child tokens stored in the released table. -/
inductive Descent (t : Table) : Tree → Tree → Prop where
  | stop {u} : Stop t u → Descent t u u
  | next {u child last} : GoesTo t u child → Descent t child last → Descent t u last

/-- From the sift guard to cycle's argument block. This covers every comparator
outcome and records the exact path in machine memory for the subsequent rotation. -/
theorem walk (src : From) {t u path} (layout : Layout t src.mem)
    (tree : Path t.root u path) (regs : AtGuard t u path.length src.regs)
    (stored : Recorded t src.mem path) :
    ∃ last path' v m, Progress src t path' ((u.rank+1)*t.iterationBound) v m
      (block 11 Fn.sift.b11 v m src.stack) ∧ AtCycle t path'.length v ∧
      Path t.root last path' ∧ Descent t u last := by
  cases pass src layout tree regs stored with
  | stop progress atCycle end_ =>
    refine ⟨u, path, _, _, { progress with steps := progress.steps.mono ?_ }, atCycle, tree, .stop end_⟩
    rw [Nat.succ_mul]; omega
  | @descend w m child progress atGuard pathOK smaller choice =>
    let mid : From := ⟨w, m, src.stack⟩
    obtain ⟨last, path', v', m', rest, atCycle, finalPath, descent⟩ :=
      walk mid progress.layout pathOK atGuard progress.stored
    have bound := Nat.mul_le_mul_right t.iterationBound (show child.rank+1 ≤ u.rank by omega)
    have steps := progress.steps.trans rest.steps
    have kept := progress.kept.absorb rest.kept (fun w hw =>
      ⟨w, hw, Nat.le_refl _, Nat.le_refl _, footprint_low layout hw⟩)
    exact ⟨last, path', v', m', ⟨steps.mono (by rw [Nat.succ_mul u.rank]; omega), rest.layout,
      rest.stored, kept, rest.df.trans progress.df, rest.controls.trans progress.controls⟩,
      atCycle, finalPath, .next choice descent⟩
termination_by u.rank

/-- For a release-sized tree the whole guard-to-rotation portion takes at most 22
passes, with at most 22 distinct table roots stored at the exit. -/
theorem fromRoot (src : From) {t} (layout : Layout t src.mem)
    (regs : AtGuard t t.root 1 src.regs)
    (first : memLoad src.mem (t.sp+48) 64 = cell t.base t.root.root) :
    ∃ last path v m, Progress src t path (22*t.iterationBound) v m (block 11 Fn.sift.b11 v m src.stack) ∧
      AtCycle t path.length v ∧ Path t.root last path ∧ Descent t t.root last ∧
      path.Nodup ∧ path.length ≤ 22 := by
  have recorded : Recorded t src.mem [t.root.root] := by
    refine ⟨?_, trivial⟩
    simpa [pathSlot] using first
  obtain ⟨last, path, v, m, run, atCycle, pathOK, descent⟩ := walk src layout (.here t.root) regs recorded
  have cap : t.root.rank+1 ≤ 22 := by have := layout.rank; omega
  exact ⟨last, path, v, m, { run with steps := run.steps.mono (Nat.mul_le_mul_right _ cap) },
    atCycle, pathOK, descent, pathOK.bounds.1, (pathOK.release_capacity layout.rank).1⟩

end ProvableZdr.Llama2c.Sift
