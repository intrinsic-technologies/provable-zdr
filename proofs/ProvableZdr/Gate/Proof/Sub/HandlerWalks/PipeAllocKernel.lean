import Lean
import ProvableZdr.Gate.Proof.Sub.HandlerWalks.WriterKernel
import ProvableZdr.Gate.Proof.Sub.HandlerWalks.PreparePair
import ProvableZdr.Gate.Proof.Machine.ChildInstall

/-! # Sole writers through `pipe2`'s two installations

`installPair` installs a read end and then a write end of the fresh pipe, each under a fresh
open-file identity. A pipe other than the fresh one keeps its sole writer (`pair_sole`); the fresh
pipe, which no description named before, gets the write end as its sole writer. -/

namespace ProvableZdr.Gate.Proof.Sub.HandlerWalks
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs

open scoped LinuxUserProofs.VM.FileTableOrder

/-! ## One installation -/

theorem install_get (k : KernelData) (tb : FileTableId) (n : Nat) (f : OpenFile) (c : Bool)
    (id : OpenFileId) :
    (k.installOpenFile tb n f c).openFiles.openFiles.get? id =
      if id = k.freshOpenFile then some f else k.openFiles.openFiles.get? id := by
  unfold KernelData.installOpenFile
  simp only [KernelData.modifyFileTable, Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_insert]
  by_cases eq : id = k.freshOpenFile
  · subst eq; simp
  · have : compare k.freshOpenFile id ≠ .eq := fun h => eq (Std.LawfulEqCmp.eq_of_compare h).symm
    simp [this, eq]

theorem install_table (k : KernelData) (tb : FileTableId) (n : Nat) (f : OpenFile) (c : Bool)
    (tb' : FileTableId) :
    (k.installOpenFile tb n f c).fileTables.get? tb' =
      if tb' = tb then (k.fileTables.get? tb).map (·.insert n ⟨k.freshOpenFile, c⟩)
      else k.fileTables.get? tb' :=
  fileTable?_modifyFileTable k tb tb' _

/-- A slot of the installed kernel naming an old identity is a slot of the old kernel. -/
theorem install_slot_back {k : KernelData} {tb n f c id tb' n'}
    (sl : SlotOf (k.installOpenFile tb n f c) id tb' n') (old : id ≠ k.freshOpenFile) :
    SlotOf k id tb' n' := by
  obtain ⟨tbl, e, tab, at_, eq⟩ := sl
  rw [install_table] at tab
  by_cases same : tb' = tb
  · rw [ite_eq_left_of_eq_true _ _ (eq_true same)] at tab
    subst same
    obtain ⟨old', oldAt, rfl⟩ := Option.map_eq_some_iff.mp tab
    rw [descriptors_insert] at at_
    by_cases hn : n' = n
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hn)] at at_
      cases at_
      exact (old eq.symm).elim
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hn)] at at_
      exact ⟨old', e, oldAt, at_, eq⟩
  · rw [ite_eq_right_of_eq_false _ _ (eq_false same)] at tab
    exact ⟨tbl, e, tab, at_, eq⟩

/-- An old slot is still a slot after the installation into a free slot. -/
theorem install_writer_back {k : KernelData} {tb n f c p id}
    (other : ¬ (f.target = .pipe p ∧ f.Writable))
    (w : WriterOn (k.installOpenFile tb n f c) p id) : WriterOn k p id ∧ id ≠ k.freshOpenFile := by
  obtain ⟨g, got, target, writable⟩ := w
  rw [install_get] at got
  by_cases eq : id = k.freshOpenFile
  · rw [ite_eq_left_of_eq_true _ _ (eq_true eq)] at got
    cases got
    exact (other ⟨target, writable⟩).elim
  · rw [ite_eq_right_of_eq_false _ _ (eq_false eq)] at got
    exact ⟨⟨g, got, target, writable⟩, eq⟩

theorem install_keep {k : KernelData} {tb n f c p} (other : ¬ (f.target = .pipe p ∧ f.Writable))
    (sole : SoleWriter k p) : SoleWriter (k.installOpenFile tb n f c) p where
  one a b wa wb := sole.one a b (install_writer_back other wa).1 (install_writer_back other wb).1
  slot id w tb1 n1 tb2 n2 s1 s2 := by
    obtain ⟨w', ne⟩ := install_writer_back other w
    exact sole.slot id w' tb1 n1 tb2 n2 (install_slot_back s1 ne) (install_slot_back s2 ne)

theorem install_none {k : KernelData} {tb n f c p} (other : ¬ (f.target = .pipe p ∧ f.Writable))
    (none_ : ∀ id, ¬ WriterOn k p id) : ∀ id, ¬ WriterOn (k.installOpenFile tb n f c) p id :=
  fun id w => none_ id (install_writer_back other w).1

/-- The newly installed identity can occur only at the installed descriptor. -/
theorem install_fresh_slot {k : KernelData} {tb n f c} : ∀ tb' n', SlotOf (k.installOpenFile tb n f c) k.freshOpenFile tb' n' → tb' = tb ∧ n' = n := by
  intro tb' n' ⟨tbl, e, tab, at_, eq⟩
  rw [install_table] at tab
  by_cases same : tb' = tb
  · rw [ite_eq_left_of_eq_true _ _ (eq_true same)] at tab
    obtain ⟨old, oldAt, rfl⟩ := Option.map_eq_some_iff.mp tab
    rw [descriptors_insert] at at_
    by_cases hn : n' = n
    · exact ⟨same, hn⟩
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hn)] at at_
      exact (VM.descriptor_ne_freshOpenFile oldAt at_ eq).elim
  · rw [ite_eq_right_of_eq_false _ _ (eq_false same)] at tab
    exact (VM.descriptor_ne_freshOpenFile tab at_ eq).elim

theorem install_new {k : KernelData} {tb n f c p} (_target : f.target = .pipe p) (_writable : f.Writable)
    (none_ : ∀ id, ¬ WriterOn k p id) : SoleWriter (k.installOpenFile tb n f c) p := by
  have only : ∀ id, WriterOn (k.installOpenFile tb n f c) p id → id = k.freshOpenFile := by
    intro id ⟨g, got, tg, wg⟩
    rw [install_get] at got
    by_cases eq : id = k.freshOpenFile
    · exact eq
    · rw [ite_eq_right_of_eq_false _ _ (eq_false eq)] at got
      exact (none_ id ⟨g, got, tg, wg⟩).elim
  refine ⟨fun a b wa wb => (only a wa).trans (only b wb).symm, ?_⟩
  intro id w tb1 n1 tb2 n2 s1 s2
  obtain rfl := only id w
  obtain ⟨rfl, rfl⟩ := install_fresh_slot _ _ s1
  obtain ⟨rfl, rfl⟩ := install_fresh_slot _ _ s2
  exact ⟨rfl, rfl⟩

/-! ## The pair -/

theorem none_sole {k : KernelData} {p} (none_ : ∀ id, ¬ WriterOn k p id) : SoleWriter k p :=
  ⟨fun a _ wa => (none_ a wa).elim, fun id w => (none_ id w).elim⟩

/-- `pipe2`'s installations keep every other pipe's sole writer and give the fresh pipe one. -/
theorem pair_sole (k : KernelData) (tb : FileTableId) (rd wr : Nat) (b : BackingStore) (p : PipeId)
    (unnamed : ∀ id f, k.openFiles.openFiles.get? id = some f → f.target ≠ .pipe k.freshPipe)
    (old : p ≠ k.freshPipe → SoleWriter k p) : SoleWriter (installPair k tb rd wr b) p := by
  let k1 : KernelData := {k with backing := b}
  let r : OpenFile := ⟨.pipe k.freshPipe, 0, Syscalls.Files.OpenFlags.O_RDONLY⟩
  let w : OpenFile := ⟨.pipe k.freshPipe, 0, Syscalls.Files.OpenFlags.O_WRONLY⟩
  let first := k1.installOpenFile tb rd r true
  change SoleWriter {(first.installOpenFile tb wr w true) with pipes := k.pipes.insert k.freshPipe {}} p
  suffices key : SoleWriter (first.installOpenFile tb wr w true) p from
    SoleWriter.of_kept (k := first.installOpenFile tb wr w true) (Kept.of_eq rfl rfl) key
  by_cases fresh : p = k.freshPipe
  · subst fresh
    have rNot : ¬ (r.target = .pipe k.freshPipe ∧ r.Writable) := fun ⟨_, wr'⟩ => by
      simp only [r, OpenFile.Writable, OpenFile.hasFlag] at wr'
      revert wr'; decide
    have none1 : ∀ id, ¬ WriterOn k1 k.freshPipe id :=
      fun id ⟨f, got, target, _⟩ => unnamed id f got target
    have wW : w.Writable := by simp only [w, OpenFile.Writable, OpenFile.hasFlag]; decide
    exact install_new rfl wW (install_none rNot none1)
  · have sole1 : SoleWriter k1 p := SoleWriter.of_kept (k := k) (Kept.of_eq rfl rfl) (old fresh)
    have other : ∀ g : OpenFile, g.target = .pipe k.freshPipe → ¬ (g.target = .pipe p ∧ g.Writable) :=
      fun g tg ⟨tp, _⟩ => fresh (by rw [tg] at tp; cases tp; rfl)
    exact install_keep (other w rfl) (install_keep (other r rfl) sole1)

end ProvableZdr.Gate.Proof.Sub.HandlerWalks
