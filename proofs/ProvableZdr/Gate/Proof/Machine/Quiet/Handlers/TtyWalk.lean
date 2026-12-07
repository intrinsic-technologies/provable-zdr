import ProvableZdr.Gate.Proof.Machine.Quiet.Handlers.Walk
import ProvableZdr.Gate.Proof.Machine.Quiet.TtySteps
import ProvableZdr.Gate.Proof.Machine.Quiet.FileRelease

/-! # Walking a handler for the tty output

`TtyKept` is a preorder. A kernel update keeps it when it leaves `ttys` alone, or modifies one tty
by a function that keeps the output (`Tty.readInput`, `Tty.setTermios`). The only other writer of
a tty's output is `Tty.writeOutput`, which only `write` and `writev` call. -/

namespace ProvableZdr.Gate.Proof.Quiet.Handlers
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls
open ProvableZdr.Gate.Proof.Quiet.Handlers.Walk

instance : Pre TtyKept := ⟨TtyKept.refl, fun ab bc => ab.trans bc⟩

theorem TtyKept.modifyTty (k : KernelData) (id : TtyId) (f : Tty → Tty)
    (keep : ∀ t, (f t).output = t.output) : TtyKept k (k.modifyTty id f) := by
  intro t
  simp only [KernelData.tty?, KernelData.modifyTty, Std.TreeMap.get?_eq_getElem?,
    Std.TreeMap.getElem?_modify]
  by_cases he : id = t
  · subst t
    simp only [Nat.compare_eq_eq.mpr rfl, ite_true]
    cases k.ttys[id]? with
    | none => rfl
    | some x => exact congrArg some (keep x)
  · have hne : compare id t ≠ .eq := fun hc => he (Nat.compare_eq_eq.mp hc)
    simp [hne]

/-- `TtyKept` for a kernel update whose `ttys` field is the old one. -/
theorem TtyKept.same {k u : KernelData} (h : u.ttys = k.ttys) : TtyKept k u := TtyKept.of_ttys h

/-! ## Kernel operations with recursion -/

theorem TtyKept.copyFilePage_eq {k u : KernelData} {sid page} (h : k.copyFilePage sid page = some u) :
    TtyKept k u := by
  unfold KernelData.copyFilePage at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨sp, _, ⟨mapping, b⟩, _, eq⟩ := h
  cases eq
  exact TtyKept.same rfl

theorem TtyKept.copyFilePage (k : KernelData) (sid page) :
    TtyKept k ((k.copyFilePage sid page).getD k) := by
  cases h : k.copyFilePage sid page with
  | none => exact TtyKept.refl k
  | some u => exact TtyKept.copyFilePage_eq h

theorem TtyKept.copyFilePages (k : KernelData) (sid address count) :
    TtyKept k (k.copyFilePages sid address count) := by
  have go (page pages : Nat) (base : KernelData) :
      TtyKept base (KernelData.copyFilePages.go sid base page pages) := by
    induction pages generalizing page base with
    | zero => exact TtyKept.refl _
    | succ _ ih =>
      rw [KernelData.copyFilePages.go]
      repeat' first | exact TtyKept.refl _ | exact (TtyKept.copyFilePage _ _ _).trans (ih _ _) | split
  unfold KernelData.copyFilePages
  split <;> first | exact TtyKept.refl _ | apply go

theorem TtyKept.copyToUser {k u : KernelData} {addr bytes} (ok : k.copyToUser addr bytes = some u) :
    TtyKept k u := by
  unfold KernelData.copyToUser at ok
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at ok
  obtain ⟨task, _, space, _, b, _, rfl⟩ := ok
  exact (TtyKept.copyFilePages k task.space addr bytes.length).trans (TtyKept.same rfl)

theorem TtyKept.failedStore (k : KernelData) (addr n) : TtyKept k (k.failedStore addr n) := by
  unfold KernelData.failedStore
  split <;> try exact TtyKept.refl _
  split <;> try exact TtyKept.refl _
  dsimp only
  split <;> try exact TtyKept.refl _
  apply List.foldlRecOn (motive := TtyKept k) _ _ (TtyKept.refl _)
  exact fun state prev page _ => prev.trans (TtyKept.copyFilePage state _ page)

/-! ## Releases (`OpenRelease`) -/

theorem TtyKept.releaseOpenFile {k u : KernelData} {file es}
    (ok : k.releaseOpenFileE file = .ok (u, es)) : TtyKept k u :=
  TtyKept.same (OpenRelease.releaseOpenFile ok).ttys
theorem TtyKept.releaseOpenFileChecked {k u : KernelData} {file es}
    (ok : k.releaseOpenFileCheckedE file = .ok (u, es)) : TtyKept k u :=
  TtyKept.same (OpenRelease.releaseOpenFileChecked ok).ttys
theorem TtyKept.releaseOpenFilesChecked {k u : KernelData} {files es}
    (ok : k.releaseOpenFilesChecked files = .ok (u, es)) : TtyKept k u :=
  TtyKept.same (OpenRelease.releaseOpenFilesChecked ok).ttys

/-- A leaf `TtyKept a u` where an equation `f m … = some/ok (… u …)` produced `u`. -/
macro "tty_eq" t:term : tactic =>
  `(tactic| with_reducible refine TtyKept.trans ?_ ($t (by with_reducible assumption)))

/-- Close `u.ttys = k.ttys` by unfolding `u`. -/
macro "ttys_eq" : tactic => `(tactic| repeat' ((try dsimp only) <;> first
  | with_reducible rfl
  | split
  | hunfold_lhs))

/-- The relation-specific closers for `TtyKept k u`. -/
macro "tty_base" : tactic => `(tactic| first
  | with_reducible exact TtyKept.refl _
  | tty_eq TtyKept.copyToUser
  | tty_eq TtyKept.copyFilePage_eq
  | tty_eq TtyKept.releaseOpenFile
  | tty_eq TtyKept.releaseOpenFileChecked
  | tty_eq TtyKept.releaseOpenFilesChecked
  | with_reducible exact TtyKept.copyFilePage _ _ _
  | with_reducible exact TtyKept.copyFilePages _ _ _ _
  | with_reducible exact TtyKept.failedStore _ _ _
  | (with_reducible refine TtyKept.modifyTty _ _ _ (fun _ => ?_); with_reducible rfl)
  | (refine TtyKept.same ?_; ttys_eq; done))

/-- Close `TtyKept k u` by unfolding the update. -/
macro "tty_leaf" : tactic => `(tactic| repeat' ((try dsimp only) <;> first
  | tty_base
  | (intros; injections; subst_vars; done)
  | (intros; injections; subst_vars; tty_base)
  | owalk
  | split
  | hunfold
  | ktrans
  | eq_route))

macro_rules | `(tactic| hwalk_leaf) => `(tactic| (tty_leaf; done))

end ProvableZdr.Gate.Proof.Quiet.Handlers
