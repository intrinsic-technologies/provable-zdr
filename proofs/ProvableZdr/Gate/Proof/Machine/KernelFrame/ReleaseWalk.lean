import ProvableZdr.Gate.Proof.Machine.ChildExit

namespace ProvableZdr.Gate.Proof.KernelFrame
open Spec Spec.Gate LinuxUser LinuxUserProofs Released

/-- Primitive operations used when releasing a departing task. Address spaces and descriptor
tables are erased only after the kernel tests whether a live task still holds the resource. The
releases are the old-shape `releaseOpenFileCheckedE` and `releaseOpenFileE` (`LinuxLemmas.Close`). -/
structure ReleaseRules (base : KernelData) (A : KernelData → Prop) : Prop where
  table : ∀ {k : KernelData}, A k → ∀ id f, A (k.modifyFileTable id f)
  finalize : ∀ {k : KernelData}, A k → ∀ time last, (last = {k with time} ∨
    last = (privconst% LinuxUser.ProcessExit LinuxUser.KernelData.retainBacking) {k with time}) → A last
  checked : ∀ {k : KernelData} fd, A k → Holds A (k.releaseOpenFileCheckedE fd)
  unchecked : ∀ {k : KernelData} fd, A k → Holds A (k.releaseOpenFileE fd)
  erase : ∀ {k : KernelData}, A k → ∀ (t : Task) (sp ft fs),
    (sp = k.spaces ∨ (sp = k.spaces.erase t.space ∧
      ((live base).any (fun p => p.2.space == t.space)) = false)) →
    (ft = k.fileTables ∨ (ft = k.fileTables.erase t.fileTable ∧
      ((live base).any (fun p => p.2.fileTable == t.fileTable)) = false)) →
    (fs = k.fsContexts ∨ (fs = k.fsContexts.erase t.fsContext ∧
      ((live base).any (fun p => p.2.fsContext == t.fsContext)) = false)) →
    A {k with spaces := sp, fileTables := ft, fsContexts := fs}

/-- After resource-table erasure the kernel only releases references and finalizes backing. -/
structure ReleaseAfter (A : KernelData → Prop) : Prop where
  checked : ∀ {k : KernelData} fd, A k → Holds A (k.releaseOpenFileCheckedE fd)
  unchecked : ∀ {k : KernelData} fd, A k → Holds A (k.releaseOpenFileE fd)
  finalize : ∀ {k : KernelData}, A k → ∀ time last, (last = {k with time} ∨
    last = (privconst% LinuxUser.ProcessExit LinuxUser.KernelData.retainBacking) {k with time}) → A last

theorem ReleaseRules.after {base A} (rules : ReleaseRules base A) : ReleaseAfter A :=
  ⟨rules.checked, rules.unchecked, rules.finalize⟩

/-- The new pin's checked release, from the old-shape rule. -/
theorem ReleaseAfter.checkedNew {A} (rules : ReleaseAfter A) {k : KernelData} (fd) (old : A k) :
    Holds A (k.releaseOpenFileChecked fd) :=
  fun u ran => rules.checked fd old _ (KernelData.releaseOpenFileCheckedE_of_ok ran)

/-- The new pin's pure release, from the old-shape rule. -/
theorem ReleaseAfter.uncheckedNew {A} (rules : ReleaseAfter A) {k : KernelData} (fd) (old : A k) :
    A (k.releaseOpenFile fd) :=
  rules.unchecked fd old _ rfl

local macro "release_keys" : tactic => `(tactic| first
  | exact .inl rfl
  | exact .inr ⟨rfl, (Bool.not_eq_true' _).mp (by assumption)⟩)

/-- The last private address space is erased in a nonterminal kernel. This guard
uses the resource owners recorded at the beginning of release. -/
def EraseSpace (k : KernelData) (task : Task) : Prop :=
  (live k).isEmpty = false ∧ ((live k).any (fun p => p.2.space == task.space)) = false

local macro "release_guard" : tactic => `(tactic|
  first | exact fun _ => rfl | (rintro ⟨nonempty, absent⟩; simp_all [Released.live]))

/-- `releaseDeparted` erases resources before editing the departing task's descriptor table, so
these legacy descriptor-table rules are unused. -/
structure ReleaseBefore (task : Task) (A : KernelData → Prop) : Prop where
  table : ∀ {k : KernelData}, A k → ∀ f, A (k.modifyFileTable task.fileTable f)
  checked : ∀ {k : KernelData} fd, A k → Holds A (k.releaseOpenFileCheckedE fd)

/-- The two old modifications to the departing table (unused on the new pin, as above). -/
structure ReleaseTableOps (task : Task) (A : KernelData → Prop) : Prop where
  erase : ∀ {k : KernelData}, A k → ∀ fd, A (k.modifyFileTable task.fileTable (·.erase fd))
  abandon : ∀ {k : KernelData} {table fd}, A k →
    (k.fileTable? task.fileTable).bind (·.abandonReservation fd) = some table →
    A (k.modifyFileTable task.fileTable (fun _ => table))
  checked : ∀ {k : KernelData} fd, A k → Holds A (k.releaseOpenFileCheckedE fd)

set_option maxHeartbeats 1600000 in
/-- The release of one departing task. A terminal kernel (no live task) is returned as it was;
otherwise the departing task's unshared table, space and fs context are erased (`cut`), and then
its descriptions are released and the backing finalized (`post`). -/
theorem release_table_ops_fold {k u : KernelData} {A B : KernelData → Prop} {task es}
    (_pre : ReleaseTableOps task A) (post : ReleaseAfter B) (old : A k)
    (cut : ∀ {g : KernelData}, A g → ∀ sp ft fs,
      (sp = g.spaces ∨ (sp = g.spaces.erase task.space ∧ ((live k).any (fun p => p.2.space == task.space)) = false)) →
      (ft = g.fileTables ∨ (ft = g.fileTables.erase task.fileTable ∧ ((live k).any (fun p => p.2.fileTable == task.fileTable)) = false)) →
      (fs = g.fsContexts ∨ (fs = g.fsContexts.erase task.fsContext ∧ ((live k).any (fun p => p.2.fsContext == task.fsContext)) = false)) →
      (EraseSpace k task → sp = g.spaces.erase task.space) →
      B {g with spaces := sp, fileTables := ft, fsContexts := fs})
    (ran : k.releaseDepartedE [task] = .ok (u, es)) : B u := by
  obtain ⟨ran, -⟩ := KernelData.releaseDepartedE_ok ran
  suffices result : Holds B (k.releaseDeparted [task]) from result u ran
  unfold KernelData.releaseDeparted
  simp only [List.forIn_cons, List.forIn_nil]
  repeat' first
    | (apply holdsPure; assumption)
    | (apply holdsPure
       exact cut old k.spaces k.fileTables k.fsContexts (.inl rfl) (.inl rfl) (.inl rfl) (by release_guard))
    | apply holdsThrowBind | apply holdsThrow
    | (apply holdsPure; exact post.uncheckedNew _ (by assumption))
    | (apply post.checkedNew; assumption)
    | (refine holdsLoop _ ?_ (fun item acc h => ?_)
       first
        | assumption
        | exact cut old _ _ _ (by release_keys) (by release_keys) (by release_keys) (by release_guard))
    | (apply holdsPure
       have prev := ‹B (HasKernel.kernel (_ : KernelData))›
       exact post.finalize prev _ _ (by first | exact .inl rfl | exact .inr rfl))
    | (refine holdsBind ?_ (fun result h => ?_))
    | split

theorem release_table_fold {k u : KernelData} {A B : KernelData → Prop} {task es}
    (pre : ReleaseBefore task A) (post : ReleaseAfter B) (old : A k)
    (cut : ∀ {g : KernelData}, A g → ∀ sp ft fs,
      (sp = g.spaces ∨ (sp = g.spaces.erase task.space ∧ ((live k).any (fun p => p.2.space == task.space)) = false)) →
      (ft = g.fileTables ∨ (ft = g.fileTables.erase task.fileTable ∧ ((live k).any (fun p => p.2.fileTable == task.fileTable)) = false)) →
      (fs = g.fsContexts ∨ (fs = g.fsContexts.erase task.fsContext ∧ ((live k).any (fun p => p.2.fsContext == task.fsContext)) = false)) →
      (EraseSpace k task → sp = g.spaces.erase task.space) →
      B {g with spaces := sp, fileTables := ft, fsContexts := fs})
    (ran : k.releaseDepartedE [task] = .ok (u, es)) : B u :=
  release_table_ops_fold ⟨fun h _ => pre.table h _, fun h _ => pre.table h _, pre.checked⟩
    post old cut ran

theorem release_fold_to {k u : KernelData} {A B : KernelData → Prop} {task es}
    (pre : ReleaseRules k A) (post : ReleaseAfter B) (old : A k)
    (cut : ∀ {g : KernelData}, A g → ∀ sp ft fs,
      (sp = g.spaces ∨ (sp = g.spaces.erase task.space ∧ ((live k).any (fun p => p.2.space == task.space)) = false)) →
      (ft = g.fileTables ∨ (ft = g.fileTables.erase task.fileTable ∧ ((live k).any (fun p => p.2.fileTable == task.fileTable)) = false)) →
      (fs = g.fsContexts ∨ (fs = g.fsContexts.erase task.fsContext ∧ ((live k).any (fun p => p.2.fsContext == task.fsContext)) = false)) →
      (EraseSpace k task → sp = g.spaces.erase task.space) →
      B {g with spaces := sp, fileTables := ft, fsContexts := fs})
    (ran : k.releaseDepartedE [task] = .ok (u, es)) : B u :=
  release_table_fold ⟨fun h f => pre.table h task.fileTable f, pre.checked⟩
    post old cut ran

set_option maxHeartbeats 1200000 in
theorem release_fold {k u : KernelData} {A : KernelData → Prop} {task es}
    (rules : ReleaseRules k A) (old : A k) (ran : k.releaseDepartedE [task] = .ok (u, es)) : A u :=
  release_fold_to rules rules.after old (fun h _ _ _ sp ft fs _ => rules.erase h task _ _ _ sp ft fs) ran

end ProvableZdr.Gate.Proof.KernelFrame
