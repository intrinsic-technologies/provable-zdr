import ProvableZdr.Gate.Proof.Files.ReleaseTables

namespace ProvableZdr.Gate.Proof.Files
open Spec Spec.Gate LinuxUser

private class HasKernel (α : Type) where
  kernel : α → KernelData

private instance : HasKernel KernelData := ⟨id⟩
private instance : HasKernel (KernelData × List Event) := ⟨Prod.fst⟩
private instance : HasKernel (List Event × KernelData) := ⟨Prod.snd⟩
private instance {α} : HasKernel (MProd α KernelData) := ⟨MProd.snd⟩
private instance {α} : HasKernel (MProd KernelData α) := ⟨MProd.fst⟩
private instance {α} [HasKernel α] : HasKernel (ForInStep α) :=
  ⟨fun x => match x with | .done a | .yield a => HasKernel.kernel a⟩

private def safe {α} [HasKernel α] (fs : FileSystem) (a : α) : Prop :=
  OnlyVsockSockets (HasKernel.kernel a) ∧ (HasKernel.kernel a).fileSystem = fs

private def safeResult (fs : FileSystem) {ε α : Type} [HasKernel α] (x : Except ε α) : Prop :=
  ∀ a, x = .ok a → safe fs a

private theorem safePure {fs : FileSystem} {ε α} [HasKernel α] {a : α} (ok : safe fs a) :
    safeResult fs (pure a : Except ε α) := by intro _ h; cases h; exact ok

private theorem safeThrow {fs : FileSystem} {ε α} [HasKernel α] (e : ε) :
    safeResult fs (throw e : Except ε α) := by intro _ h; cases h

private theorem safeBind {fs : FileSystem} {ε α β} [HasKernel α] [HasKernel β] {x : Except ε α}
    {f : α → Except ε β} (one : safeResult fs x)
    (two : ∀ a, safe fs a → safeResult fs (f a)) : safeResult fs (x >>= f) := by
  intro b ran
  cases v : x with
  | error err => rw [v] at ran; contradiction
  | ok a => rw [v] at ran; exact two a (one _ v) b ran

private theorem safeLoop {fs : FileSystem} {ε α β} [HasKernel β] (items : List α) {b : β}
    {f : α → β → Except ε (ForInStep β)} (old : safe fs b)
    (run : ∀ i a, safe fs a → safeResult fs (f i a)) :
    safeResult fs (forIn items b f) := by
  induction items generalizing b with
  | nil => simp only [List.forIn_nil]; exact safePure old
  | cons x xs ih =>
    rw [List.forIn_cons]
    apply safeBind (run x b old)
    rintro (z | z) safe
    · exact safePure safe
    · exact ih safe

private theorem file {fs : FileSystem} {k : KernelData} (fd : OpenFileId) (old : safe fs k) :
    safe fs (k.releaseOpenFile fd) :=
  ⟨(release_file_survivors k fd).protocols old.1, (release_file_tree k fd).trans old.2⟩

private theorem checked {fs : FileSystem} {k : KernelData} (fd : OpenFileId) (old : safe fs k) :
    safeResult fs (k.releaseOpenFileChecked fd) := by
  intro u ok
  obtain ⟨-, rfl⟩ := KernelData.releaseOpenFileChecked_ok ok
  exact file fd old

/-- Release of a departing task's file table, held waits and driver mappings
preserves the inode tree and the VSOCK family of surviving sockets, both at exit and exec. -/
theorem release_departed_safe {k u : KernelData} {tasks}
    (old : OnlyVsockSockets k) (ran : k.releaseDeparted tasks = .ok u) :
    OnlyVsockSockets u ∧ u.fileSystem = k.fileSystem := by
  have initial : safe k.fileSystem k := ⟨old,rfl⟩
  apply (show safeResult k.fileSystem (k.releaseDeparted tasks) from ?_) u ran
  unfold KernelData.releaseDeparted
  repeat' first
    | assumption
    | (apply checked <;> assumption)
    | (apply file <;> assumption)
    | apply safeThrow
    | (apply safePure <;> assumption)
    | (apply safePure; exact file _ (by assumption))
    | (refine safeLoop _ ?_ (fun item accumulator h => ?_))
    | (refine safeBind ?_ (fun result h => ?_))
    | dsimp only
    | split

theorem release_departed_tables {k u : KernelData} {tasks es}
    (old : OnlyVsockSockets k) (ran : k.releaseDepartedE tasks = .ok (u,es)) :
    OnlyVsockSockets u ∧ u.fileSystem = k.fileSystem :=
  release_departed_safe old (KernelData.releaseDepartedE_ok ran).1

theorem release_departed_protocols {k u : KernelData} {tasks es}
    (old : OnlyVsockSockets k) (ran : k.releaseDepartedE tasks = .ok (u,es)) : OnlyVsockSockets u :=
  (release_departed_tables old ran).1

end ProvableZdr.Gate.Proof.Files
