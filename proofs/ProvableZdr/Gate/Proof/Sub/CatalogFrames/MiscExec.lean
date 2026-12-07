import ProvableZdr.Gate.Proof.Sub.CatalogFrames.MiscLeaves
import ProvableZdr.Gate.Proof.Sub.CatalogFrames.TtyStages
import ProvableZdr.Gate.Proof.Sub.CatalogFrames.SnRows
import ProvableZdr.Gate.Proof.Machine.Quiet.ResumeInodes
import ProvableZdr.Gate.Proof.Machine.Quiet.TaskRelease

/-! # The frame of `execve` (59)

`execve` keeps the files (`{ files := false }`). Before the point of no return it only reads
(the path, the executable's lookup, argv and envp, the loader's answers) and marks the caller;
then it ends the other threads (`Exit.beginThread`, `runPeerSchedule`'s exit stages) and completes
(`Execve.complete`): a loader death, or the release of the old memory and descriptions and the
install of the loader's image in a fresh space on fresh backing.

The main proof's `ExitEffects` proves that the exit stages and the completion are chains of `Edit`s; each
`Edit` keeps the tree, the file bytes and the absence of KVM objects, and keeps the pages sealed
(`sn_of_edit`): the install through `sealed_installImage` (all five fields of `FilePagesSealed`,
`unshared` included, hold for the image's space) and `image_reads_below`, a task's release
through the release fold (`released_task_sn`, as `released_task_files` without the KVM premise).
The tty half uses `TtyExit` (`TtyStages`). -/

namespace ProvableZdr.Gate.Proof.Sub.CatalogFrames
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls
open ProvableZdr.Gate.Proof.Quiet ProvableZdr.Gate.Proof.Quiet.Handlers ProvableZdr.Gate.Proof.Quiet.Handlers.Walk
open ProvableZdr.Gate.Proof.KernelFrame

set_option maxRecDepth 8000

/-! ## Exit and exec edits keep the files -/

/-- A departed task's release, as `released_task_files`: each step is an `OpenRelease`, a
retained backing read, or a dropped space. -/
theorem released_task_sn {k u : KernelData} {t es} (ran : k.releaseDepartedE [t] = .ok (u, es)) :
    SN k u := by
  apply KernelFrame.release_fold (A := SN k) (old := SN.refl k) (ran := ran)
  constructor
  · intro v h id f
    exact h.trans (SN.of_release .of_fields)
  · rintro v h time last (rfl | rfl)
    · exact h.trans (SN.of_release .of_fields)
    · refine h.trans ⟨fun sealed => ⟨⟨rfl, ?_⟩, sealed.same rfl rfl rfl⟩, fun free => ⟨free.files, free.vms⟩⟩
      intro pb used off bound
      exact KernelFrame.retain_referenced_read (k := {v with time}) (.inl used) bound
  · rintro v fd h ⟨last, events⟩ result
    exact h.trans (SN.of_release (.releaseOpenFileChecked result))
  · rintro v fd h ⟨last, events⟩ result
    exact h.trans (SN.of_release (.releaseOpenFile result))
  · intro v h task sp ft fs spaces _ _
    rcases spaces with rfl | ⟨rfl, _⟩
    · exact h.trans (SN.of_release .of_fields)
    · refine h.trans ⟨fun sealed => ⟨⟨rfl, fun _ _ _ _ => rfl⟩, sealed.of_spaces rfl rfl ?_⟩,
        fun free => ⟨free.files, free.vms⟩⟩
      intro id space found
      simp only [KernelData.space?, Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_erase] at found ⊢
      split at found <;> first | contradiction | exact found

/-- Every exit or exec edit keeps the files, the sealed pages and the absence of KVM objects. -/
theorem sn_of_edit {k u : KernelData} (e : ExitEffects.Edit k u) : SN k u := by
  induction e with
  | tables eq =>
    simp only [ExitNotify.resources, Prod.mk.injEq] at eq
    obtain ⟨_, fs, back, spaces, _, opened, vm⟩ := eq
    exact SN.of_fields fs back spaces (by rw [opened]) (by rw [vm])
  | stores h => exact SN.of_stores h
  | release ran => exact released_task_sn ran
  | install layout exe input choice file sid fs back spaces opened kvm _ =>
    refine ⟨fun sealed => ⟨⟨fs, fun p used off bound => ?_⟩,
      sealed_installImage sealed layout exe input choice file.1 file.2 sid fs back spaces⟩,
      fun free => ⟨by simpa only [opened] using free.files, by rw [kvm]; exact free.vms⟩⟩
    rw [back]
    exact image_reads_below layout exe input choice _ file.1 file.2 (sealed.allocated p used) bound
  | trans _ _ a b => exact a.trans b

theorem from_snEdit {k : KernelData} {α : Type} {op : SysM α}
    (h : ∀ base, ExitEffects.Keeps base op) : From SN k op := by
  intro ctx last v prior ran
  exact prior.trans (sn_of_edit (h ctx.kernel (ctx := ctx) (.tables rfl) ran))

macro_rules
  | `(tactic| hwalk_lemma) => `(tactic| first
    | with_reducible exact from_snEdit (fun b => ExitEffects.stages b _ _ _)
    | with_reducible exact from_snEdit (fun b => ExitEffects.execComplete b _))

/-! ## The other threads' exit start, and the pending exec -/

theorem resources_foldl {α : Type} (f : KernelData → α → KernelData)
    (hf : ∀ k a, ExitNotify.resources (f k a) = ExitNotify.resources k) (l : List α) (k : KernelData) :
    ExitNotify.resources (l.foldl f k) = ExitNotify.resources k := by
  induction l generalizing k with
  | nil => rfl
  | cons a l ih => exact (ih _).trans (hf k a)

theorem SN.foldPending {α : Type} (f : KernelData → α → KernelData)
    (hf : ∀ k a, ExitNotify.resources (f k a) = ExitNotify.resources k) (l : List α) (k : KernelData)
    (tid : Tid) (work : PendingExec) :
    SN k (let k' := l.foldl f k; { k' with pendingExecs := k'.pendingExecs.insert tid work }) :=
  sn_of_edit (.tables (resources_foldl f hf l k))

theorem TtyKept.foldPending {α : Type} (f : KernelData → α → KernelData)
    (hf : ∀ k a, ExitNotify.resources (f k a) = ExitNotify.resources k) (l : List α) (k : KernelData)
    (tid : Tid) (work : PendingExec) :
    TtyKept k (let k' := l.foldl f k; { k' with pendingExecs := k'.pendingExecs.insert tid work }) := by
  have same := resources_foldl f hf l k
  simp only [ExitNotify.resources, Prod.mk.injEq] at same
  exact TtyKept.of_ttys same.1

macro_rules
  | `(tactic| hwalk_leaf) => `(tactic| first
    | ((with_reducible show SN _ _);
        exact SN.foldPending _ (fun _ x => by rcases x with ⟨_, _⟩; exact ExitEffects.beginThread _ _ _ _ _) _ _ _ _)
    | ((with_reducible show TtyKept _ _);
        exact TtyKept.foldPending _ (fun _ x => by rcases x with ⟨_, _⟩; exact ExitEffects.beginThread _ _ _ _ _) _ _ _ _))

/-! ## Readers in `ExceptT` -/

section Readers
variable {R : KernelData → KernelData → Prop} [Pre R]

omit [Pre R] in
theorem from_exceptMk {ε α : Type} {k : KernelData} {x : SysM (Except ε α)} (h : From R k x) :
    From R k (α := Except ε α) (ExceptT.mk x : ExceptT ε SysM α) := h

theorem from_exceptForIn {ε α β : Type} {k : KernelData} (xs : List α) (init : β)
    (f : α → β → ExceptT ε SysM (ForInStep β))
    (hf : ∀ a b, From R k (α := Except ε (ForInStep β)) (f a b)) :
    From R k (α := Except ε β) (forIn xs init f : ExceptT ε SysM β) := by
  induction xs generalizing init with
  | nil => rw [List.forIn_nil]; exact from_exceptPure _
  | cons x xs ih =>
    rw [List.forIn_cons]
    refine from_exceptBind (hf x init) (fun s => ?_)
    cases s with
    | done b => exact from_exceptPure _
    | yield b => exact ih b

macro_rules
  | `(tactic| hwalk_lemma) => `(tactic| first
    | with_reducible refine from_exceptMk ?_
    | with_reducible refine from_exceptForIn _ _ _ (fun _ _ => ?_))

set_option maxHeartbeats 2000000 in
theorem from_pointersLoop {k : KernelData} (fuel : Nat) (address : Nat) (reversed : List Nat) :
    From R k (α := Except Errno (List Nat))
      ((privconst% LinuxUser.Syscalls.Execve LinuxUser.Syscalls.Execve.pointers.loop) fuel address reversed) := by
  induction fuel generalizing address reversed with
  | zero =>
    run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
      `LinuxUser.Syscalls.Execve `LinuxUser.Syscalls.Execve.pointers.loop))))
    repeat' (first | exact From.ret (R := R) _ | jwalk)
  | succ n ih =>
    run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
      `LinuxUser.Syscalls.Execve `LinuxUser.Syscalls.Execve.pointers.loop))))
    repeat' (first | exact ih _ _ | exact From.ret (R := R) _ | jwalk)

macro_rules
  | `(tactic| hwalk_lemma) => `(tactic| with_reducible exact from_pointersLoop _ _ _)

omit [Pre R] in
/-- A step that keeps the kernel (`LinuxLemmas.Execve.Reads`) keeps any `From R k`. -/
private theorem from_reads {k : KernelData} {α : Type} {op : SysM α}
    (reads : LinuxLemmas.Execve.Reads op) : From R k op :=
  fun prior ran => by rw [reads ran]; exact prior

omit [Pre R] in
/-- The argument copy only reads (`LinuxLemmas.Execve.reads_input`). -/
theorem from_execInput {k : KernelData} (path : List UInt8) (argv envp limit : Nat)
    (mayFail : Nat → Bool) :
    From R k (ExceptT.run
      ((privconst% LinuxUser.Syscalls.Execve LinuxUser.Syscalls.Execve.input) path argv envp limit
        mayFail)) :=
  from_reads (LinuxLemmas.Execve.reads_input path argv envp limit mayFail)

omit [Pre R] in
/-- The executable's open only reads (`LinuxLemmas.Execve.reads_openExecutable`). -/
theorem from_openExecutable {k : KernelData} (path : List UInt8)
    (interpreter : Option (Option Errno)) :
    From R k (ExceptT.run
      ((privconst% LinuxUser.Syscalls.Execve LinuxUser.Syscalls.Execve.openExecutable) path
        interpreter)) :=
  from_reads (LinuxLemmas.Execve.reads_openExecutable path interpreter)

macro_rules
  | `(tactic| hwalk_lemma) => `(tactic| first
    | with_reducible exact from_execInput _ _ _ _ _
    | with_reducible exact from_openExecutable _ _
    | with_reducible exact from_reads (LinuxLemmas.Execve.Reads.peerOrderFrom _ _ _ _ _))

end Readers

/-! ## The peer schedule and the handler -/

set_option maxHeartbeats 4000000 in
theorem tk_runPeerSchedule c p :
    Walk.Act TtyKept ((privconst% LinuxUser.Syscalls.Execve LinuxUser.Syscalls.Execve.runPeerSchedule) c p) :=
  Walk.Act.of_from fun _ => by repeat' jwalk

set_option maxHeartbeats 4000000 in
theorem sn_runPeerSchedule c p :
    Walk.Act SN ((privconst% LinuxUser.Syscalls.Execve LinuxUser.Syscalls.Execve.runPeerSchedule) c p) :=
  Walk.Act.of_from fun _ => by repeat' jwalk

macro_rules
  | `(tactic| hwalk_lemma) => `(tactic| first
    | with_reducible exact Walk.From.of_act (tk_runPeerSchedule _ _)
    | with_reducible exact Walk.From.of_act (sn_runPeerSchedule _ _))

set_option maxHeartbeats 8000000 in
theorem tk_execve a : Walk.Act TtyKept (Execve.execute a) :=
  Walk.Act.of_from fun _ => by unfold Execve.execute; repeat' jwalk

set_option maxHeartbeats 8000000 in
theorem sn_execve a : Walk.Act SN (Execve.execute a) :=
  Walk.Act.of_from fun _ => by unfold Execve.execute; repeat' jwalk

theorem frame_59 : HandlerFrame 59 (fun raw => growingStacks (Execve.execute raw)) :=
  handlerFrame_of_sn rfl (fun _ => tty_growing (tk_execve _)) (fun _ => sn_growing (sn_execve _))

end ProvableZdr.Gate.Proof.Sub.CatalogFrames
