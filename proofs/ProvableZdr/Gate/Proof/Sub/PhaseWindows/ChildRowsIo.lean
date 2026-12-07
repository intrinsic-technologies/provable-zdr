import ProvableZdr.Gate.Proof.Sub.PhaseWindows.ExactIODispatch
import ProvableZdr.Gate.Proof.Sub.PhaseWindows.ChildRowsPhase
import ProvableZdr.Gate.Census.IdleScrub

/-!
# PID 1's exact phase across a child's I/O rows (`ChildIoPhase`)

The copied I/O walk (`ExactIODispatch.lean`, over the narrowed `ExactWalk.BodyProperty`) runs with
`ExactOff origin`: PID 1's phase equals its phase at the call's source and PID 1 is not current.
This is `OffParent` (`Sub/KfFields/ParentRawIO.lean:7-30`) with `WaitBack` strengthened
to `PhaseEq`. The narrowed `fatal` hook (a fatal `SIGPIPE` exits the caller's own group, never
namespace init's) keeps the exact phase (`phase_group_exit`).
-/

namespace ProvableZdr.Gate.Proof.Sub.PhaseWindows
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls KernelFrame Walk
open Sub.KfFields.ParentRaw (PhaseEq)

/-- A group exit of a group other than namespace init's keeps PID 1's phase. The member census
is a Adapted from the commit step of `Census.phaseExact_fatal_with_peer` (Census/IdleScrub.lean:150-170). -/
theorem phase_group_exit {k : KernelData} {pid proc status} (other : pid ≠ .namespaceInit)
    (init : ∃ t, k.task? pid1 = some t ∧ t.process = .namespaceInit) :
    PhaseEq k (VM.startGroupExitMembers k pid proc status (k.threadsInOrder pid)) := by
  have allOther : ∀ p ∈ k.threadsInOrder pid, p.1 ≠ pid1 := by
    intro p mem eq1
    unfold KernelData.threadsInOrder at mem
    rw [List.mem_mergeSort, List.mem_filter] at mem
    have lookup : k.task? p.1 = some p.2 := Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp mem.1
    have pr : p.2.process = pid := beq_iff_eq.mp mem.2
    obtain ⟨t0, f0, pr0⟩ := init
    rw [eq1] at lookup
    cases Option.some.inj (lookup.symm.trans f0)
    exact other (pr.symm.trans pr0)
  have fold (st : ExitStatus) (xs : List (Tid × Task)) (m : KernelData) (hxs : ∀ p ∈ xs, p.1 ≠ pid1) :
      Census.Pid1PhaseKeptExact m
        (xs.foldl (fun cur p => Syscalls.Exit.beginThread cur p.1 p.2 st false) m) := by
    induction xs generalizing m with
    | nil => exact Census.phaseExact_refl _
    | cons p tail ih =>
      exact Census.phaseExact_trans (Census.phaseExact_beginThread m p.1 p.2 st false (hxs p List.mem_cons_self))
        (ih _ (fun q hq => hxs q (List.mem_cons_of_mem _ hq)))
  have h0 : Census.Pid1PhaseKeptExact k
      {k with pendingExecs := k.pendingExecs.filter (fun id _ => !(k.task? id).any (·.process == pid))} :=
    ⟨rfl, rfl, id⟩
  dsimp only [VM.startGroupExitMembers]
  exact (Census.phaseExact_trans (Census.phaseExact_trans h0
    (Census.phaseExact_modifyProcess _ _ _)) (fold _ _ _ allOther)).1

/-- PID 1's exact phase from the call's source, while PID 1 is not current. -/
structure ExactOff (origin k : KernelData) : Prop where
  same : PhaseEq origin k
  other : k.current ≠ some pid1

theorem ExactOff.tables {origin k u : KernelData} (h : ExactOff origin k)
    (tasks : u.tasks = k.tasks) (current : u.current = k.current) : ExactOff origin u :=
  ⟨h.same.trans (.of_tasks tasks), current ▸ h.other⟩

instance exactOffBody (origin : KernelData) : ExactWalk.BodyProperty (ExactOff origin) where
  tables h tasks _ _ _ _ _ _ current := h.tables tasks current
  task {k i t a} h row live space proc cur := by
    have other : i ≠ pid1 := fun eq => h.other (eq ▸ cur)
    exact ⟨h.same.trans (PhaseEq.other a other), h.other⟩
  stores h st := by cases Procs.MemoryFrame.of_stores st; exact h.tables rfl rfl
  queue id info h :=
    ⟨h.same.trans (Census.phaseExact_modifyTask_samePhase _ id
      (fun t => {t with pendingSignals := t.pendingSignals ++ [info]}) (fun _ => rfl) (fun _ => rfl)).1, h.other⟩
  fatal pid proc status h other _ ready :=
    ⟨h.same.trans (phase_group_exit other (Option.map_eq_some_iff.mp ready.init)), fun eq => by cases eq⟩
  grow {k id a n m} _ h := by unfold StackGrowth.grow; split <;> exact h.tables rfl rfl

instance exactOffEdits (origin : KernelData) : ExactIO.RegularEdits (ExactOff origin) where
  tables h tasks _ cur _ _ _ := h.tables tasks cur
  sync {k} file h := h.tables (Handlers.syncFile k file).tasks (Handlers.syncFile k file).current
  written {k} file pos bytes h :=
    h.tables (ExactIO.writeFile_tables k file pos bytes).1 (ExactIO.writeFile_tables k file pos bytes).2

/-- A child's `read`, `write`, `readv` or `writev` keeps PID 1's phase exactly. -/
theorem io_exact {s : KernelState} {tid answers r} (mi : MachineInv s)
    (call : KernelData.PendingSyscall s.external tid) (child : tid ≠ pid1)
    (member : (Engine.syscallNumber call.entry.context).toNat ∈ [0,1,19,20])
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r) :
    PhaseEq s.external r.kernel := by
  have cur := (pendingSyscall_lookup call).1
  have start : ExactOff s.external s.external :=
    ⟨rfl, fun eq => child (Option.some.inj (cur.symm.trans eq))⟩
  exact (ExactIO.dispatch mi start call member ran).same

/-- `ChildIoPhase` is closed. -/
theorem childIoPhase : ChildIoPhase := fun _ mi child member ran => io_exact mi _ child member ran

/-- `ChildRowsPhase` from namespace init's empty signal table and the retry row alone. -/
theorem childRowsPhase_of_retry
    (initEmpty : ∀ {h : List Edge} {s : KernelState} {w : Cursor}, Invariant installed h s w →
      Sub.MTruncate.Survive.InitActionsEmpty s.external)
    (retry : ChildRetryPhase) : ChildRowsPhase :=
  childRowsPhase_of initEmpty (childIoExitPhase_of initEmpty childIoPhase) retry

end ProvableZdr.Gate.Proof.Sub.PhaseWindows
