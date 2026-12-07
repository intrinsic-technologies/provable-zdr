import ProvableZdr.Gate.Proof.ProcFrames
import ProvableZdr.Gate.Proof.Machine.ChildWalk
import ProvableZdr.Gate.Proof.Machine.KernelFrame.Step
import ProvableZdr.Gate.Proof.MachineProcsGroupExit

/-! G5, the frame: the namespace-init process keeps an empty signal table.

`InitEmpty k` says init's row, if present, has no signal action. `Keeps k u` says a change keeps
it. Only `rt_sigaction`, `execve`, a clone's new row and a trap or handler with `SA_RESETHAND`
write a signal table. Every other update of a process row (exit marks, accounting, limits,
queued signals) keeps the table, a removal keeps it trivially, and an update of the task, file,
memory or socket tables does not touch the process table.

The walk combinators follow `Survive` (`SurviveFrame`, `SurviveRun`), for this property. -/

namespace ProvableZdr.Gate.Proof.Sub.MTruncate.InitSig
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls
open LinuxUserProofs.EngineProjection

/-- **G5.** The namespace-init process has an empty signal table. -/
def InitEmpty (k : KernelData) : Prop :=
  ∀ p, k.process? .namespaceInit = some p → p.signalActions.isEmpty = true

/-- The change keeps init's empty signal table. -/
def Keeps (k u : KernelData) : Prop := InitEmpty k → InitEmpty u

namespace Keeps

theorem refl (k : KernelData) : Keeps k k := id

theorem trans {a b c : KernelData} (ab : Keeps a b) (bc : Keeps b c) : Keeps a c :=
  fun h => bc (ab h)

theorem of_processes {k u : KernelData} (same : u.processes = k.processes) : Keeps k u :=
  fun h p got => h p (by simpa only [KernelData.process?, same] using got)

/-- Every row of `u` was a row of `k` with the same signal table. -/
theorem of_groups {k u : KernelData}
    (groups : ∀ id g, u.process? id = some g → ∃ g0, k.process? id = some g0 ∧
      g.signalActions = g0.signalActions) : Keeps k u := by
  intro h p got
  obtain ⟨g0, was, same⟩ := groups _ p got
  rw [same]
  exact h g0 was

theorem modifyProcess (k : KernelData) (id : ProcessId) (f : Process → Process)
    (keep : ∀ p, (f p).signalActions = p.signalActions) : Keeps k (k.modifyProcess id f) := by
  apply of_groups
  intro q g got
  rw [Procs.process?_modifyProcess] at got
  by_cases same : id = q
  · rw [if_pos same] at got
    obtain ⟨g0, was, rfl⟩ := Option.map_eq_some_iff.mp got
    exact ⟨g0, same ▸ was, keep g0⟩
  · rw [if_neg same] at got
    exact ⟨g, got, rfl⟩

theorem insert (k : KernelData) {id : ProcessId} (p : Process) (other : id ≠ .namespaceInit) :
    Keeps k {k with processes := k.processes.insert id p} := by
  intro h g got
  apply h g
  simp only [KernelData.process?, Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_insert] at got ⊢
  split at got
  · rename_i eq
    exact absurd (Std.LawfulEqCmp.eq_of_compare eq) other
  · exact got

theorem reap (k : KernelData) (id : ProcessId) : Keeps k (k.reapProcess id) := by
  unfold KernelData.reapProcess
  intro h g got
  apply h g
  simp only [KernelData.process?, Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_erase] at got ⊢
  split at got
  · cases got
  · exact got

theorem modifyTask (k : KernelData) (id : Tid) (f : Task → Task) : Keeps k (k.modifyTask id f) :=
  of_processes rfl

theorem setTask (k : KernelData) (id : Tid) (t : Task) : Keeps k (k.setTask id t) :=
  of_processes rfl

theorem of_setter_tables {k u : KernelData} (quiet : Quiet k u) : Keeps k u :=
  of_processes quiet.processes

theorem memory {k u : KernelData} (frame : Procs.MemoryFrame k u) : Keeps k u := by
  cases frame
  exact of_processes rfl

theorem copy {k u : KernelData} {addr bytes} (ok : k.copyToUser addr bytes = some u) : Keeps k u :=
  memory (.copy ok)

theorem stackGrow (k : KernelData) (id start count perm kind) :
    Keeps k (StackGrowth.grow k id start count perm kind) := by
  apply of_processes
  unfold StackGrowth.grow
  split <;> rfl

theorem foldl {α : Type} (f : KernelData → α → KernelData)
    (step : ∀ a x, Keeps a (f a x)) : ∀ (xs : List α) (a : KernelData), Keeps a (xs.foldl f a)
  | [], _ => refl _
  | x :: xs, a => (step a x).trans (foldl f step xs (f a x))

theorem retarget (k : KernelData) (tid : Tid) (task : Task) (mask : BitVec 64) :
    Keeps k (k.retargetSignals tid task mask) :=
  fun h => Procs.retarget_invariant InitEmpty (fun v id old => modifyTask v id _ old) k tid task mask h

theorem beginThread (k : KernelData) (id : Tid) (member : Task) (status : ExitStatus)
    (pf : Bool) : Keeps k (Exit.beginThread k id member status pf) := by
  intro h
  have r := retarget k id member (~~~member.blockedSignals) h
  unfold Exit.beginThread
  simp only [Id.run]
  repeat' split
  all_goals first
    | exact h
    | exact modifyTask _ _ _ r
    | exact modifyProcess _ _ _ (fun _ => rfl) (modifyTask _ _ _ r)

theorem groupExit (k : KernelData) (pid : ProcessId) (proc : Process)
    (status : ExitStatus) (members : List (Tid × Task)) :
    Keeps k (VM.startGroupExitMembers k pid proc status members) := by
  intro h
  unfold VM.startGroupExitMembers
  apply of_processes rfl
  refine Keeps.foldl _ ?_ members _ ?_
  · intro a x
    obtain ⟨id, member⟩ := x
    exact beginThread a id member _ false
  · exact modifyProcess _ _ _ (fun _ => rfl) (of_processes rfl h)

theorem generated {k u : KernelData} (frame : Files.GeneratedExternal k u) : Keeps k u := by
  obtain ⟨_, eq | ⟨_, _, _, _, _, _, eq⟩⟩ := frame.changes <;> rw [eq] <;> exact of_processes rfl

theorem repair {k u : KernelData} {tid trap} (ran : Attempt.repairWrite? k tid trap = some u) :
    Keeps k u := by
  unfold Attempt.repairWrite? at ran
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at ran
  obtain ⟨_, _, _, _, _, _, _, _, mid, copy, rfl⟩ := ran
  unfold KernelData.copyFilePage at copy
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at copy
  obtain ⟨_, _, ⟨_, _⟩, _, rfl⟩ := copy
  exact of_processes rfl

theorem growth {k u : KernelData} {tid trap fails} (grow : Attempt.growStack? k tid trap fails = some u) :
    Keeps k u := by
  obtain ⟨_, _, task, start, count, perm, kind, _, _, rfl⟩ := growStack?_eq_some grow
  exact stackGrow _ _ _ _ _ _

theorem runEdits {k u : KernelData} (edits : KernelFrame.RunEdits k u) : Keeps k u := by
  induction edits with
  | generated frame => exact generated frame
  | repair r => exact repair r
  | growth g => exact growth g
  | syscall caller entry => exact of_processes rfl
  | groupExit signal found child => exact groupExit _ _ _ _ _
  | trans _ _ a b => exact a.trans b

/-- The group rows of a schedule, a clone start or a syscall completion. -/
theorem of_rows {k u : KernelData} (rows : ScheduleRows.Kept k u) : Keeps k u := by
  apply of_groups
  intro id g got
  have same := rows.groups id
  rw [got] at same
  obtain ⟨g0, was, eq⟩ := Option.map_eq_some_iff.mp same.symm
  refine ⟨g0, was, ?_⟩
  exact (congrArg Prod.fst eq).symm

theorem network {s u : KernelState} {id event es} (step : Engine.step P s (.network id event) = .next u es) :
    Keeps s.external u.external := by
  have same := congrArg EngineSocketView.machine (network_view step)
  have groups : u.external.processes = s.external.processes := congrArg (fun k => k.external.processes) same
  exact of_processes groups

end Keeps

/-! ## Walking a handler -/

/-- Every successful run of the action keeps init's empty signal table. -/
abbrev Held {α : Type} (act : SysM α) := Files.WriteActions.KernelKeeps InitEmpty act

namespace Held

theorem memory {α : Type} {act : SysM α}
    (frame : ∀ {c last out}, act.run c = .ok (out,last) → Procs.MemoryFrame c.kernel last.kernel) : Held act :=
  fun h ran => Keeps.memory (frame ran) h

theorem block (w : Wait) : Held (Syscalls.block w) := by
  intro c last out h ran
  obtain ⟨_, id, t, e, selected, found, phase, eq⟩ := Contracts.Attempt.block_run_frame ran
  rw [eq]
  exact Keeps.setTask _ _ _ h

theorem currentTask (f : Task → Task) : Held (modifyCurrentTask f) := by
  intro c last out h ran
  obtain ⟨tid, t, _, row, eq⟩ := run_modifyCurrentTask ran
  rw [eq]
  exact Keeps.setTask _ _ _ h

theorem process (pid : ProcessId) (f : Process → Process) (keep : ∀ p, (f p).signalActions = p.signalActions) :
    Held (modifyKernel fun k => k.modifyProcess pid f) := by
  rintro c _ _ h ⟨⟩
  exact Keeps.modifyProcess _ _ _ keep h

theorem growing {α : Type} {op : SysM α} (body : Held op) : Held (growingStacks op) :=
  fun h run => Contracts.Sink.growing_stacks_preserves op InitEmpty InitEmpty
    (fun _ _ _ old r => body old r) (fun k a b c d e old => Keeps.stackGrow k a b c d e old) h run

end Held

/-- A catalog dispatch: the driver sweep after the handler keeps the table. -/
theorem dispatch {k nr raw answers cpu r handler} (old : InitEmpty k)
    (which : catalog.lookup nr = some handler)
    (body : ∀ {last out}, (handler raw).run {kernel := k, answers, cpu} = .ok (out,last) → InitEmpty last.kernel)
    (ran : Syscalls.execute k nr raw answers cpu = .ok r) : InitEmpty r.kernel :=
  (Walk.dispatch_rel (R := InitEmpty) (post := fun _ => True) which (fun run => ⟨body run, trivial⟩)
    (fun m quiet => Keeps.of_setter_tables quiet m) ran).1

theorem returning {k nr raw answers cpu r} (old : InitEmpty k)
    (op : RawArguments → SysM (BitVec 64)) (which : catalog.lookup nr = some (Handler.returning op))
    (body : ∀ {last out}, (op raw).run {kernel := k, answers, cpu} = .ok (out,last) → InitEmpty last.kernel)
    (ran : Syscalls.execute k nr raw answers cpu = .ok r) : InitEmpty r.kernel := by
  apply dispatch old which _ ran
  intro last out run
  obtain ⟨_, accepted, _⟩ := Walk.returning_run run
  exact body accepted

end ProvableZdr.Gate.Proof.Sub.MTruncate.InitSig
