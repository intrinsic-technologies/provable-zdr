import ProvableZdr.Gate.Proof.Sub.MTruncate.SurviveFrame
import ProvableZdr.Gate.Proof.Machine.KernelFrame.Step
import ProvableZdr.Gate.Proof.MachineProcsGroupExit

/-! Process survival across the decisions whose kernel frames already fix the process rows.

An instruction attempt (`RunEdits`) only writes backing bytes, task rows and, at a fatal trap,
the trapped group's exit mark. A schedule, a clone start and every syscall completion keep the
group rows (`ScheduleRows.Kept`). A network decision keeps the machine view. -/

namespace ProvableZdr.Gate.Proof.Sub.MTruncate.Survive
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls
open LinuxUserProofs.EngineProjection

namespace Keeps

theorem modifyTask (q : ProcessId) (k : KernelData) (id : Tid) (f : Task → Task) :
    Keeps q k (k.modifyTask id f) :=
  of_processes rfl

theorem setTask (q : ProcessId) (k : KernelData) (id : Tid) (t : Task) : Keeps q k (k.setTask id t) :=
  of_processes rfl

theorem foldl {α : Type} {q : ProcessId} (f : KernelData → α → KernelData)
    (step : ∀ a x, Keeps q a (f a x)) : ∀ (xs : List α) (a : KernelData), Keeps q a (xs.foldl f a)
  | [], _ => refl _ _
  | x :: xs, a => (step a x).trans (foldl f step xs (f a x))

theorem retarget (q : ProcessId) (k : KernelData) (tid : Tid) (task : Task) (mask : BitVec 64) :
    Keeps q k (k.retargetSignals tid task mask) :=
  fun mem => Procs.retarget_invariant (fun v => q ∈ v.processes) (fun _ _ h => h) k tid task mask mem

theorem beginThread (q : ProcessId) (k : KernelData) (id : Tid) (member : Task) (status : ExitStatus)
    (pf : Bool) : Keeps q k (Exit.beginThread k id member status pf) := by
  intro mem
  have r := retarget q k id member (~~~member.blockedSignals) mem
  unfold Exit.beginThread
  simp only [Id.run]
  repeat' split
  all_goals first | exact mem | exact r | exact Std.TreeMap.mem_modify.mpr r

theorem groupExit (q : ProcessId) (k : KernelData) (pid : ProcessId) (proc : Process)
    (status : ExitStatus) (members : List (Tid × Task)) :
    Keeps q k (VM.startGroupExitMembers k pid proc status members) := by
  intro mem
  unfold VM.startGroupExitMembers
  refine Keeps.foldl _ ?_ members _ ?_
  · intro a x
    obtain ⟨id, member⟩ := x
    exact beginThread q a id member _ false
  · exact Std.TreeMap.mem_modify.mpr mem

theorem generated {k u : KernelData} (frame : Files.GeneratedExternal k u) (q : ProcessId) : Keeps q k u := by
  obtain ⟨_, eq | ⟨_, _, _, _, _, _, eq⟩⟩ := frame.changes <;> rw [eq] <;> exact of_processes rfl

theorem repair {k u : KernelData} {tid trap} (ran : Attempt.repairWrite? k tid trap = some u)
    (q : ProcessId) : Keeps q k u := by
  unfold Attempt.repairWrite? at ran
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at ran
  obtain ⟨_, _, _, _, _, _, _, _, mid, copy, rfl⟩ := ran
  unfold KernelData.copyFilePage at copy
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at copy
  obtain ⟨_, _, ⟨_, _⟩, _, rfl⟩ := copy
  exact of_processes rfl

theorem growth {k u : KernelData} {tid trap fails} (grow : Attempt.growStack? k tid trap fails = some u)
    (q : ProcessId) : Keeps q k u := by
  obtain ⟨_, _, task, start, count, perm, kind, _, _, rfl⟩ := growStack?_eq_some grow
  apply of_processes
  unfold StackGrowth.grow
  split <;> rfl

theorem runEdits {k u : KernelData} (edits : KernelFrame.RunEdits k u) (q : ProcessId) : Keeps q k u := by
  induction edits with
  | generated frame => exact generated frame q
  | repair r => exact repair r q
  | growth g => exact growth g q
  | syscall caller entry => exact of_processes rfl
  | groupExit signal found child => exact groupExit q _ _ _ _ _
  | trans _ _ a b => exact a.trans b

/-- The group rows of a schedule, a clone start or a syscall completion. -/
theorem of_rows {k u : KernelData} (rows : ScheduleRows.Kept k u) (q : ProcessId) : Keeps q k u := by
  intro mem
  apply Std.TreeMap.mem_iff_isSome_getElem?.mpr
  have was : (k.process? q).isSome = true := Std.TreeMap.mem_iff_isSome_getElem?.mp mem
  change (u.process? q).isSome = true
  have same := rows.groups q
  cases hu : u.process? q with
  | some _ => rfl
  | none =>
    cases hk : k.process? q with
    | none => rw [hk] at was; cases was
    | some _ => rw [hu, hk] at same; cases same

theorem network {s u : KernelState} {id event es} (step : Engine.step P s (.network id event) = .next u es)
    (q : ProcessId) : Keeps q s.external u.external := by
  have same := congrArg EngineSocketView.machine (network_view step)
  intro mem
  have was : (s.external.process? q).isSome = true := Std.TreeMap.mem_iff_isSome_getElem?.mp mem
  apply Std.TreeMap.mem_iff_isSome_getElem?.mpr
  have eq := congrArg (fun k : KernelState => (k.external.process? q).isSome) same
  exact eq.trans was

end Keeps

end ProvableZdr.Gate.Proof.Sub.MTruncate.Survive
