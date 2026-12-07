import ProvableZdr.Gate.Proof.Sub.KfSigkill.KillStep
import ProvableZdr.Gate.Proof.ProcFrames
import ProvableZdr.Gate.Proof.Machine.ChildWalk
import ProvableZdr.Gate.Proof.Machine.KernelFrame.Step
import ProvableZdr.Gate.Proof.MachineProcsGroupExit
import ProvableZdr.Gate.Proof.Files.SignalActions

/-! # `SigkillDfl`: the frame and boot

`Dfl.Keeps k u` says a change keeps SIGKILL at its default disposition in every group. The
combinators follow the G5 frame (`Sub/MTruncate/InitSigFrame.lean`, init's empty signal
table) for this property: every update of a process row that keeps its signal table keeps it, a
removal keeps it trivially, an update of the task, file, memory or socket tables does not touch
the process table, and a new row keeps it when its own SIGKILL disposition is the default (a
clone copies its parent's table, exec installs `Process.afterExec`, which leaves the unblockable
signals alone). Boot installs PID 1's group as `Process.afterExec` (`sigkillDfl_boot`). -/

namespace ProvableZdr.Gate.Proof.KfSigkill
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls
open LinuxUserProofs.EngineProjection

/-- `Process.afterExec` never registers a handler for SIGKILL: it inserts `SIG_IGN` only for
signals that are not unblockable. -/
theorem afterExec_sigkill (limits : ResourceLimits) (ignored : BitVec 64) :
    ((Process.afterExec limits ignored).action Signal.SIGKILL).handler = Signal.SIG_DFL := by
  let good (actions : Std.TreeMap Nat Signal.Action compare) : Prop :=
    (actions.getD Signal.SIGKILL {}).handler = Signal.SIG_DFL
  have all : good (Process.afterExec limits ignored).signalActions := by
    unfold Process.afterExec
    apply List.foldlRecOn (motive := good)
    · rfl
    · intro table prior key _
      try dsimp only
      split
      · rename_i cond
        have ne : key ≠ Signal.SIGKILL := by
          intro eq
          subst eq
          simp [Signal.unblockable] at cond
        simp only [good, Std.TreeMap.getD_eq_getD_getElem?, Std.TreeMap.getElem?_insert] at prior ⊢
        split
        · rename_i c
          exact absurd (Std.LawfulEqCmp.eq_of_compare c) ne
        · exact prior
      · exact prior
  exact all

/-- **Target 1.** Boot leaves SIGKILL at its default disposition: PID 1's group is
`Process.afterExec` of the kept limits and the inherited ignored set. -/
theorem sigkillDfl_boot : SigkillDflBoot := by
  intro b s loaded
  obtain ⟨arg,cfg,choice,_,initial,_⟩ := (Control.ImageLayout.boot loaded).source
  change s = Loader.build P Qemu.image arg cfg choice pid1 at initial
  subst s
  intro id proc present
  change ((∅ : Std.TreeMap ProcessId Process).insert pid1.toProcessId _)[id]? = some proc at present
  rw [Std.TreeMap.getElem?_insert] at present
  split at present
  · cases present
    exact afterExec_sigkill cfg.keptLimits cfg.inherited.ignoredSignals
  · contradiction

namespace Dfl

/-- The change keeps SIGKILL's default disposition in every group. -/
def Keeps (k u : KernelData) : Prop := SigkillDfl k → SigkillDfl u

namespace Keeps

theorem refl (k : KernelData) : Keeps k k := id

theorem trans {a b c : KernelData} (ab : Keeps a b) (bc : Keeps b c) : Keeps a c :=
  fun h => bc (ab h)

theorem of_processes {k u : KernelData} (same : u.processes = k.processes) : Keeps k u :=
  fun h pid p got => h pid p (by simpa only [KernelData.process?, same] using got)

/-- Every row of `u` was a row of `k` with the same signal table. -/
theorem of_groups {k u : KernelData}
    (groups : ∀ id g, u.process? id = some g → ∃ g0, k.process? id = some g0 ∧
      g.signalActions = g0.signalActions) : Keeps k u := by
  intro h pid p got
  obtain ⟨g0, was, same⟩ := groups _ p got
  simpa only [Process.action, same] using h pid g0 was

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

/-- A new or replaced row whose own SIGKILL disposition is the default. -/
theorem insert (k : KernelData) (id : ProcessId) (p : Process)
    (dfl : (p.action Signal.SIGKILL).handler = Signal.SIG_DFL) :
    Keeps k {k with processes := k.processes.insert id p} := by
  intro h q g got
  simp only [KernelData.process?, Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_insert] at got
  split at got
  · cases got
    exact dfl
  · exact h q g (by simpa only [KernelData.process?, Std.TreeMap.get?_eq_getElem?] using got)

theorem reap (k : KernelData) (id : ProcessId) : Keeps k (k.reapProcess id) := by
  unfold KernelData.reapProcess
  intro h q g got
  apply h q g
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
  fun h => Procs.retarget_invariant SigkillDfl (fun v id old => modifyTask v id _ old) k tid task mask h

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

/-- An exit stage keeps each surviving group's dispositions. -/
theorem departs {k u : KernelData} (d : Departs k u) : Keeps k u :=
  of_groups fun id g got => by
    obtain ⟨g0, was, same, _⟩ := d.groups id g got
    exact ⟨g0, was, same⟩

theorem network {s u : KernelState} {id event es} (step : Engine.step P s (.network id event) = .next u es) :
    Keeps s.external u.external := by
  have same := congrArg EngineSocketView.machine (network_view step)
  have groups : u.external.processes = s.external.processes := congrArg (fun k => k.external.processes) same
  exact of_processes groups

end Keeps

/-! ## Walking a handler -/

/-- Every successful run of the action keeps SIGKILL's default disposition. -/
abbrev Act {α : Type} (act : SysM α) := Files.WriteActions.KernelKeeps SigkillDfl act

namespace Act

theorem read {α : Type} {act : SysM α} (reads : Walk.Reads act) : Act act :=
  fun h ran => reads ran ▸ h

theorem memory {α : Type} {act : SysM α}
    (frame : ∀ {c last out}, act.run c = .ok (out,last) → Procs.MemoryFrame c.kernel last.kernel) : Act act :=
  fun h ran => Keeps.memory (frame ran) h

theorem loop {α β : Type} (xs : List α) (z : β) (f : α → β → SysM (ForInStep β))
    (each : ∀ x a, Act (f x a)) : Act (forIn xs z f) := by
  induction xs generalizing z with
  | nil => exact Files.WriteActions.KernelKeeps.ret (base := SigkillDfl) z
  | cons x xs ih =>
    rw [List.forIn_cons]
    apply Files.WriteActions.KernelKeeps.seq (base := SigkillDfl) (each x z)
    rintro (_ | _) <;> first | exact Files.WriteActions.KernelKeeps.ret _ | exact ih _

theorem range {β : Type} (r : Std.Legacy.Range) (z : β) (f : Nat → β → SysM (ForInStep β))
    (each : ∀ i a, Act (f i a)) : Act (forIn r z f) := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  exact loop _ z f each

theorem block (w : Wait) : Act (Syscalls.block w) := by
  intro c last out h ran
  obtain ⟨_, id, t, e, selected, found, phase, eq⟩ := Contracts.Attempt.block_run_frame ran
  rw [eq]
  exact Keeps.setTask _ _ _ h

theorem currentTask (f : Task → Task) : Act (modifyCurrentTask f) := by
  intro c last out h ran
  obtain ⟨tid, t, _, row, eq⟩ := run_modifyCurrentTask ran
  rw [eq]
  exact Keeps.setTask _ _ _ h

theorem process (pid : ProcessId) (f : Process → Process) (keep : ∀ p, (f p).signalActions = p.signalActions) :
    Act (modifyKernel fun k => k.modifyProcess pid f) := by
  rintro c _ _ h ⟨⟩
  exact Keeps.modifyProcess _ _ _ keep h

theorem growing {α : Type} {op : SysM α} (body : Act op) : Act (growingStacks op) :=
  fun h run => Contracts.Sink.growing_stacks_preserves op SigkillDfl SigkillDfl
    (fun _ _ _ old r => body old r) (fun k a b c d e old => Keeps.stackGrow k a b c d e old) h run

/-- An operation that reads the context and continues from it. -/
theorem inspect {α : Type} (f : Context → SysM α) (next : ∀ ctx, SigkillDfl ctx.kernel → Act (f ctx)) :
    Act (get >>= f) := by
  intro c last out h ran
  simp only [StateT.run_bind, StateT.run_get, pure_bind] at ran
  exact next c h h ran

end Act

macro "dfl_walk" : tactic => `(tactic| (try dsimp only) <;> first
  | with_reducible exact ProvableZdr.Gate.Proof.KfSigkill.Dfl.Act.read Walk.Reads.getState
  | with_reducible exact ProvableZdr.Gate.Proof.KfSigkill.Dfl.Act.read Walk.Reads.task
  | with_reducible exact ProvableZdr.Gate.Proof.KfSigkill.Dfl.Act.read Walk.Reads.answer
  | with_reducible apply Files.WriteActions.KernelKeeps.ret
  | with_reducible apply Files.WriteActions.KernelKeeps.stop
  | with_reducible apply Files.WriteActions.KernelKeeps.branch
  | with_reducible refine Files.WriteActions.KernelKeeps.seq ?_ (fun _ => ?_)
  | with_reducible refine ProvableZdr.Gate.Proof.KfSigkill.Dfl.Act.loop _ _ _ (fun _ _ => ?_)
  | with_reducible refine ProvableZdr.Gate.Proof.KfSigkill.Dfl.Act.range _ _ _ (fun _ _ => ?_)
  | split)

/-- A catalog dispatch: the driver sweep after the handler keeps the dispositions. -/
theorem dispatch {k nr raw answers cpu r handler} (old : SigkillDfl k)
    (which : catalog.lookup nr = some handler)
    (body : ∀ {last out}, (handler raw).run {kernel := k, answers, cpu} = .ok (out,last) → SigkillDfl last.kernel)
    (ran : Syscalls.execute k nr raw answers cpu = .ok r) : SigkillDfl r.kernel :=
  (Walk.dispatch_rel (R := SigkillDfl) (post := fun _ => True) which (fun run => ⟨body run, trivial⟩)
    (fun m quiet => Keeps.of_setter_tables quiet m) ran).1

theorem returning {k nr raw answers cpu r} (old : SigkillDfl k)
    (op : RawArguments → SysM (BitVec 64)) (which : catalog.lookup nr = some (Handler.returning op))
    (body : ∀ {last out}, (op raw).run {kernel := k, answers, cpu} = .ok (out,last) → SigkillDfl last.kernel)
    (ran : Syscalls.execute k nr raw answers cpu = .ok r) : SigkillDfl r.kernel := by
  apply dispatch old which _ ran
  intro last out run
  obtain ⟨_, accepted, _⟩ := Walk.returning_run run
  exact body accepted

end Dfl

end ProvableZdr.Gate.Proof.KfSigkill
