import ProvableZdr.Gate.Proof.Machine.KernelFrame.BackedStage
import ProvableZdr.Gate.Proof.MachineProcsSchedule

namespace ProvableZdr.Gate.Proof.Procs.ExitGroupCall
open Spec Spec.Gate LinuxUser LinuxUser.Syscalls LinuxUserProofs Walk

/-- The facts needed while exit_group advances a child that still has a task row. -/
structure Active (child : Option Tid) (k : KernelData) : Prop where
  handler : HandlerState child k
  sockets : OnlyVsockSockets k
  init : Pid1ProcessFacts k
  quiet : Cleanup.Pid1SignalsQuiet k

inductive State (tid : Tid) (child : Option Tid) (k : KernelData) : Prop where
  | active : Active child k → State tid child k
  | removed : Facts k child → k.task? tid = none → State tid child k

theorem State.facts {tid child k} (s : State tid child k) : Facts k child := by
  cases s with | active h => exact h.handler.facts | removed f _ => exact f

namespace Active
variable {k u : KernelData} {child : Option Tid}

theorem of_machine {s : KernelState} (mi : MachineInv s) (f : Facts s.external child) : Active child s.external :=
  ⟨.of_machine mi f, mi.sockets, mi.pid1.pid1Process, mi.pid1.pid1Quiet⟩

private theorem reaper {p} (f : Facts k child) (row : k.process? .namespaceInit = some p)
    (alive : p.groupExit = none) : k.namespaceReaper = pid1 := by
  have groups := f.groups
  unfold KernelData.processesValid at groups
  simp only [Bool.and_eq_true] at groups
  have present := groups.1.1.2
  rw [row] at present
  simp only [Option.all_some, alive, Option.isSome_none, Bool.false_or] at present
  cases found : k.task? k.namespaceReaper with
  | none => rw [found] at present; contradiction
  | some t =>
    rw [found] at present
    have init : t.process = .namespaceInit := beq_iff_eq.mp present
    exact congrArg ProcessId.leaderTid ((f.leaders _ t found).symm.trans init)

theorem rows (s : Active child k) (h : HandlerState child u) (net : OnlyVsockSockets u)
    (task : u.task? pid1 = k.task? pid1) (group : u.process? .namespaceInit = k.process? .namespaceInit) :
    Active child u := by
  obtain ⟨p, row, alive, rest⟩ := s.init.group
  have here := group.trans row
  refine ⟨h, net, ⟨h.ready.root, reaper h.facts here alive, ?_, p, here, alive, rest⟩, ?_⟩
  · rw [task]; exact s.init.task
  · exact ⟨fun t hit => s.quiet.task t (task.symm.trans hit), fun p hit => s.quiet.group p (group.symm.trans hit)⟩

theorem memory (s : Active child k) (m : MemoryFrame k u) : Active child u := by
  cases m with | update spaces backing time keys =>
    exact s.rows (s.handler.memory (.update _ _ _ keys)) s.sockets rfl rfl

theorem grow (s : Active child k) (id addr n perm kind) : Active child (StackGrowth.grow k id addr n perm kind) := by
  apply s.memory
  unfold StackGrowth.grow
  split <;> first | exact .refl _ | exact (MemoryFrame.fresh ..).trans (MemoryFrame.modifySpace ..)

theorem selection (s : Active child k) (current : Option Tid) (f : Facts {k with current} child) :
    Active child {k with current} :=
  s.rows ⟨f, ⟨s.handler.noKvm.files, s.handler.noKvm.vms⟩,
    ⟨s.handler.ready.root, s.handler.ready.init, s.handler.ready.actions⟩, s.handler.empty⟩ s.sockets rfl rfl

theorem idle (s : Active child k) : Active child {k with current := none} := s.selection none s.handler.facts.idle

private theorem advance {tid task work} (s : Active child k) (row : k.task? tid = some task)
    (phase : task.phase = .exiting work) (held : task.holdsResources = true) (off : tid ≠ pid1)
    (next : Task.ExitWork) :
    Active child {k.modifyTask tid (fun t => {t with phase := .exiting next}) with current := none} := by
  let u := {k.modifyTask tid (fun t => {t with phase := .exiting next}) with current := none}
  have same : u.task? pid1 = k.task? pid1 := by
    change (k.modifyTask tid _).task? pid1 = _
    rw [task?_modifyTask, ite_eq_right off]
  apply s.rows (u := u) _ s.sockets same rfl
  exact ⟨s.handler.facts.advanceExitWork row phase held next, ⟨s.handler.noKvm.files, s.handler.noKvm.vms⟩,
    ⟨s.handler.ready.root, same ▸ s.handler.ready.init, s.handler.ready.actions⟩, s.handler.empty⟩

theorem stage {ctx last : Context} {tid task work clear out} (s : Active child ctx.kernel)
    (selected : ctx.kernel.current = some tid) (owner : ctx.kernel.task? tid = some task)
    (phase : task.phase = .exiting work) (off : tid ≠ pid1)
    (ran : (Exit.advance work clear).run ctx = .ok (out,last)) : State tid child {last.kernel with current := none} := by
  cases st : work.stage with
  | cleanup =>
    obtain ⟨_, mid, next, frame, eq⟩ := exit_cleanup_body s.handler.facts selected owner st ran
    have hit : mid.task? tid = some task := by cases frame; exact owner
    have held : task.holdsResources = true := by simp [Task.holdsResources, Task.exitWork, phase, st]
    rw [eq]
    exact .active ((s.memory frame).advance hit phase held off next)
  | release =>
    obtain ⟨_, h, net, tasks, groups⟩ := exit_release_body s.handler s.sockets selected owner phase st ran
    apply State.active
    apply Active.idle
    apply s.rows h net _ (by simp only [KernelData.process?, groups])
    have same := VM.finishExitStage_task ctx.kernel tid work .notify pid1
    rw [ite_eq_right off] at same
    simpa only [KernelData.task?, tasks] using same
  | notify =>
    obtain ⟨_, facts, absent⟩ := exit_notify_body s.handler.facts s.init s.quiet s.handler.ready.actions
      s.handler.empty off selected owner st ran
    exact .removed facts.idle absent

end Active

/-- The loop can revisit a stage after the leader disappeared. Subsequent iterations
read its missing row and retain the completed process table. -/
theorem stages_with_descriptors {ctx last : Context} {tid child due clear v}
    (start : State tid child {ctx.kernel with current := none}) (off : tid ≠ pid1)
    (ran : (Exit.runStages tid due clear).run ctx = .ok (v,last)) : State tid child {last.kernel with current := none} ∧
    (KernelFrame.AllEntriesBacked ctx.kernel → KernelFrame.AllEntriesBacked last.kernel) := by
  unfold Exit.runStages at ran
  try dsimp only at ran
  obtain ⟨_, _, looped, tail⟩ := run_bind_ok ran
  cases tail
  apply loop_kept (I := fun k => State tid child {k with current := none} ∧
    (KernelFrame.AllEntriesBacked ctx.kernel → KernelFrame.AllEntriesBacked k)) _ _ _ ⟨start,id⟩ looped
  intro due _ c l v inv body
  have body := Transfers.run_get_bind body
  try dsimp only at body
  split at body
  · rename_i work workAt
    split at body
    · obtain ⟨_, c1, set, rest⟩ := run_bind_ok body
      cases set
      obtain ⟨_, c2, advanced, tail⟩ := run_bind_ok rest
      cases tail
      cases hit : c.kernel.task? tid with
      | none => rw [hit] at workAt; cases workAt
      | some t =>
        have phase : t.phase = .exiting work := by
          rw [hit] at workAt
          change t.exitWork = some work at workAt
          unfold Task.exitWork at workAt
          split at workAt <;> cases workAt
          assumption
        obtain ⟨state,backed⟩ := inv
        cases state with
        | removed _ gone => exact (Option.some_ne_none _ (hit.symm.trans gone)).elim
        | active s =>
          have f := s.handler.facts.select (t := tid) (target := t) hit
            (fun _ _ h => by rw [phase] at h; cases h) (fun h => by rw [phase] at h; cases h) (by rw [phase]; rfl)
          let selected := s.selection (some tid) f
          refine ⟨selected.stage (ctx := {c with kernel := {c.kernel with current := some tid}})
            rfl hit phase off advanced, fun h => ?_⟩
          exact KernelFrame.AllEntriesBacked.exitStage (ctx := {c with kernel := {c.kernel with current := some tid}})
            (backed h) selected.handler selected.sockets selected.init selected.quiet off rfl hit advanced
    · cases body; exact inv
  · cases body; exact inv

end ProvableZdr.Gate.Proof.Procs.ExitGroupCall
