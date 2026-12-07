import ProvableZdr.Gate.Proof.Machine.KernelFrame.Notify
import ProvableZdr.Gate.Contracts.Cleanup.Signals

namespace ProvableZdr.Gate.Proof.Extra.KernelStop
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUser.Syscalls

/-- PID 1 retains the empty signal-action table installed at boot. -/
def DefaultChildSignal (k : KernelData) : Prop :=
  ∀ parent, k.process? .namespaceInit = some parent → parent.signalActions = {}

/-- With the gate parent's boot disposition, retiring the child preserves PID 1's full
task row, including a wait on the PID whose status is being published. -/
theorem retire_parent_rows {k retired u : KernelData} {tid : Tid} {status reported events}
    (frame : Procs.Retirement k retired tid) (other : tid ≠ pid1)
    (parents : Procs.ChildParents k) (init : Pid1ProcessFacts k)
    (quiet : Cleanup.Pid1SignalsQuiet k) (defaultSig : DefaultChildSignal k)
    (finish : retired.finishProcess tid.toProcessId status reported = .ok (u,events)) :
    u.task? pid1 = k.task? pid1 ∧ u.process? .namespaceInit = k.process? .namespaceInit := by
  let marked := retired.modifyProcess tid.toProcessId fun p =>
    {p with groupExit := some status, leaderExitStatus := some reported}
  have diff : tid.toProcessId ≠ .namespaceInit := fun eq => other (congrArg ProcessId.leaderTid eq)
  have row : marked.task? pid1 = k.task? pid1 := by
    change retired.task? pid1 = _
    rw [frame.task,ite_eq_right other]
  have group : marked.process? .namespaceInit = k.process? .namespaceInit := by
    rw [show marked.process? .namespaceInit = _ from Procs.process?_modifyProcess ..,ite_eq_right diff]
    exact frame.other _ diff
  obtain ⟨before,after,was,now,_,parent,_⟩ := frame.group
  obtain ⟨t,found,initPid,_,_⟩ := init.task
  obtain ⟨p,hit,_,_,_⟩ := init.group
  let markedChild := {after with groupExit := some status, leaderExitStatus := some reported}
  have childRow : marked.process? tid.toProcessId = some markedChild := by
    simp only [marked,markedChild,Procs.process?_modifyProcess,ite_true,now,Option.map_some]
  have notify := Cleanup.default_sigchld_quiet (k := marked) childRow
    (parent.trans (parents _ _ was diff)) (row.trans found) (initPid ▸ group.trans hit)
    (by simp [Process.action, defaultSig _ hit]) (by rw [(quiet.task t found).2.2]; decide)
  change (marked.prepareParentNotification tid.toProcessId >>= _) = _ at finish
  rw [notify] at finish
  have eq : marked = u := (Prod.mk.inj (Except.ok.inj finish)).1
  exact eq ▸ ⟨row,group⟩

theorem exit_notify_parent_row {s : KernelState} {answers r tid task work}
    (mi : MachineInv s) (defaultSig : DefaultChildSignal s.external)
    (other : tid ≠ pid1) (current : s.external.current = some tid) (found : s.external.task? tid = some task)
    (stage : work.stage = .notify)
    (ran : runOutcome s.external answers (advanceExit work) (Engine.cpuInfo P) = .ok r) :
    r.kernel.task? pid1 = s.external.task? pid1 := by
  obtain ⟨child,facts⟩ := mi.procs
  obtain ⟨last,body,kernel⟩ := Walk.runOutcome_ok ran
  rw [kernel]
  unfold advanceExit at body
  apply KernelFrame.stack_retries (Q := fun _ k => k.task? pid1 = s.external.task? pid1) _ body
  intro ctx last out grow accepted
  have f := grow.induct_state (A := fun k => Procs.Facts k child) facts (fun _ _ _ _ _ _ h => h.grow ..)
  have q := grow.quiet
  have here : ctx.kernel.task? tid = some task := by simpa only [KernelData.task?,q.tasks] using found
  obtain ⟨_,_,_,_,ret,finish⟩ := Procs.exit_notify_exact f other (q.current.trans current) here stage accepted
  have init : Pid1ProcessFacts ctx.kernel := grow.induct_state (A := Pid1ProcessFacts)
    mi.pid1.pid1Process (by
      intro k id a n region _ old
      unfold StackGrowth.grow
      split <;> exact ⟨old.rootNamespace,old.reaper,old.task,old.group⟩)
  have quiet : Cleanup.Pid1SignalsQuiet ctx.kernel :=
    ⟨fun _ h => mi.pid1.pid1Quiet.task _ (by simpa only [KernelData.task?,q.tasks] using h),
     fun _ h => mi.pid1.pid1Quiet.group _ (by simpa only [KernelData.process?,q.processes] using h)⟩
  have sig : DefaultChildSignal ctx.kernel :=
    fun _ h => defaultSig _ (by simpa only [KernelData.process?,q.processes] using h)
  exact (retire_parent_rows ret other f.parents init quiet sig finish).1.trans
    (by simp only [KernelData.task?,q.tasks])

end ProvableZdr.Gate.Proof.Extra.KernelStop
