import ProvableZdr.Gate.Proof.Machine.Quiet.Handlers.PipeWaitSource
import ProvableZdr.Gate.Proof.Machine.Extra.ChildMarkerWait

namespace ProvableZdr.Gate.Proof.Quiet.Handlers.PipeWriteQueue
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls
open Extra.KernelStop Sub.KfFields.ParentSession Contracts.Wire

/-- A parked scalar write of one byte has the whole byte left to transfer. -/
def ParentOne (s : KernelState) : Prop :=
  ∀ {t e f b n written}, s.external.task? pid1 = some t → t.phase = .blocked e (.pipeWrite f b n written) →
    Engine.syscallNumber e.context = 1 → (Engine.syscallArguments e.context).arg3 = 1 → n = 1 ∧ written = 0

private theorem one_retry {g m : KernelData} {t e f b new saved w}
    (global : g.hostFacts.nestedPidNamespace = .known false) (init : t.process = .namespaceInit)
    (trace : Resume.RetryTrace g m pid1 t e (.pipeWrite f b 1 0))
    (found : m.task? pid1 = some new) (blocked : new.phase = .blocked saved w) : w = .pipeWrite f b 1 0 := by
  have stable (table : OpenFileTable) (edit : Epoll.State → Epoll.State) :
      (fun _ : OpenFileTable => True) table → (fun _ : OpenFileTable => True) (table.mapEpolls edit) := id
  refine (Pid1Retry.trace (old := .pipeWrite f b 1 0) (files := fun _ => True) (shape := fun w => w = .pipeWrite f b 1 0)
    trivial trivial global init ?_ ?_ trace found blocked).1
  · intro op chosen
    cases chosen <;> rename_i eq <;> cases eq
    · exact ⟨(privconst% ProvableZdr.Gate.Proof.Machine.Extra.PipeWriteRetryTrace
        ProvableZdr.Gate.Proof.Extra.KernelStop.PipeRetry.interrupt) stable _ _, WaitInstalled.impossible
        ((privconst% ProvableZdr.Gate.Proof.Machine.Extra.PipeWriteRetryTrace
        ProvableZdr.Gate.Proof.Extra.KernelStop.PipeRetry.interruptNever) _ _)⟩
    · refine ⟨(privconst% ProvableZdr.Gate.Proof.Machine.Extra.PipeWriteRetryTrace
        ProvableZdr.Gate.Proof.Extra.KernelStop.PipeRetry.resumeWrite) stable _ _ _ _, ?_⟩
      intro ctx last ran
      obtain ⟨tid, task, entry, cur, row, ph⟩ := Extra.ChildTrack.marker_resume_wait f b ran
      exact ⟨tid, task, entry, _, cur, row, ph, rfl⟩
  · rintro _ rfl; rfl

theorem writeWait_of_args {e wait} (args : ParentWaitArgs e wait) (nr : Engine.syscallNumber e.context = 1) :
    (∃ f b n d, wait = .pipeWrite f b n d) ∨ ∃ it, wait = .socket (.vsock (.send it)) := by
  cases wait <;> simp_all [ParentWaitArgs]
  all_goals repeat' first | split at args | contradiction | simp_all

private theorem one_reply {h s w u es answers} (inv : Invariant installed h s w) (mi : MachineInv s)
    (cur : s.external.current = some pid1) (step : Engine.step P s (.reply answers) = .next u es) :
    ParentOne u := by
  intro t e f b n written found phase nr one
  obtain ⟨old,row,pending | ⟨_,prior⟩ | ⟨_,interrupted⟩⟩ :=
    carried_before_block (Pid1Phase.reply inv mi step) found phase
  · obtain ⟨call,atCall,_,ent⟩ := pendingSyscall?_of cur row pending
    rw [← ent] at nr one
    have allow := mi.pid1.pid1Process.seccomp call
    simp only [Engine.step,cur,Option.isNone_some,Bool.false_and,Bool.false_eq_true,ite_false,
      atCall,Engine.replySyscall,allow] at step
    cases ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
        (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) with
    | error stop => rw [ran] at step; cases stop <;> contradiction
    | ok r =>
      rw [ran] at step
      obtain ⟨handled, noExec⟩ := Pid1Phase.handler_kept inv mi atCall ran
      have blocked := CallPolicy.completionBlocked step handled.2.1 ⟨handled.2.2,noExec rfl⟩ found phase
      obtain ⟨_,was,ph⟩ := pendingSyscall_lookup call
      let number := ((Engine.syscallArguments call.entry.context).arg1.setWidth 32).toNat
      obtain ⟨_,_,view,_⟩ := mi.fds.writePending (number := number) ⟨call.task,was,ph,nr,rfl⟩
      have resolved := view.pending _ was ph
      simp only [descriptorId,was,Option.bind_eq_bind,Option.bind_some,Option.bind_eq_some_iff,
        Option.pure_def,Option.some.injEq] at resolved
      obtain ⟨table,tabled,desc,slot,rfl⟩ := resolved
      obtain ⟨file,opened,rfl⟩ := view.opened
      let d : Files.DescriptorContext s.external table := ⟨number,desc,file,slot,opened⟩
      have current : s.external.currentFileTable? = some table := by
        simpa only [KernelData.currentFileTable?,KernelData.currentTask?,cur,was,Option.bind_some] using tabled
      have run := nr ▸ ran
      rcases Sub.KfFields.ParentSession.blocking_target d rfl current
          (ChildCases.callerTargets mi call) run blocked with ⟨id,pipe⟩ | ⟨_,sock⟩
      · obtain ⟨tid,task,entry,sel,hit,park⟩ := Extra.ChildTrack.marker_dispatch_wait d rfl current pipe one run blocked
        obtain ⟨_,_,_,row,waiting,rfl⟩ := completed_park (shape := fun w => w = .pipeWrite
          desc.openFileId (Engine.syscallArguments call.entry.context).arg2 1 0)
          blocked ⟨tid,task,entry,_,sel,hit,park,rfl⟩ step
        cases Option.some.inj (found.symm.trans row)
        cases (Task.Phase.blocked.inj (phase.symm.trans waiting)).2
        exact ⟨rfl,rfl⟩
      · obtain ⟨_,_,_,hit,waiting,_,rfl,_⟩ := completed_park blocked
          (socket_write_park d rfl current sock mi.sockets run blocked) step
        cases Option.some.inj (found.symm.trans hit)
        cases (Task.Phase.blocked.inj (phase.symm.trans waiting)).2
  · obtain ⟨_,procs⟩ := mi.procs
    have valid := procs.tasks
    simp [KernelData.tasksValid,KernelData.currentTask?,cur,row,prior] at valid
  · exact (mi.pid1Ctx.not_interrupted row interrupted).elim

private theorem one_step {h s w d u es} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (old : ParentOne s) (step : Engine.step P s d = .next u es) : ParentOne u := by
  let mi := src.machine
  intro t e f b n written found phase nr one
  by_cases reply : ∃ a, d = .reply a ∧ s.external.current = some pid1
  · obtain ⟨a,rfl,cur⟩ := reply
    exact one_reply inv mi cur step found phase nr one
  by_cases active : ∃ a, d = .resume pid1 a
  · obtain ⟨a,rfl⟩ := active
    obtain ⟨g,m,actor,entry,prior,pre,post,was,ph,history,trace,_⟩ := (KernelFrame.resume mi step).trace
    obtain rfl := (history.self t found).2.2.1 e (.inl ⟨_,phase⟩)
    rcases writeWait_of_args (src.extra.stop.pid1WaitArgs was ph) nr with ⟨file,addr,count,done_,rfl⟩ | ⟨it,rfl⟩
    · obtain ⟨rfl,rfl⟩ := old was ph nr one
      obtain ⟨_,row,group,_,_⟩ := mi.pid1.pid1Process.task
      cases Option.some.inj (was.symm.trans row)
      have eq := one_retry (pre.host ▸ mi.pid1.pid1Process.rootNamespace) group trace
        (by simpa only [KernelData.task?,post.tasks] using found) phase
      cases eq
      exact ⟨rfl,rfl⟩
    · have eq := (pid1_retry_references mi was ph step found phase).2 true
      cases eq
  · obtain ⟨_,was,prior⟩ := (privconst% ProvableZdr.Gate.Proof.Machine.Quiet.Handlers.PipeWaitSource
      ProvableZdr.Gate.Proof.Quiet.Handlers.PipeWaitSlots.passive_wait) inv mi step found phase rfl
        (fun a eq cur => reply ⟨a,eq,cur⟩) (fun a eq => active ⟨a,eq⟩)
    exact old was prior nr one

theorem parentOne_of_source {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s) : ParentOne s :=
  SourceFacts.carried (X := fun _ s => ParentOne s) (by
    intro b s _ loaded t e f addr n d found phase
    obtain ⟨_,row,user⟩ := (boot_pid1_process loaded).2
    cases Option.some.inj (row.symm.trans found)
    rw [phase] at user
    contradiction) (fun arch facts old accepted => one_step arch facts old accepted) inv src

end ProvableZdr.Gate.Proof.Quiet.Handlers.PipeWriteQueue
