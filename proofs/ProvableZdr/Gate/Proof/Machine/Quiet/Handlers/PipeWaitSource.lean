import ProvableZdr.Gate.Proof.Machine.Quiet.Handlers.PipeWaitSlots
import ProvableZdr.Gate.Proof.Machine.Carried
import ProvableZdr.Gate.Contracts.Wire.ReadWaitDecision
import ProvableZdr.Gate.Proof.Machine.Pid1PauseWait
import ProvableZdr.Gate.Proof.Machine.Extra.RetryReferenceStep
import ProvableZdr.Gate.LinuxLemmas.ExternalPipe

/-! A descriptor owns every reference of a blocked pipe transfer. At a newly blocked read or
write, the handler supplies the identity. Reblocking preserves it, and a passive step keeps
both the blocked phase and PID 1's table. -/

namespace ProvableZdr.Gate.Proof.Quiet.Handlers.PipeWaitSlots
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs
open Contracts.Wire Sub.KfFields.ParentSession Sub.Pid1OpenSites

private theorem parent_reply (frame : Pid1FdsFrame) {h s w u es answers}
    (inv : Invariant installed h s w) (mi : MachineInv s) (cur : s.external.current = some pid1)
    (step : Engine.step P s (.reply answers) = .next u es) : ParentHeads u := by
  intro t e wait f found phase number head
  obtain ⟨old,row,pending | ⟨_,prior⟩ | ⟨_,interrupted⟩⟩ :=
    carried_before_block (Pid1Phase.reply inv mi step) found phase
  · obtain ⟨call,atCall,_,ent⟩ := pendingSyscall?_of cur row pending
    have allow := mi.pid1.pid1Process.seccomp call
    have finish := step
    simp only [Engine.step,cur,Option.isNone_some,Bool.false_and,Bool.false_eq_true,ite_false,
      atCall,Engine.replySyscall,allow] at finish
    cases ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
        (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) with
    | error stop => rw [ran] at finish; cases stop <;> contradiction
    | ok r =>
      rw [ran] at finish
      obtain ⟨handled, noExec⟩ := Pid1Phase.handler_kept inv mi atCall ran
      have blocked := CallPolicy.completionBlocked finish handled.2.1 ⟨handled.2.2,noExec rfl⟩ found phase
      rw [← ent] at number
      rcases number with rd | wr
      · exact read_reply mi call rd (rd ▸ ran) blocked finish found phase head
      · have eq := frame inv mi step (.inl ⟨answers,rfl⟩) (by
          intro _ other _ hit
          cases Option.some.inj (atCall.symm.trans hit)
          rw [wr]
          decide)
        exact write_reply mi call wr (wr ▸ ran) blocked finish eq found phase head
  · obtain ⟨_,procs⟩ := mi.procs
    have valid := procs.tasks
    simp [KernelData.tasksValid,KernelData.currentTask?,cur,row,prior] at valid
  · exact (mi.pid1Ctx.not_interrupted row interrupted).elim

/-- A passive task's wait may name a retired child in place of its original PID.
A wait with a referenced open file cannot be that child wait. -/
private theorem passive_wait {h s w d u es t e reason file}
    (inv : Invariant installed h s w) (mi : MachineInv s) (step : Engine.step P s d = .next u es)
    (found : u.external.task? pid1 = some t) (phase : t.phase = .blocked e reason)
    (head : reason.references.head? = some file)
    (reply : ∀ a, d = .reply a → s.external.current ≠ some pid1)
    (resume : ∀ a, d ≠ .resume pid1 a) : Coverage.WaitingAt s.external pid1 e reason := by
  have exactWait (back : Sub.KfFields.ParentRaw.WaitBack s.external u.external) :=
    back.exact_wait (fun addr usage eq => by subst reason; cases head) ⟨t, found, phase⟩
  cases d with
  | run i => exact Coverage.WaitsKept.run mi step _ _ _ ⟨t, found, phase⟩
  | schedule tid =>
    have ready := Files.DeliveryReady.of_process mi.pid1.pid1Process mi.defaultActions
    exact (ScheduleRows.schedule ready step).waits _ _ _ ⟨t, found, phase⟩
  | network id ev => exact Coverage.WaitsKept.network step _ _ _ ⟨t, found, phase⟩
  | trigger id ans => exact (Pid1Phase.trigger inv mi step).elim
  | externalPipeEnd _ => external_pipe_end
  | reapExternal id => exact (Pid1Phase.reapExternal inv mi step).elim
  | resume tid a =>
    have off : pid1 ≠ tid := fun eq => resume a (eq ▸ rfl)
    exact exactWait ⟨fun row => (KernelFrame.resume mi step).passive.waits _ _ _ off row⟩
  | reply a =>
    rcases Coverage.reply_cases mi.seccomp step with ⟨_, _, notify, _⟩ | ⟨tid, cur, branch⟩
    · obtain ⟨_, procs⟩ := mi.procs
      simp [KernelData.notifyParent, procs.noNotification] at notify
    have child : tid ≠ pid1 := fun eq => reply a rfl (eq ▸ cur)
    rcases branch with ⟨_, _, pending, ran, done_⟩ | ⟨_, _, _, row, ph, ran, done_⟩ |
        ⟨_, _, row, ph, _, _⟩ | ⟨_, _, _, _, row, ph, ran, done_⟩
    · exact exactWait (Sub.KfFields.ParentRaw.completed mi pending child ran done_)
    · have raw := (privconst% ProvableZdr.Gate.Proof.Machine.Pid1PauseWait
        ProvableZdr.Gate.Proof.Pid1PauseWait.exitRaw) mi cur row ph ran
      have handled := (Pid1Phase.exit_kept inv mi cur row ph ran).1
      exact exactWait (raw.trans (.kept (ScheduleRows.complete handled.2.1 handled.2.2 done_).waits))
    · exact (ChildCases.noExecPhase mi row ph).elim
    · exact (StartFields.completed mi row ph ran done_).waits _ _ _ ⟨t, found, phase⟩

private theorem step (frame : Pid1FdsFrame) {h s w d u es}
    (inv : Invariant installed h s w) (mi : MachineInv s) (old : ParentHeads s)
    (accepted : Engine.step P s d = .next u es) : ParentHeads u := by
  intro t e wait f found phase nr head
  by_cases reply : ∃ a, d = .reply a ∧ s.external.current = some pid1
  · obtain ⟨a,rfl,cur⟩ := reply
    exact parent_reply frame inv mi cur accepted found phase nr head
  have skip : fdReply ⟨s,d,u,es⟩ = none := by
    cases d <;> try rfl
    case reply a => exact ite_eq_right (fun cur => reply ⟨a,rfl,cur⟩)
  have tables := fdsEq_of_skip frame inv mi accepted skip
  by_cases active : ∃ a, d = .resume pid1 a
  · obtain ⟨a,rfl⟩ := active
    obtain ⟨_,_,actor,entry,prior,_,_,was,ph,history,_,_⟩ := (KernelFrame.resume mi accepted).trace
    have same := (history.self t found).2.2.1 e (.inl ⟨wait,phase⟩)
    have ref := (Extra.KernelStop.pid1_retry_references mi was ph accepted found phase).1
    apply OwnSlot.forth tables was found
    exact old was ph (same ▸ nr) (ref.trans head)
  · obtain ⟨b,was,prior⟩ := passive_wait inv mi accepted found phase head (fun a eq cur => reply ⟨a,eq,cur⟩) (fun a eq => active ⟨a,eq⟩)
    exact OwnSlot.forth tables was found (old was prior nr head)

/-- The source-local descriptor frame supplies transport while a caller waits. -/
theorem parentHeads (frame : Pid1FdsFrame) {h s w} (inv : Invariant installed h s w)
    (src : SourceFacts h s) : ParentHeads s :=
  SourceFacts.carried (X := fun _ s => ParentHeads s) (by
    intro b s _ loaded t e wait f found phase
    obtain ⟨init,row,user⟩ := (boot_pid1_process loaded).2
    cases Option.some.inj (row.symm.trans found)
    rw [phase] at user
    contradiction) (fun arch facts old accepted => step frame arch facts.machine old accepted) inv src

/-- Matches the four alternatives of `IoRetry.PipeTransferWait` and the conclusion
of `IoRetry.Retains`. -/
theorem pipeWaitRetained_of_source (frame : Pid1FdsFrame) (safe : Llama2c.PrefixConfined engineElf) {h s w tid task entry wait}
    (inv : Invariant installed h s w) (src : SourceFacts h s)
    (found : s.external.task? tid = some task) (blocked : task.phase = .blocked entry wait)
    (pipe : (∃ f b n, wait = .pipeRead f b n) ∨ (∃ f bs n, wait = .pipeReadv f bs n) ∨
      (∃ f b n d, wait = .pipeWrite f b n d) ∨ (∃ f bs n d, wait = .pipeWritev f bs n d)) :
    ∀ f ∈ wait.references, Pid1DescriptorRetains s f := by
  intro f mem
  by_cases init : tid = pid1
  · subst tid
    have args := src.extra.stop.pid1WaitArgs found blocked
    have own (num : Engine.syscallNumber entry.context = 0 ∨ Engine.syscallNumber entry.context = 1)
        (head : wait.references.head? = some f) : Pid1DescriptorRetains s f := by
      obtain ⟨table,fd,d,tab,slot,id⟩ := parentHeads frame inv src found blocked num head
      exact ⟨task.fileTable,table,fd,d,tab,slot,id⟩
    rcases pipe with ⟨g,b,n,rfl⟩ | ⟨g,bs,n,rfl⟩ | ⟨g,b,n,d,rfl⟩ | ⟨g,bs,n,d,rfl⟩
    · cases List.mem_singleton.mp mem
      exact own (.inl args.1) rfl
    · cases List.mem_singleton.mp mem
      first | exact own (.inl args.1) rfl | exact False.elim args
    · cases List.mem_singleton.mp mem
      exact own (.inr args) rfl
    · exact (Extra.KernelStop.measured_not_writev (src.machine.pid1Ctx.blocked found blocked) args).elim
  · exact child_of_source inv src safe init found blocked mem

end ProvableZdr.Gate.Proof.Quiet.Handlers.PipeWaitSlots
