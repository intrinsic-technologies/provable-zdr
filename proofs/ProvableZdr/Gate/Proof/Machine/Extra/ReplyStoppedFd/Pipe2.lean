import ProvableZdr.Gate.Proof.Machine.Extra.ReplyStoppedFd.Attempt
import ProvableZdr.Gate.Proof.Machine.Extra.ReplyStoppedFd.Resources
import ProvableZdr.Gate.Proof.Machine.Extra.PipeReply
import ProvableZdr.Gate.Proof.Machine.Extra.PipeReadRetry
import ProvableZdr.Gate.Proof.Sub.Pid1FdSources.PreparedPair

namespace ProvableZdr.Gate.Proof.Extra.KernelStop.ReplyCases
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs Syscalls

theorem pipe2Stopped_of_handler
    (safe : HandlerAt 293 (Handler.returning fun raw => growingStacks (Pipe.create raw.arg1 (raw.arg2.setWidth 32)))) :
    Stopped 293 :=
  stopped_of_handler rfl safe

/-- lean-x86: `pipe2` first reads an optional leading `ENFILE`/`ENOMEM` answer
(`Pipe.Allocation.read`). It only peeks and consumes answers. -/
private theorem allocationRead (g : KernelData) : ReadStep g Pipe.Allocation.read := by
  have answer : ReadStep g readAnswer :=
    (privconst% ProvableZdr.Gate.Proof.Machine.Extra.WriteCopy ProvableZdr.Gate.Proof.Extra.KernelStop.WriteStep.answer) g
  have discarded : ReadStep g (Functor.discard readAnswer : SysM PUnit) := by
    rw [show (Functor.discard readAnswer : SysM PUnit) = (readAnswer >>= fun _ => pure ()) from rfl]
    exact ReadStep.of_bind answer (fun _ => ReadStep.of_pure g _)
  have context : ReadStep g (get : SysM Context) := fun _ same growth => ⟨same,growth,Nat.le_refl _⟩
  unfold Pipe.Allocation.read readLeadingError? peekError? peekAnswer?
  repeat' ((try dsimp only) <;> first
    | with_reducible exact discarded
    | with_reducible exact context
    | with_reducible apply ReadStep.of_pure
    | with_reducible apply ReadStep.of_invalid
    | with_reducible refine ReadStep.of_bind ?_ (fun _ => ?_)
    | split)

/-- For the measured flags, descriptor choice and the eight-byte copy are the
only parts that read answers. Installation after the copy is total. -/
private theorem pipeAttempt {k : KernelData} {t tab p lim sp}
    (task : k.currentTask? = some t) (sid : t.space = ⟨0⟩)
    (table : k.currentFileTable? = some tab) (proc : k.currentProcess? = some p)
    (known : p.limits.limit RLIMIT_NOFILE = .known lim) (space : k.currentSpace? = some sp)
    (pages : WriterPages k) (addr : BitVec 64) : FailedAttempt k (Pipe.create addr 0x80000) := by
  unfold Pipe.create
  simp (config := {decide := true}) only [ite_false]
  repeat' (try dsimp only) <;> first
    | with_reducible apply FailedAttempt.ret
    | with_reducible apply FailedAttempt.branch
    | with_reducible refine FailedAttempt.before AttemptRead.state (fun _ => ?_)
    | with_reducible refine FailedAttempt.before (AttemptRead.table table) (fun _ => ?_)
    | with_reducible refine FailedAttempt.before (AttemptRead.limit proc known) (fun _ => ?_)
    | with_reducible refine FailedAttempt.before AttemptRead.answer (fun _ => ?_)
    | with_reducible refine FailedAttempt.before (AttemptRead.liftStep fun g _ => allocationRead g) (fun _ => ?_)
    | with_reducible refine FailedAttempt.before (AttemptRead.reservation ..) (fun _ => ?_)
    | with_reducible refine FailedAttempt.before (AttemptRead.bytes pages task sid space ..) (fun _ => ?_)
    | with_reducible refine FailedAttempt.before (AttemptRead.task task) (fun _ => ?_)
    | split
  all_goals
    intro c frame active why failed
    simp only [List.forIn_cons,List.forIn_nil,bind_assoc,pure_bind] at failed
    cases failed

private theorem sweptPipe {k g u : KernelData} {t : Task}
    (growth : KernelFrame.Grows k g) (caller : g.currentTask? = some t)
    (done_ : PipeReply.Done g t.space u) (clean : VM.NoKvm k) :
    ∃ task, u.currentTask? = some task ∧ VM.NoKvm u := by
  refine ⟨t,?_,done_.noKvm growth clean⟩
  rcases done_ with frame | ⟨m,_,_,_,_,_,_,frame,_,_,_,rfl⟩ <;> rw [frame.kernel] <;> exact caller

theorem pipe2Stopped : Stopped 293 := by
  apply pipe2Stopped_of_handler
  intro h s w tid answers inv src call pending turn nr
  obtain rfl : tid = pid1 := pid1_of_reply_number src.machine turn call.selected call (by rw [nr]; decide)
  obtain ⟨_,_,_,prep,_⟩ := Sub.Pid1FdSources.PipeSlots.pending_allocation inv src call nr
  obtain ⟨other,atCall,_,_,flags,_⟩ := prep.call
  have same : other = call := Option.some.inj (atCall.symm.trans pending)
  subst other
  obtain ⟨cur,atTask,phase⟩ := pendingSyscall_lookup call
  obtain ⟨_,facts⟩ := src.machine.procs
  obtain ⟨⟨p,group⟩,⟨sp,spAt⟩,⟨tab,tabAt⟩,_⟩ := KernelFrame.task_resources facts.tasks atTask
    (by simp [Task.holdsResources,Task.exitWork,phase])
  obtain ⟨lim,known⟩ := pid1_nofile inv src ((facts.leaders pid1 _ atTask) ▸ group)
  have sid := inv.endpoint.refined.machine.images.taskSpace _ atTask
  let c : Context := {kernel := s.external, answers, cpu := Engine.cpuInfo P}
  let addr := (Engine.syscallArguments call.entry.context).arg1
  let op := Pipe.create addr 0x80000
  change SafeHandlerResult ((Outcome.returns <$> growingStacks (Pipe.create addr
    ((Engine.syscallArguments call.entry.context).arg2.setWidth 32))).run c)
  rw [flags]
  change SafeHandlerResult ((Outcome.returns <$> growingStacks op).run c)
  rw [StateT.run_map]
  cases result : (growingStacks op).run c with
  | error why =>
    have one (k : KernelData) (a : List Answer) (growth : KernelFrame.Grows s.external k)
        (err : Stop) (failed : op.run {c with kernel := k, answers := a, failedGrowths := some []} = .error err) :
        ReadStop k {c with kernel := k, answers := a, failedGrowths := some []} err := by
      have caller := ReplyCopy.current_of_growth growth call
      have stable := CopyGrowth.kernel_after_growth growth
      have table : k.currentFileTable? = some tab := by
        rw [KernelData.currentFileTable?,caller]; change k.fileTable? call.task.fileTable = some tab; rw [stable]; exact tabAt
      have proc : k.currentProcess? = some p := by
        rw [KernelData.currentProcess?,caller]; change k.process? call.task.process = some p; rw [stable]; exact group
      have present := (privconst% ProvableZdr.Gate.Proof.Machine.Extra.PipeReadRetry
        ProvableZdr.Gate.Proof.Extra.KernelStop.growth_space) growth (Option.isSome_iff_exists.mpr ⟨sp,spAt⟩)
      obtain ⟨space,atSpace⟩ := Option.isSome_iff_exists.mp present
      have memory : k.currentSpace? = some space := by simp [KernelData.currentSpace?,caller,atSpace]
      exact pipeAttempt caller sid table proc known memory (WriteStep.pages_after_growth inv growth)
        addr _ rfl (by intro nope; cases nope) err failed
    exact retry_stop (ctx := c) (fun k a e g bad => (one k a g e bad).quiet)
      (fun k a sid start n left g bad =>
        ⟨(one k a g _ bad).packet _ _ _ _ rfl, (one k a g _ bad).upper _ _ _ _ rfl⟩) result
  | ok pair =>
    obtain ⟨v,last⟩ := pair
    have history : ∃ g, KernelFrame.Grows s.external g ∧ PipeReply.Done g call.task.space last.kernel := by
      apply KernelFrame.stack_retries (Q := fun _ k => ∃ g, KernelFrame.Grows s.external g ∧
        PipeReply.Done g call.task.space k) _ result
      intro c last _ growth ran
      exact ⟨_,growth,PipeReply.pipe_done (ReplyCopy.current_of_growth growth call) _ _ (.refl ..) ran⟩
    obtain ⟨g,grow,done_⟩ := history
    exact sweptPipe grow (ReplyCopy.current_of_growth grow call) done_ src.machine.pid1.noKvm

end ProvableZdr.Gate.Proof.Extra.KernelStop.ReplyCases
