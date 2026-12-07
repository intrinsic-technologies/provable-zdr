import ProvableZdr.Gate.TraceProofs.PrefixReplies
import ProvableZdr.Gate.Proof.Machine.Child
import LinuxUserProofs.VM.LoadImage

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay.Src
open Spec Spec.Gate ProvableZdr.Gate.FrameProofs LinuxUser LinuxUserProofs LinuxUserProofs.VM

/-- The output queues and both readers for a live recorded child. A pipe's filesystem
node plays no role in writing bytes. -/
def SinkLayoutAgree (run : ChildRun) (j s : KernelState) : Prop :=
  ∀ t, j.external.task? run.tid = some t → t.exitWork = none →
    ∃ p q, j.external.pipe? run.sink = some p ∧ s.external.pipe? soloPorts.sink = some q ∧
      p.buffers = q.buffers ∧ p.cachedPages = q.cachedPages ∧
      j.external.pipeHasReader run.sink = true ∧ s.external.pipeHasReader soloPorts.sink = true

/-- Reflecting either saved wait at the successors contradicts the standalone
prefix guarantee. This is the waiting clause of `ReplyOutcome`. -/
theorem noJointWriteWait {run : ChildRun} {finish : KernelState} {loaded past s next answers events}
    (safe : Llama2c.PrefixSafe loaded run.tid soloPorts) (hist : AdmittedEdges loaded past s)
    (live : ∀ edge ∈ past, Ladder.exitStatus? edge.events = none)
    (step : Engine.step P s (.reply answers) = .next next events)
    (waits : ∀ t e, finish.external.task? run.tid = some t → ChildWaiting t.phase e →
      ∃ st, next.external.task? run.tid = some st ∧ ChildWaiting st.phase e)
    {t e} (found : finish.external.task? run.tid = some t) : ¬ ChildWaiting t.phase e := by
  intro waited
  obtain ⟨st, row, wait⟩ := waits t e found waited
  have clean := ((safe_after_decision safe hist live step).completions run.tid st row).2
  rcases wait with ⟨w,blocked⟩ | ⟨code,intr⟩
  · exact clean.1 _ _ blocked
  · exact clean.2 _ _ intr

/-- Once the pipe pass has been mirrored down to a blocking syscall result, the
model admits the reply and keeps the caller's blocked row. Prefix safety excludes it. -/
theorem noSoloBlockingWrite {loaded past s tid ports t e answers k task wait}
    (safe : Llama2c.PrefixSafe loaded tid ports) (hist : AdmittedEdges loaded past s)
    (live : ∀ edge ∈ past, Ladder.exitStatus? edge.events = none)
    (site : PendingEntry s tid t e)
    (ran : Syscalls.execute s.external (e.context.get .rax &&& 0xffffffff)
      (Engine.syscallArguments e.context) answers (Engine.cpuInfo P) = .ok ⟨.blocked,k,[]⟩)
    (current : k.current = some tid) (found : k.task? tid = some task)
    (blocked : task.phase = .blocked e wait) : False := by
  have kept := site.areasKept_of_prefix safe hist live ran
  obtain ⟨ref,pending,row,entry⟩ := pendingSyscall?_of site.current site.found site.phase
  have reply : Engine.step P s (.reply answers) = Engine.completeSyscall P s tid ⟨.blocked,k,[]⟩ := by
    simp only [Engine.step,site.current,Option.isNone_some,Bool.false_and,Bool.false_eq_true,
      ite_false,pending,Engine.replySyscall,Engine.seccompVerdict,row,site.filters,entry,syscallNumber_eq,ran]
  have impossible {next : KernelState} (step : Engine.step P s (.reply answers) = .next next [])
      {u : Task} (atTask : next.external.task? tid = some u) (phase : u.phase = .blocked e wait) : False :=
    ((safe_after_decision safe hist live step).completions tid u atTask).2.1 e wait phase
  change Rseq.areasKept s.external k = true at kept
  have rowBlocked : k.task? tid = some {task with phase := .blocked e wait} := by rw [← blocked,found]
  simp only [Engine.completeSyscall,Rseq.guardTransition,kept,ite_true,current,rowBlocked,
    beq_self_eq_true,Bool.and_true,bne_self_eq_false,Bool.false_eq_true,ite_false] at reply
  split at reply
  · exact impossible reply found blocked
  · refine impossible reply (u := Rseq.scheduleRefresh task) ?_ blocked
    change (Rseq.scheduleRefreshFor k tid).task? tid = _
    simp [Rseq.scheduleRefreshFor,task?_modifyTask,found]

end ProvableZdr.Gate.Proof.Extra.EngineReplay.Src
