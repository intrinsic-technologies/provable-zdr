import ProvableZdr.Gate.Proof.Sub.ChildSetup.RunStep

namespace ProvableZdr.Gate.Proof.Sub.ChildSetup
open Spec Spec.Gate LinuxUser LinuxUserProofs Extra ChildTrack ChildExecPath SealSite.ChildGate

private theorem pendingPath {h s w tid n} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (other : tid ≠ pid1) (gate : childExecutable s tid ≠ some 4) (call : KernelData.PendingSyscall s.external tid)
    (nr : Engine.syscallNumber call.entry.context = BitVec.ofNat 64 n) (small : n < 2^32)
    (notReporter : ∀ w ∈ failWrappers, w.nr ≠ n) : PathState s tid := by
  obtain ⟨_,found,issued⟩ := pendingSyscall_lookup call
  obtain ⟨pre,f,tail,p,ph,cut,birth,live,walk⟩ :=
    incarnation src.extra.childTrack inv.endpoint.refined.lifetime.domain other found
  obtain ⟨j,rfl⟩ := setup_of_pending walk.last call nr small notReporter gate
  have state := SetupFrame.along_of_exec inv src other forkSpill forkEngine
    ExecIsolation.CompleteNoGrowthProof.execNoGrowth outsideKept cut birth live walk
  apply (state.resolve_left ?_).path
  intro out
  rcases out _ found with engine | ⟨_,exits⟩
  · exact gate engine
  · cases issued.symm.trans exits

/-- The archived limit registers supply the exact old-limit and input pointers. -/
theorem child_limit_case {h s w u tid answers es} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (other : tid ≠ pid1) (gate : childExecutable s tid ≠ some 4) (call : KernelData.PendingSyscall s.external tid)
    (pending : s.external.pendingSyscall? tid = some call) (nr : Engine.syscallNumber call.entry.context = 302) :
    StepCase h s u es (.reply answers) := by
  have path := pendingPath (n := 302) inv src other gate call nr (by decide) (by decide)
  obtain ⟨pc,ret,listed⟩ := (src.machine.childCalls.gate.pending tid other call gate).row
  rw [nr] at listed
  have ip : pc.toNat = 0x400136 :=
    (by decide +kernel : ∀ a ∈ Coverage.syscallRows, a.2 = 302 → a.1 = 0x400136) _ listed rfl
  have afterIp : call.entry.returnPoint.rip.toNat = 0x400138 := by
    rw [ret,BitVec.toNat_inj.mp (show pc.toNat = (0x400136 : BitVec 64).toNat from ip)]
    rfl
  let r : Extra.Resume := ⟨true,call.entry.returnPoint.rip.toNat,call.entry.context⟩
  have saved : taskResume? s tid = some r :=
    (privconst% ProvableZdr.Gate.Proof.Machine.ExtraDefs ProvableZdr.Gate.Proof.Extra.resume_of_pending) call
  have regs := path.limits r saved
  apply StepCase.limitReply call other pending nr (regs.output (.inr ⟨rfl,afterIp⟩))
  have pair : (Engine.syscallArguments call.entry.context).arg3 = 0x447bb0 := regs.pair (.inr ⟨rfl,afterIp⟩)
  intro _
  rw [pair]
  exact limit_pair_readable path.storage.memory call

/-- An execve refused before commit preserves the post-wrapper return slot. -/
theorem child_exec_return {h s w u tid answers es r val} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (other : tid ≠ pid1) (gate : childExecutable s tid ≠ some 4) (call : KernelData.PendingSyscall s.external tid)
    (pending : s.external.pendingSyscall? tid = some call) (nr : Engine.syscallNumber call.entry.context = 59)
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r) (returns : r.outcome = .returns val)
    (step : Engine.step P s (.reply answers) = .next u es) : ChildTrack rules (h ++ [⟨s,.reply answers,u,es⟩]) u := by
  have mi := src.machine
  have path := pendingPath (n := 59) inv src other gate call nr (by decide) (by decide)
  have kernel := ExecIsolation.ExecReplyPathProof.returns_kernel call mi nr
    (ExecIsolation.CompleteNoGrowthProof.execNoGrowth call src other path pending nr) ran returns
  apply (privconst% ProvableZdr.Gate.Proof.Machine.Extra.ChildTrackReply
    ProvableZdr.Gate.Proof.Extra.ChildTrack.track_returning_post) .exec rfl inv mi src.prefixMachine src.extra.transfers
    src.extra.childTrack other pending (by rw [nr]; rfl) _ step
  intro result raw
  cases Except.ok.inj (raw.symm.trans ran)
  have row := (pendingSyscall_lookup call).2.1
  have same : Rseq.scheduleRefresh call.task = call.task := by
    have free := mi.childCalls.rseq tid call.task row
    have flag := mi.childCalls.refresh mi.procs.choose_spec.tasks row
    unfold Rseq.scheduleRefresh
    rw [show call.task.rseq.isSome = call.task.rseqNotify by rw [free,flag]; rfl]
  -- The cleared RLIMIT_NPROC flag sits in the credentials, which `returnTask` does not read.
  have keep : returnTask (Rseq.scheduleRefresh (LinuxLemmas.Execve.limitCleared call.task)) = returnTask call.task := by
    have shift : returnTask (Rseq.scheduleRefresh (LinuxLemmas.Execve.limitCleared call.task)) =
        returnTask (Rseq.scheduleRefresh call.task) := rfl
    rw [shift, same]
  have rows : ∀ id, (r.kernel.task? id).map returnTask = (s.external.task? id).map returnTask := by
    intro id
    rcases kernel with eq | eq | eq <;> rw [eq]
    all_goals
      rw [task?_setTask]
      split
      · subst id
        rw [row]
        first
          | exact congrArg some keep
          | rfl
      · rfl
  have pid1Row : r.kernel.task? pid1 = s.external.task? pid1 := by
    rcases kernel with eq | eq | eq <;> rw [eq]
    all_goals rw [task?_setTask, ite_eq_right other]
  have frame : ReturnFrame s.external r.kernel := by
    refine ⟨rows,?_,?_,?_,?_,?_,?_⟩
    all_goals rcases kernel with eq | eq | eq <;> rw [eq] <;> rfl
  have ready := Files.DeliveryReady.of_process mi.pid1.pid1Process mi.defaultActions
  refine ⟨val,returns,frame,⟨?_,?_,?_⟩,?_⟩
  · rcases kernel with eq|eq|eq <;> rw [eq] <;> exact ready.root
  · rw [pid1Row]; exact ready.init
  · rcases kernel with eq|eq|eq <;> rw [eq] <;> exact ready.actions
  · intro id t found
    have mapped := rows id
    rw [found] at mapped
    cases old : s.external.task? id with
    | none => rw [old] at mapped; cases mapped
    | some t0 =>
      rw [old] at mapped
      have mapped' : some (returnTask t) = some (returnTask t0) := mapped
      have proc : t.process = t0.process := congrArg ReturnTask.process (Option.some.inj mapped')
      rw [proc]
      exact mi.procs.choose_spec.leaders id t0 old

/-- Committing the child's pending execve records the actual /engine image. -/
theorem child_exec_commit_case {h s w u tid answers es r ip sp} (inv : Invariant installed h s w)
    (src : SourceFacts h s) (other : tid ≠ pid1) (gate : childExecutable s tid ≠ some 4)
    (call : KernelData.PendingSyscall s.external tid) (pending : s.external.pendingSyscall? tid = some call)
    (nr : Engine.syscallNumber call.entry.context = 59)
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r)
    (out : r.outcome = .executes ip sp) (done_ : Engine.completeSyscall P s tid r = .next u es) :
    StepCase h s u es (.reply answers) := by
  have path := pendingPath (n := 59) inv src other gate call nr (by decide) (by decide)
  apply StepCase.exec (tid := tid) _ (ExecIsolation.ExecReplyPathProof.executes_outside inv src.machine other path call nr ran out done_)
  obtain ⟨cur,found,phase⟩ := pendingSyscall_lookup call
  have source : Syscalls.execute s.external (59#64) (Engine.syscallArguments call.entry.context) answers
      (Engine.cpuInfo P) = .ok r := by rwa [nr] at ran
  simp [executed,cur,found,phase,pending,nr]
  rw [source]
  simp [out, Id.run] <;> rfl

/-- A loader-death event for inode four records the cause on an exiting child.
A child removed by the completion retires on that same reply. -/
theorem child_exec_loader_death {h s w u tid answers es r} (inv : Invariant installed h s w)
    (src : SourceFacts h s) (other : tid ≠ pid1) (gate : childExecutable s tid ≠ some 4)
    (call : KernelData.PendingSyscall s.external tid) (nr : Engine.syscallNumber call.entry.context = 59)
    (death : Event.execLoaderDeath tid.toProcessId 4 ∈ r.events) (out : r.outcome = .exits)
    (done_ : Engine.completeSyscall P s tid r = .next u es)
    (step : Engine.step P s (.reply answers) = .next u es) : ChildTrack rules (h ++ [⟨s,.reply answers,u,es⟩]) u := by
  obtain ⟨pre, f, tail, p, ph, cut, birth, live, walk⟩ :=
    incarnation src.extra.childTrack inv.endpoint.refined.lifetime.domain other (Option.get_mem call.present)
  obtain ⟨j, rfl⟩ := setup_of_pending walk.last call (n := 59) nr (by decide) (by decide) gate
  have dup := dupNumber_of_other_pending call (src.machine.childCalls.gate.pending tid other call gate)
    (by rw [nr]; decide)
  obtain ⟨rfl, _, _⟩ := pending_post .exec rfl walk.last dup call (by rw [nr]; rfl)
  have record : RecordedPhase h s tid (.setup 3) := ⟨pre, f, tail, p, cut, birth, live, walk⟩
  have emitted : es.any (loaderDeathEvent · tid) = true := by
    rw [(completeSyscall_exits out done_).2.1]
    exact List.any_eq_true.mpr ⟨_, death, by simp [loaderDeathEvent]⟩
  exact (record.exitReply (cause := .loaderDeath) trivial other call.selected step ⟨rfl, emitted⟩
    (exiting_target out done_)).childTrack
    (headerNoChild_step_of_run inv src.machine src.prefixMachine src.extra.transfers src.extra.childTrack.1
      (fun _ impossible => nomatch impossible) step)

end ProvableZdr.Gate.Proof.Sub.ChildSetup
