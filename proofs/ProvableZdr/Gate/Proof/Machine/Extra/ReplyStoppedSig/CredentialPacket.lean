import ProvableZdr.Gate.Proof.Machine.Extra.ReplyStoppedFd.Packet
import ProvableZdr.Gate.Proof.Machine.Extra.ChildCredentials

namespace ProvableZdr.Gate.Proof.Extra.KernelStop.ReplyCases
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs Syscalls

/-- The host maps both ID spaces identically. The selected task supplies the optional
capability and saved-ID data inspected by the native credential checks. -/
def CredentialReady (k : KernelData) (task : Task) : Prop :=
  k.hostFacts.uidMap = .known IdMap.initial ∧ k.hostFacts.gidMap = .known IdMap.initial ∧
  task.credentials.capabilities.setuid.isSome ∧ task.credentials.capabilities.setgid.isSome ∧
  task.credentials.sgid.isSome

/-- lean-x86 `Setresid.execute` also stops with a gap in a process with another thread,
on a change of the real user ID with a queued signal other than `Info.unqueued` (the entry stays
charged to the old user), and when other tasks of the new user may exceed RLIMIT_NPROC. These are
the facts of the caller that rule the three out. -/
def SetresAlone (k : KernelData) (tid : Tid) (task : Task) : Prop :=
  k.onlyThread tid task.process = true ∧ ∃ p, k.process? task.process = some p ∧ p.exitedLeader = none ∧
    (∀ i ∈ task.pendingSignals ++ p.sharedPending, i = Signal.Info.unqueued i.number) ∧
    ∀ uid, (Setresid.limitFlag k uid != .clear && k.othersMayExceedProcessLimit tid p uid) = false

/-- `peekError?` leaves the context unchanged and gives the error of the first answer. -/
private theorem peekError_run (ctx : Context) :
    (peekError? : SysM (Option Errno)).run ctx =
      pure ((match ctx.answers with | .error e :: _ => some e | _ => none), ctx) := by
  rcases ctx with ⟨k, answers, evs, fg, cpu⟩
  cases answers with
  | nil => rfl
  | cons a rest => cases a <;> rfl

private theorem runIf {α : Type} (p : Prop) [Decidable p] (a b : SysM α) (c : Context) : (if p then a else b).run c = if p then a.run c else b.run c := by split <;> rfl

private theorem okBind {α β : Type} (a : α) (f : α → Except Stop β) : (Except.ok a >>= f) = f a := rfl

private theorem errQuiet {allowed c why} (h : (readErrorAnswer? allowed).run c = .error why) : Boot.QuietStop why := by
  have safe := SafeAction.errors (holds := fun _ => True) allowed c trivial
  rwa [h] at safe

private theorem errKeeps {allowed c err mid} (h : (readErrorAnswer? allowed).run c = .ok (err,mid)) : mid.kernel = c.kernel := by
  have safe := SafeAction.errors (holds := fun k => k = c.kernel) allowed c rfl
  rwa [h] at safe

set_option maxHeartbeats 1500000 in
private theorem checked {c : Context} {tid t} (sel : c.kernel.current = some tid)
    (row : c.kernel.currentTask? = some t) (ready : CredentialReady c.kernel t) (alone : SetresAlone c.kernel tid t)
    (kind : Setresid.Kind) (raw : RawArguments) {why}
    (bad : (Setresid.execute kind raw).run c = .error why) : Boot.QuietStop why := by
  obtain ⟨uid,gid,cu,cg,sg⟩ := ready
  obtain ⟨solo,p,group,leader,queued,nproc⟩ := alone
  obtain ⟨u,hu⟩ := Option.isSome_iff_exists.mp cu
  obtain ⟨g,hg⟩ := Option.isSome_iff_exists.mp cg
  obtain ⟨saved,hs⟩ := Option.isSome_iff_exists.mp sg
  have task : getCurrentTask.run c = .ok (t,c) := by
    simp only [getCurrentTask,StateT.run_bind,StateT.run_get,pure_bind,row]; rfl
  have proc : getProcess.run c = .ok (p,c) := by
    simp only [getProcess,StateT.run_bind,StateT.run_get,pure_bind,KernelData.currentProcess?,row,
      Option.bind_some,group]; rfl
  have cur : getCurrent.run c = .ok (tid,c) := by
    simp only [getCurrent,StateT.run_bind,StateT.run_get,pure_bind,sel]; rfl
  have req (m : IdMap) (f : MissingFact) : ((Recorded.known m).require f).run c = .ok (m,c) := rfl
  have quiet : ((t.pendingSignals ++ p.sharedPending).any fun info => info != Signal.Info.unqueued info.number) = false :=
    List.any_eq_false.mpr fun i m => by simpa [bne_iff_ne] using queued i m
  unfold Setresid.execute at bad
  by_cases empty : ([(Setresid.Arguments.decode raw).real, (Setresid.Arguments.decode raw).effective, (Setresid.Arguments.decode raw).saved].filterMap id).isEmpty = true
  · simp only [empty,ite_true] at bad; cases bad
  simp only [empty, Bool.false_eq_true, ite_false] at bad
  simp only [StateT.run_bind,task,StateT.run_get,okBind,pure_bind] at bad
  cases kind
  all_goals simp only [uid,gid,req,okBind,hu,hg,hs,show (IdMap.initial != IdMap.initial) = false by decide,decide_false,
    Bool.false_eq_true,Option.isNone_some, Bool.false_and, Bool.false_or,ite_false] at bad
  all_goals simp only [runIf,StateT.run_pure] at bad
  all_goals repeat' first | contradiction | (split at bad)
  -- lean-x86: the thread, queued-signal and RLIMIT_NPROC gaps, then the allocation `EAGAIN`
  -- boundary.
  all_goals simp only [StateT.run_bind,proc,cur,task,okBind,pure_bind,solo,leader,Option.isSome_none,
    Bool.not_true,Bool.or_false,Bool.false_or,Bool.false_eq_true,ite_false,quiet,nproc,runIf,StateT.run_pure,
    peekError_run] at bad
  all_goals repeat' first | contradiction | (split at bad)
  all_goals first
    | (cases bad; exact .environment _)
    | skip
  all_goals generalize eq : (readErrorAnswer? _).run c = result at bad
  all_goals cases result with
  | error reason =>
    cases bad
    exact errQuiet eq
  | ok pair =>
    obtain ⟨err,mid⟩ := pair
    have kept := errKeeps eq
    have changed (f : Task → Task) : (modifyCurrentTask f).run mid = .ok ((),{mid with kernel := mid.kernel.setTask tid (f t)}) := by
      have selected : getCurrent.run mid = .ok (tid,mid) := by
        simp only [getCurrent,StateT.run_bind,StateT.run_get,pure_bind,kept,sel]; rfl
      have who : getCurrentTask.run mid = .ok (t,mid) := by
        simp only [getCurrentTask,StateT.run_bind,StateT.run_get,pure_bind,kept,row]; rfl
      simp only [modifyCurrentTask,StateT.run_bind,selected,okBind,who]
      rfl
    cases err <;> try contradiction
    simp only [okBind,StateT.run_bind,changed,StateT.run_pure] at bad
    cases bad

theorem setresStopped_of_ready (kind : Setresid.Kind)
    (supply : ∀ {h s w tid}, Invariant installed h s w → SourceFacts h s →
      ∀ call : KernelData.PendingSyscall s.external tid,
      Engine.syscallNumber call.entry.context = ChildTrack.setresNumber kind →
      CredentialReady s.external call.task)
    (alone : ∀ {h s w tid answers}, Invariant installed h s w → SourceFacts h s →
      ∀ call : KernelData.PendingSyscall s.external tid, engineTurn s (.reply answers) = false →
      Engine.syscallNumber call.entry.context = ChildTrack.setresNumber kind →
      SetresAlone s.external tid call.task) : Stopped (ChildTrack.setresNumber kind) := by
  have which : catalog.lookup (ChildTrack.setresNumber kind) = some (Handler.returning (Setresid.execute kind)) := by cases kind <;> rfl
  apply stopped_of_handler which
  intro h s w tid answers inv src call pending turn nr
  let c : Context := {kernel := s.external,answers,cpu := Engine.cpuInfo P}
  let raw := Engine.syscallArguments call.entry.context
  obtain ⟨selected,found,_⟩ := pendingSyscall_lookup call
  have row : c.kernel.currentTask? = some call.task := by
    simp [c, KernelData.currentTask?,selected,found]
  change SafeHandlerResult ((Outcome.returns <$> Setresid.execute kind raw).run c)
  rw [StateT.run_map]
  cases ran : (Setresid.execute kind raw).run c with
  | error why => exact checked call.selected row (supply inv src call nr) (alone inv src call turn nr) kind raw ran
  | ok pair =>
    obtain ⟨value,last⟩ := pair
    have effect := (privconst% ProvableZdr.Gate.Proof.CrossTask ProvableZdr.Gate.Proof.setresidKernel) call.selected row ran
    change ∃ t, last.kernel.currentTask? = some t ∧ VM.NoKvm last.kernel
    rcases effect with same | ⟨cred,same⟩
    · rw [same]; exact ⟨_,row,src.machine.pid1.noKvm⟩
    · rw [same]
      refine ⟨{call.task with credentials := cred},?_,⟨src.machine.pid1.noKvm.files,src.machine.pid1.noKvm.vms⟩⟩
      unfold KernelData.currentTask?
      change s.external.current.bind _ = _
      rw [call.selected,Option.bind_some,task?_setTask]
      simp

end ProvableZdr.Gate.Proof.Extra.KernelStop.ReplyCases
