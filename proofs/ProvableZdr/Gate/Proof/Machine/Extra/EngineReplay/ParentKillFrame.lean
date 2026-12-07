import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.ParentKillKernel
import ProvableZdr.Gate.Proof.Machine.Extra.KillReply

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay
open Spec Spec.Gate ProvableZdr.Gate.FrameProofs LinuxUser LinuxUser.Syscalls LinuxUserProofs

/-- PID 1 resumes in user mode. Other tasks keep their phase even when the signal wakes
them. A group's exit can be committed during the call, and cannot be cleared by it. -/
structure ParentKillFrame (s u : KernelState) : Prop where
  current : u.external.current = some pid1
  phases : ∀ tid, tid ≠ pid1 →
    (u.external.task? tid).map Task.phase = (s.external.task? tid).map Task.phase
  unkilled : ∀ tid, Unkilled u tid → Unkilled s tid
  pipes : u.external.pipes = s.external.pipes

private def clean (p : Process) : Bool :=
  p.groupExit.isNone && p.exitStatus.isNone && p.leaderExitStatus.isNone

private def cleanBack (k u : KernelData) : Prop :=
  ∀ id, (u.process? id).any clean = true → (k.process? id).any clean = true

private theorem cleanModify (k : KernelData) (g : ProcessId) (f : Process → Process)
    (back : ∀ p, clean (f p) = true → clean p = true) : cleanBack k (k.modifyProcess g f) := by
  intro id hit
  rw [Procs.process?_modifyProcess] at hit
  split at hit
  · cases found : k.process? g with
    | none => simp_all
    | some p => subst_vars; simpa [found] using back p (by simpa [found] using hit)
  · exact hit

private theorem effectFrame {k u : KernelData} {g tid}
    (effect : Contracts.Sink.ChildKillEffect k g tid u) :
    KernelStop.KillReply.WakeRows k u ∧ cleanBack k u := by
  have rows := KernelStop.KillReply.wake_rows k g tid Signal.SIGKILL
  have wake : cleanBack k (k.wakeForSignal g tid Signal.SIGKILL).1 := by
    unfold KernelData.wakeForSignal
    dsimp only
    repeat' first
      | exact fun _ h => h
      | exact cleanModify _ _ _ (fun _ h => h)
      | split
  have queue (m : KernelData) (q : List Signal.Info) (old : cleanBack k m) :
      cleanBack k (m.modifyProcess g fun p => {p with sharedPending := q}) :=
    fun id hit => old id (cleanModify m g (fun p => {p with sharedPending := q}) (fun _ h => h) id hit)
  cases effect with
  | unchanged => exact ⟨fun _ => rfl, fun _ h => h⟩
  | queued q _ => exact ⟨rows,queue _ q wake⟩
  | committed q =>
    refine ⟨rows, fun id hit => queue _ q wake id (cleanModify _ g _ ?_ id hit)⟩
    intro p h
    simp [clean] at h

theorem parentKillFrame {h s w answers u es c} (inv : Invariant installed h s w)
    (src : SourceFacts h s) (step : Engine.step P s (.reply answers) = .next u es)
    (call : (Edge.mk s (.reply answers) u es).call = some c) (parent : c.tid = pid1)
    (number : c.nr = 62) : ParentKillFrame s u := by
  have scanned := Contracts.Attempt.call_reply rfl call
  rw [parent] at scanned
  obtain ⟨ref, _, nr, args, _⟩ := scanned
  obtain ⟨r, dispatch, done_⟩ := Files.pid1_dispatch inv.endpoint.pid1Process step call parent
  rw [number, args] at dispatch
  obtain ⟨last, body, _, _, sweep⟩ := Cleanup.OpenEvents.dispatch_outcome_release
    (body := Kill.execute) rfl dispatch
  have num := nr.symm.trans number
  obtain ⟨_, out, change⟩ := Procs.KillCall.handlerEffect inv ref (BitVec.eq_of_toNat_eq num) body
  obtain ⟨present, pending, _⟩ := Contracts.Attempt.ref_task ref
  obtain ⟨⟨_, _, tid, _, _, _, _, lo, hi, arg, _⟩, _⟩ :=
    inv.endpoint.refined.kill.pending ref.task ref.entry present (.inl pending) num
  have decoded : (⟨((Engine.syscallArguments ref.entry.context).arg1.setWidth 32).toNat⟩ : Tid) = tid := by
    simpa only [arg] using Contracts.Attempt.setWidth_tid hi
  rw [decoded] at change
  have other : tid ≠ pid1 := fun eq => by rw [eq] at lo; exact Nat.lt_irrefl 1 lo
  obtain ⟨parentTask, atParent, owner, _⟩ := inv.endpoint.pid1Process.task
  cases Option.some.inj (present.symm.trans atParent)
  have wake := Contracts.Sink.child_wake present other
    (show tid.toProcessId ≠ ref.task.process by rw [owner]; exact fun eq => other (congrArg ProcessId.leaderTid eq))
    Signal.SIGKILL
  have tableFrame : Contracts.Sink.pipeTables last.kernel = Contracts.Sink.pipeTables s.external ∧
      last.kernel.drivers.kvm.vms = s.external.drivers.kvm.vms ∧ last.kernel.task? pid1 = some ref.task := by
    generalize last.kernel = k at change ⊢
    cases change <;> first | exact ⟨rfl,rfl,present⟩ | exact wake
  obtain ⟨tables, vms, callerAt⟩ := tableFrame
  obtain ⟨pipes, opened⟩ := Prod.mk.inj tables
  have kernel := sweep ⟨fun i f atF => inv.endpoint.noKvm.files i f (opened ▸ atF),
    vms ▸ inv.endpoint.noKvm.vms⟩
  have quiet (t) (found : r.kernel.task? pid1 = some t) : t.signalPending = false ∧ t.rseqNotify = false := by
    rw [kernel] at found
    cases Option.some.inj (callerAt.symm.trans found)
    obtain ⟨_, facts⟩ := src.machine.procs
    exact ⟨inv.endpoint.pid1Quiet.not_pending present,src.machine.childCalls.refresh facts.tasks present⟩
  obtain ⟨caller, after⟩ := Contracts.Attempt.complete_returns out quiet done_
  obtain ⟨rows, back⟩ := effectFrame change
  rw [← kernel] at rows back pipes
  rw [after]
  refine ⟨caller.selected, ?_, fun tid => back tid.toProcessId, pipes⟩
  intro tid different
  change ((r.kernel.setTask pid1 _).task? tid).map Task.phase = _
  rw [task?_setTask, ite_eq_right (Ne.symm different)]
  have same := congrArg (Option.map Task.phase) (rows tid)
  simpa only [Option.map_map, Function.comp_def, KernelStop.KillReply.erase] using same

end ProvableZdr.Gate.Proof.Extra.EngineReplay
