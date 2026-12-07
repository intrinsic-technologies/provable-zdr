import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.DirectRun
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Network
import ProvableZdr.Gate.Proof.Machine.Extra.KernelStop

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay
open Spec Spec.Gate ProvableZdr.Gate.FrameProofs LinuxUser LinuxUserProofs LinuxUserProofs.EngineProjection
open LinuxUserProofs.Generated

/-- A ready PID 1 instruction completes in its first generated step and keeps
the kernel data, including backing bytes observed by the parked child. -/
def DirectParentRun (j : KernelState) (i : StepInputs) : Prop :=
  ∃ (ref : KernelData.UserExecution j.external pid1) (u : KernelState),
    j.external.userExecution? pid1 = some ref ∧ DirectPass j pid1 i u ∧
    ReadyToStepAt i.tsc i.pageFaultPresent j ∧ u.external = j.external

private theorem peerContext {run : ChildRun} {j u solo i}
    (different : j.external.current ≠ some run.tid) (ext : u.external = j.external)
    (ready : ReadyToStepAt i.tsc i.pageFaultPresent j) (pass : DirectPass j pid1 i u)
    (old : runSem run (engineSocketView j) solo) : runSem run (engineSocketView u) solo := by
  cases old with
  | user entry _ => exact (different entry.ext.jointSelected).elim
  | syscall saved _ _ rel _ => exact (different rel.ext.jointSelected).elim
  | @parked before parked gate c parent ctx template log f child other owned user away view controls frame boot ring valid entry files host cursor =>
    have prior : HostControls template j (Machine.initialState P {}) :=
      Eq.trans controls (Eq.trans (hostControls_switch away template) boot)
    have kept := frame i.tsc i.pageFaultPresent j u i.bits ready prior pass.raw
    have obs : parkedView (engineSocketView u) c run.source run.sink f =
        parkedView (engineSocketView j) c run.source run.sink f := by
      simp only [parkedView,parkedTables,engineSocketView,withoutNetworkObjects,ext]
    exact .parked child other owned user away (obs.trans view) (Eq.trans kept controls) frame boot ring valid entry files
      (by simpa only [engineSocketView,withoutNetworkObjects,ext] using host)
      (by simpa only [engineSocketView,withoutNetworkObjects,ext] using cursor)
  | exited dying => exact .exited (fun t row => dying t (by simpa only [task_view,ext] using row))

/-- The parent's own register changes need no standalone decision. In parked
mode the saved control-frame theorem applies to this exact generated step. -/
theorem directParentStep {h j w finish i es} (inv : Invariant installed h j w) (mi : MachineInv j)
    (stop : KernelStop h j) (held : EngineReplay h j) (direct : DirectParentRun j i)
    (step : Engine.step P j (.run i) = .next finish es) : EngineReplay (h ++ [⟨j,.run i,finish,es⟩]) finish := by
  obtain ⟨ref,u,found,pass,ready,ext⟩ := direct
  have actual := engineStep_of_step P j u pid1 ref i ref.selected found pass.ring pass.fetch pass.raw pass.classified
  obtain ⟨same,quiet⟩ := Step.Result.next.inj (step.symm.trans actual)
  subst finish es
  let e := Edge.mk j (.run i) u []
  obtain ⟨_,procs⟩ := mi.procs
  have mon := monitorAtSilent (h := h) (e := e) rfl rfl (by simp only [e,ext])
  have attempts := congrArg Monitor.attempts mon
  have active := congrArg Monitor.active mon
  apply skippedStepAt (e := e) held attempts active
  · rw [outstandingChild_snoc]; rfl
  · intro idx q row
    apply skippedObserverAt
    · intro tid; rfl
    · intro tid; exact noDeliveryOfRows rfl (by simp only [e,ext]) (by simp only [e,ext])
    · intro tid; rfl
    · intro tid child
      have lo := ((inv.endpoint.refined.attempts.processes idx q row).child tid child).1
      have different : pid1 ≠ tid := by rintro rfl; exact Nat.lt_irrefl 1 lo
      simp [e,ChildSink.selected,ref.selected,different]
  · intro tid; simp only [e,ext]
  · intro tid; exact unkilled_congr (by simp only [e,ext])
  · intro tid; simp only [e,childExecutable,ext]
  · intro idx q run joint past solo record current src
    have lo := ((inv.endpoint.refined.attempts.processes idx q record.attempt).child run.tid record.channels.1).1
    have other : pid1 ≠ run.tid := by intro eq; rw [← eq] at lo; exact Nat.lt_irrefl 1 lo
    have off : j.external.current ≠ some run.tid := by simp [ref.selected,other]
    change NextSource run past u solo
    constructor
    · simpa only [ext] using src.live
    · intro t row ph
      exact peerContext off ext ready pass (src.context _ (ext ▸ row) ph)
    · intro caller
      exact (off (ext ▸ caller.selected)).elim
    · simpa only [ext] using src.waits
    · simpa only [ext] using src.trap
    · simpa only [Llama2c.pipeBytes,ext] using src.input
    · simpa only [ext] using src.exitWork
    · cases row : j.external.task? run.tid with
      | none => exact (absentSource (run := run) (solo := solo) (ext ▸ row) (ext ▸ procs.noNotification)).paid
      | some t =>
        cases work : t.exitWork with
        | none =>
          intro prev code _ paid
          have seen : Event.exit run.tid.toProcessId code ∈ past.flatMap Edge.events := by simp [paid]
          obtain ⟨x,mem,hit⟩ := List.mem_flatMap.mp seen
          exact nomatch List.findSome?_eq_none_iff.mp (src.live t row work x mem) _ hit
        | some w =>
          have ph : t.phase = .exiting w := by
            cases phase : t.phase <;> simp [Task.exitWork,phase] at work
            cases work; rfl
          have user : ref.task.phase = .user := by
            have active := ref.user
            change ref.task.phase.isUser = true at active
            cases phase : ref.task.phase <;> simp_all [Task.Phase.isUser]
          have shadow : (Machine.ThreadContext.capture j).inShadow = false := by
            letI : X86.Machine.Bindings := LinuxUserProofs.Platform.Profile.bindings i.tsc
            letI : X86.Helpers.Translate_Linear_To_Physical.Semantics KernelData := ⟨Machine.Platform.translate (pageFaultPresent := i.pageFaultPresent)⟩
            letI : X86.Helpers.Handle_Vectored_Event.Semantics KernelData := ⟨Machine.Platform.deliver⟩
            letI := memoryModel i.tsc i.pageFaultPresent
            change (j.Event_Blocked.MOVSS_BLOCKING || j.Event_Blocked.STI_BLOCKING) = false
            rw [ready.ready.movss,ready.ready.sti]; rfl
          have debug := stop.liveDebug ref.selected (TaskAt.lookup ref.toTaskAt) user
          obtain ⟨v,ev,sched⟩ := scheduleExitingFromPeer procs.noNotification row ph ref.selected other
            (TaskAt.lookup ref.toTaskAt) user shadow debug pass.ring
          intro last status hit paid pending edge atU picked enabled
          have old := src.paid last status hit paid pending ⟨j,.schedule run.tid,v,ev⟩ rfl
            (by simp [ChildSink.selected]) sched
          have kernel : edge.before.external = j.external := (congrArg X86.State.external atU).trans ext
          have atNew : edge.before.external.task? run.tid = some t := kernel ▸ row
          have clear : edge.before.external.notifyingChild = none := kernel ▸ procs.noNotification
          refine ⟨by simpa only [Llama2c.pipeBytes,kernel] using old.sink,.work atNew ph ?_,?_⟩
          · intro _ on
            simp [ChildSink.selected,on,kernel,ref.selected,other] at picked
          · intro x w found dying
            simpa only [kernel] using old.work x w (kernel ▸ found) dying
    · simpa only [ext] using src.output
    · intro t row live
      exact (src.files t (ext ▸ row) live).joint
        (.ofTables (by rw [ext]) (by rw [ext]) (by rw [ext]) (by rw [ext]))

end ProvableZdr.Gate.Proof.Extra.EngineReplay
