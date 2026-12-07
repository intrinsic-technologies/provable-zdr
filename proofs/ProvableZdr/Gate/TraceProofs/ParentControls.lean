import LinuxUserProofs.Process.ProfileControls
import LinuxUserProofs.VM.Launch
import ProvableZdr.Gate.TraceProofs.ParkedChild
import ProvableZdr.Gate.Proof.BootModel
import ProvableZdr.Gate.LinuxLemmas.LoadInit

/-! Host controls during an admitted visit to PID 1, from the boot loader to a child switch. -/
namespace ProvableZdr.Gate.FrameProofs
open ProvableZdr.Spec ProvableZdr.Spec.Gate

open LinuxUser LinuxUser.Machine LinuxUserProofs LinuxUserProofs.EngineProjection
open LinuxUserProofs.TwoProcessFrame X86 X86Proofs

theorem hostControls_returned (template : ThreadContext) (s : KernelState) (entry : SyscallEntry)
    (value : BitVec 64) (k : KernelData) :
    HostControls template (VM.returned s entry value k) s := rfl

private theorem control_of_step {i : StepInputs} {s u : KernelState} {template}
    (frame : GeneratedControlFrame template) (boot : HostControls template s (Machine.initialState P {}))
    (ready : ReadyToStepAt i.tsc i.pageFaultPresent s)
    (actual : StepAt i.tsc i.pageFaultPresent (attemptState s i.bits) u) : HostControls template u s :=
  frame i.tsc i.pageFaultPresent s u i.bits ready boot actual

/-- The parent instruction uses the unary generated-step premise. Scheduling,
network activity, close, wait and nanosleep use the actual kernel successor. -/
theorem parked_hostControls {s u : KernelState} {gate : Tid} {c : Child} {f : FileContents}
    {d events template} (frame : GeneratedControlFrame template)
    (boot : HostControls template s (Machine.initialState P {}))
    (activity : ParkedActivity gate c f s d) (step : Engine.step P s d = .next u events) :
    HostControls template u s := by
  cases activity with
  | network id event =>
    exact congrArg (fun v => Generated.norm (attemptState (template.installUser v.machine) [])) (network_view step)
  | schedule current =>
    rw [(schedule_current current step).1]
    rfl
  | timer found blocked other range observed reached noKvm =>
    rw [(sleep_resume_frame found blocked other range observed reached noKvm step).1]
    rfl
  | interrupt found blocked other signal absolute noKvm =>
    rw [(sleep_interrupt_frame found blocked other signal absolute noKvm step).1]
    rfl
  | close site number lookup gateFd opened privateTable tableAt childFd same =>
    rw [(parent_duplicate_close site number lookup gateFd opened privateTable tableAt childFd same step).1]
    apply hostControls_returned
  | wait4 current found phase unfiltered number options positive group parent live =>
    rw [(wait4_block_frame current found phase unfiltered number options positive group parent live step).2.2]
    rfl
  | @syscall i task site code bound =>
    have generated := Syscall.syscall_step i.tsc i.pageFaultPresent (attemptState s i.bits)
      (site.ready.attemptState i.bits) site.lstar site.sce code bound
    have actual := Syscall.engineStep_syscall s gate task i site.current site.task site.user site.space
      site.ready site.lstar site.sce code bound
    rw [(Step.Result.next.inj (step.symm.trans actual)).1]
    have controls := control_of_step (i := i) frame boot site.ready generated
    exact controls
  | @instruction i pre code effect ref current selected ready rule image admits form apart fileApart =>
    obtain ⟨v,generated,nextReady,holds⟩ := rule (attemptState s i.bits) (ready.attemptState i.bits) image admits
    obtain ⟨_,backing⟩ := holds.agrees.grow
    have actual := engineStep_of_ready s v gate ref i selected ready form generated nextReady (SameTasks.of_backing backing)
    rw [(Step.Result.next.inj (step.symm.trans actual)).1]
    exact control_of_step (i := i) frame boot ready generated

end ProvableZdr.Gate.FrameProofs
