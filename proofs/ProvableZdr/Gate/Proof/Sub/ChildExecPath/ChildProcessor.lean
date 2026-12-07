import ProvableZdr.Gate.Proof.Sub.ChildExecPath.ParentProcessor
import ProvableZdr.Gate.Proof.Machine.Extra.ChildForkReady
import ProvableZdr.Gate.Contracts.Wire.ReadyProcessor

namespace ProvableZdr.Gate.Proof.Sub.ChildExecPath
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs X86 X86Proofs Extra Extra.ChildTrack

/-- The scheduler may restore the child's saved context on a processor
last used by PID 1. Its system controls come from that processor. -/
def RestorableContext (ctx : Machine.ThreadContext) : Prop :=
  ∀ (s : KernelState) (k : KernelData), VM.ProcessorReady s →
    ReadyToStepAt 0 true {(ctx.installUser s) with external := k}

theorem restorable_capture {s : KernelState} (ready : ReadyToStepAt 0 true s) :
    RestorableContext (Machine.ThreadContext.capture s) := by
  letI : Machine.Bindings := Platform.Profile.bindings 0
  letI : Helpers.Translate_Linear_To_Physical.Semantics KernelData :=
    ⟨LinuxUser.Machine.Platform.translate (pageFaultPresent := true)⟩
  letI : Helpers.Handle_Vectored_Event.Semantics KernelData := ⟨LinuxUser.Machine.Platform.deliver⟩
  letI := memoryModel 0 true
  intro target k cpu
  exact ⟨⟨ready.cpu.cs,cpu.efer,cpu.cr4,cpu.debug,cpu.aet⟩,
    ⟨cpu.event,cpu.active,ready.ready.sti,ready.ready.movss,ready.ready.singleStep,ready.ready.taskSwitch,
      ready.ready.breakpoint,ready.ready.busLock,ready.ready.tf,ready.ready.rf,ready.ready.repeatClear,cpu.msr⟩,
    @DecoderFeatures.of_sameControls (Platform.Profile.bindings 0) KernelData target _
      ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ cpu.features,
    ⟨ready.model.valid,cpu.efer.lma,cpu.efer.lme,ready.model.ac,cpu.cr0Value,cpu.cr4Value,rfl,cpu.debug.value,cpu.supported⟩⟩

/-- A completed SYSCALL can later be installed with any return value. -/
theorem restorable_complete {s : KernelState} (ready : ReadyToStepAt 0 true s) (value : BitVec 64) :
    RestorableContext ((Syscall.entryOf s).complete value) := by
  intro target k cpu
  exact (privconst% ProvableZdr.Gate.Contracts.Wire.ReadyProcessor
    ProvableZdr.Gate.Contracts.Wire.completed_ready) ready cpu value k

def PhaseReady (s : KernelState) (tid : Tid) : Task.Phase → Prop
  | .user => s.external.current = some tid → ReadyToStepAt 0 true s
  | .parked c | .starting c _ => RestorableContext c
  | .syscall e | .blocked e _ | .interrupted e _ => ∀ value, RestorableContext (e.complete value)
  | _ => True

/-- A missing task has no context to resume. A parked child retains
its own user-mode controls while all tasks share the processor controls. -/
structure ChildProcessor (s : KernelState) (tid : Tid) : Prop where
  cpu : ∀ t, s.external.task? tid = some t → VM.ProcessorReady s ∧ VM.SyscallSetup s
  thread : ∀ t, s.external.task? tid = some t → PhaseReady s tid t.phase

theorem ChildProcessor.born {pre f tid p w v} (inv : Invariant installed pre f.before w)
    (src : SourceFacts pre f.before) (after_ : Invariant installed (pre ++ [f]) f.after v)
    (birth : Birth pre f tid p) (step : Engine.step P f.before f.decision = .next f.after f.events) :
    ChildProcessor f.after tid := by
  obtain ⟨args,seen⟩ := birth.2.2.1
  obtain ⟨call,pending,num,child,found,parked⟩ := birth.2.2.2.1
  obtain ⟨_,row,phase⟩ := pendingSyscall_lookup call
  have ret := (src.extra.pendingFork _ _ row phase num).2.1
  rcases fork_observation_origin seen rfl rfl with ⟨a,decision,_⟩ | ⟨_,t,en,wait,_,hit,blocked,_⟩
  · rcases f with ⟨s,d,u,es⟩
    change d = .reply a at decision
    subst d
    obtain ⟨val,_,_,_,_,_,_,on,ctx⟩ := fork_return_state inv src.machine pending num step
    have pc : u.RIP.toNat = 0x400216 :=
      (congrArg (fun c : Machine.ThreadContext => c.RIP.toNat) ctx).trans ret
    have gate := after_.endpoint.refined.machine.gateAt on
      (show 0x400000 ≤ u.RIP.toNat by rw [pc]; decide) (show u.RIP.toNat < 0x407000 by rw [pc]; decide)
    have prepare := gate.ready (show u.RIP.toNat ∉ ReleasePC.repeatString by rw [pc]; decide +kernel) ({} : StepInputs)
    refine ⟨fun _ _ => ⟨VM.ReadyToStepAt.processor prepare,after_.endpoint.refined.machine.syscall on⟩,?_⟩
    intro t hit
    cases Option.some.inj (found.symm.trans hit)
    rw [parked]
    have childReady := (privconst% ProvableZdr.Gate.Proof.Machine.Extra.ChildForkReady
      ProvableZdr.Gate.Proof.Extra.ChildTrack.ready_fork_return) ctx ({} : StepInputs) prepare u.external
    exact restorable_capture childReady
  · cases Option.some.inj (row.symm.trans hit)
    rw [phase] at blocked
    contradiction

end ProvableZdr.Gate.Proof.Sub.ChildExecPath
