import ProvableZdr.Gate.Proof.Sub.GenModel.UserStep
import ProvableZdr.Gate.Proof.Sub.GenModel.Facts
import LinuxUserProofs.Step.Growth.Restart

/-! # A repaired trap leaves the processor ready to step once RF is clear (`TrapRetryCore`)

From a processor ready to step whose controls are the loader's, a generated step that traps its
task on a repaired fault leaves:
* user mode and no pending event (`trapRetryUser`);
* every control outside the thread context at its value before the step
  (`attempt_step_controls`): long mode, CR4, DR7, AET and the activity state;
* RF set by the page fault's delivery, which `clearRF` clears.

The readiness fields inside the thread context (a flat 64-bit code segment, TF clear, no interrupt
shadow, no debug-trap latch) are the premise `TrapContextReady`, proved in `TrapContext.lean`
(`trapContextReady`, and `trapRetryCore_proved` with no premise). -/

namespace ProvableZdr.Gate.Proof.Sub.GenModel
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUserProofs.EngineProjection
open LinuxUserProofs.Generated.Frame

/-- The readiness fields a thread context holds, RF aside. -/
structure ContextReady (s : KernelState) : Prop where
  cs : X86Proofs.FlatCode64 s.CS
  tf : Prelude.RFLAGS.TrapFlagClear s.RFLAGS
  sti : s.Event_Blocked.STI_BLOCKING = false
  movss : s.Event_Blocked.MOVSS_BLOCKING = false
  singleStep : s.Debug_Single_Step_Trap_Detected = false
  taskSwitch : s.Debug_Task_Switch_Trap_Detected = false
  breakpoint : s.Debug_Breakpoint_Trap_Detected = false
  busLock : s.Debug_Bus_Lock_Trap_Detected = false

/-- **`TrapContextReady`**: a step from a processor ready to step, with the loader's controls,
that traps its task on a repaired fault leaves the readiness fields of the thread context, RF aside
(proved in `TrapContext.lean`: `trapContextReady`). -/
def TrapContextReady : Prop :=
  ∀ (template : Machine.ThreadContext) (tid : Tid) (tsc : BitVec 64) (present : Bool)
    (before after : KernelState) (bits : List Bool) (trap : Trap),
    before.external.current = some tid → (before.external.task? tid).map Task.phase = some .user →
    before.CPL = 3 → X86Proofs.ReadyToStepCore before →
    HostControls template before (Machine.initialState P {}) →
    Machine.refusal (Attempt.fetch before.external) before.RIP = none →
    (letI : X86.Machine.Bindings := attemptBindings P tsc
     X86.Machine.step (attemptState before bits) (Attempt.translation present) Attempt.delivery =
      some (.next after)) →
    Attempt.classify tid after = .trap trap after → RepairedTrap after.external tid trap →
    ContextReady after

/-- **`TrapRetryCore`**, from `TrapContextReady`: a repaired trap leaves the processor in user mode and,
with RF clear, ready to step. -/
theorem trapRetryCore (context : TrapContextReady) (template : Machine.ThreadContext) (tid : Tid)
    (tsc : BitVec 64) (present : Bool) (before after : KernelState) (bits : List Bool) (trap : Trap)
    (current : before.external.current = some tid)
    (phase : (before.external.task? tid).map Task.phase = some .user)
    (hcpl : before.CPL = 3) (hcore : X86Proofs.ReadyToStepCore before)
    (hc : HostControls template before (Machine.initialState P {}))
    (refusal : Machine.refusal (Attempt.fetch before.external) before.RIP = none)
    (hstep : letI : X86.Machine.Bindings := attemptBindings P tsc
      X86.Machine.step (attemptState before bits) (Attempt.translation present) Attempt.delivery =
        some (.next after))
    (hclass : Attempt.classify tid after = .trap trap after)
    (hrep : RepairedTrap after.external tid trap) :
    after.CPL = 3 ∧ X86Proofs.ReadyToStepCore (LinuxUserProofs.clearRF after) := by
  obtain ⟨cpl', _⟩ := trapRetryUser_at tid tsc present before after bits trap current phase hcpl
    hcore.event refusal hstep hclass hrep
  have cx := context template tid tsc present before after bits trap current phase hcpl hcore hc
    refusal hstep hclass hrep
  have hb : ctl P1 before = P1.c := ctl_of_hostControls (T := tmpl0) (c := P1.c) template hc
  have hs : ctl P1 (attemptState before bits) = P1.c := hb
  have hr : X86Proofs.ReadyToStepCore (attemptState before bits) :=
    readyToStepCore_attemptState hcore bits
  have ht := attempt_step_controls tsc present (attemptState before bits) after hr hs hcpl hstep
  have same : ctl P1 after = ctl P1 before := ht.trans hb.symm
  have efer : after.IA32_EFER = before.IA32_EFER := congrArg (·.IA32_EFER) same
  have cr4 : after.CR4 = before.CR4 := congrArg (·.CR4) same
  have dr7 : after.DR7 = before.DR7 := congrArg (·.DR7) same
  have aet : after.AET_EVENT_CTRL = before.AET_EVENT_CTRL := congrArg (·.AET_EVENT_CTRL) same
  have ev : after.Current_Event = before.Current_Event := congrArg (·.Current_Event) same
  have th : after.Thread_Status = before.Thread_Status := congrArg (·.Thread_Status) same
  refine ⟨cpl', ⟨cx.cs, ?_, ?_, ?_, ?_, ?_, ?_, cx.sti, cx.movss, cx.singleStep, cx.taskSwitch,
    cx.breakpoint, cx.busLock, ?_, LinuxUserProofs.clearRF_rf after⟩⟩
  · show after.IA32_EFER.LMA = 1
    rw [efer]; exact hcore.lma
  · show Prelude.CR4.VirtualInterruptsDisabled after.CR4
    rw [cr4]; exact hcore.cr4
  · show Prelude.DR7.BreakpointsDisabled after.DR7
    rw [dr7]; exact hcore.debug
  · show after.AET_EVENT_CTRL.ENABLE = 0
    rw [aet]; exact hcore.aet
  · show after.Current_Event = .No_Event
    rw [ev]; exact hcore.event
  · show after.Thread_Status = .THREAD_ACTIVE
    rw [th]; exact hcore.active
  · refine ⟨?_⟩
    change (LinuxUserProofs.clearRF after).RFLAGS.extractLsb' 8 1 = 0
    rw [LinuxUserProofs.clearRF_tf after]
    exact cx.tf.tf

end ProvableZdr.Gate.Proof.Sub.GenModel
