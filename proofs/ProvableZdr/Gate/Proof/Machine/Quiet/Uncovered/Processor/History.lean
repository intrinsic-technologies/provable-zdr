import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.Processor.EngineCpuView
import ProvableZdr.Gate.Proof.Machine.Quiet.RestHostControls

namespace ProvableZdr.Gate.Proof.QuietRest.Processor
open Spec Spec.Gate LinuxUser LinuxUserProofs EngineProjection Extra.EngineReplay Census.KeepsCtl

/-- The host frame contains all processor fields used by the CPU and syscall invariants. -/
private theorem hostView {s u : KernelState} {c : Machine.ThreadContext} (same : HostControls c u s) :
    ctlView u = ctlView s := congrArg (fun cpu : X86.State Unit => ctlView cpu) same

/-- Kernel decisions install thread contexts or update kernel data. Their existing frame
also covers default signal delivery and both kinds of syscall completion. -/
private theorem kernelDecision {s u : KernelState} {d es} (mi : MachineInv s)
    (off : ∀ i, d ≠ .run i) (step : Engine.step P s d = .next u es) :
    HostControls (Machine.ThreadContext.capture s) u s := by
  have ready := Files.DeliveryReady.of_process mi.pid1.pid1Process mi.defaultActions
  cases d with
  | run i => exact (off i rfl).elim
  | schedule tid => exact Controls.schedule ready step
  | resume tid ans =>
    obtain ⟨r,_,rfl⟩ := Resume.resume_cases step
    rfl
  | reply ans =>
    cases KernelFrame.reply mi step with
    | syscall call r pending _ done_ _ _ readyR noRestore => exact Controls.complete done_ readyR noRestore
    | exit r current found phase _ done_ stage _ _ _ _ outcome =>
      exact Controls.complete done_ (stage.ready ready) outcome.1
    | @start tid task ctx addr r current found phase _ done_ _ _ started =>
      exact (Controls.deliverSignals done_ ((started.started tid).2 ready)).trans (Controls.userInstall _ _ _)
  | _ =>
    simp only [Engine.step] at step
    repeat' first
      | (cases step; done)
      | (cases step; exact Controls.kernel s _)
      | (cases step; rfl)
      | exact absurd step Controls.ofStop_ne
      | (replace step := (privconst% ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Controls
          ProvableZdr.Gate.Proof.Extra.EngineReplay.Controls.ite_next) step (privconst%
          ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Controls ProvableZdr.Gate.Proof.Extra.EngineReplay.Controls.reject_ne))
      | (unfold Rseq.guardTransition at step)
      | split at step

/-- A single generated pass retains the processor view from a ready processor, even
when the thread's own registers or debug latches do not satisfy full step readiness. -/
def PassFrame : Prop := ∀ {tsc pf} {s u : KernelState}, VM.ProcessorReady s →
  StepAt tsc pf s u → ctlView u = ctlView s

private theorem restarting (pass : PassFrame) {tid tsc pf} (fuel : Nat) (fail : Option Nat)
    (bits : List Bool) (s u : KernelState) (ready : VM.ProcessorReady s)
    (found : Controls.attempted (Attempt.runRestarting P tid tsc pf fail (fun _ _ => {}) fuel bits s) = some u) :
    ctlView u = ctlView s := by
  induction fuel generalizing fail bits s with
  | zero => simp [Attempt.runRestarting,Controls.attempted] at found
  | succ fuel ih =>
    rw [Attempt.runRestarting] at found
    split at found <;> try contradiction
    split at found <;> try contradiction
    rename_i after ran
    have before : ctlView (attemptState s bits) = ctlView s := rfl
    have first := pass ((EngineCpu.cpuKept_of_ctlView before).ready ready)
      (show StepAt tsc pf (attemptState s bits) after from ran)
    have same := first.trans before
    have active := (EngineCpu.cpuKept_of_ctlView same).ready ready
    generalize kind : Attempt.classify tid after = res at found
    have classified {x} (row : Controls.attempted res = some x) : after = x :=
      (privconst% ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Controls
        ProvableZdr.Gate.Proof.Extra.EngineReplay.Controls.classified) (kind ▸ row)
    cases res with
    | gap | reject => contradiction
    | syscall v | completed v =>
      have eq : after = v := classified rfl
      exact (eq.trans (Option.some.inj found)) ▸ same
    | trap trap v =>
      obtain rfl := classified (x := v) rfl
      dsimp only at found
      have retry {k : KernelData} {failed : Option Nat}
          (next : Controls.attempted (Attempt.runRestarting P tid tsc pf failed (fun _ _ => {}) fuel
            (bits.drop after.oracle.position) {after with external := k}) = some u) :=
        (ih _ _ _ (active.external k) next).trans same
      cases copy : Attempt.repairWrite? after.external tid trap with
      | some k => exact retry (by simpa only [copy] using found)
      | none =>
        simp only [copy] at found
        cases grow : Attempt.growStack? after.external tid trap (fail == some 0) with
        | some k => exact retry (by simpa only [grow] using found)
        | none =>
          simp only [grow] at found
          exact Option.some.inj found ▸ same

private theorem runView (pass : PassFrame) {s u : KernelState} {i es} (src : MachineInv s)
    (ready : VM.ProcessorReady s) (step : Engine.step P s (.run i) = .next u es) :
    ctlView u = ctlView s := by
  simp only [Engine.step] at step
  split at step <;> try contradiction
  split at step <;> try contradiction
  rename_i tid cur
  split at step <;> try contradiction
  rename_i task found
  have tried {x : KernelState} {r : Attempt.Result} (eq : Attempt.run P s task i = r)
      (some_ : Controls.attempted r = some x) : ctlView x = ctlView s := by
    have attempt : Controls.attempted (Attempt.run P s task i) = some x := eq ▸ some_
    unfold Attempt.run at attempt
    split at attempt <;> try contradiction
    exact restarting pass _ _ _ s x ready attempt
  split at step
  · cases step
  · rename_i after done_
    cases step
    exact tried done_ rfl
  · rename_i after done_
    split at step <;> try contradiction
    cases step
    exact tried (x := after) done_ rfl
  · rename_i trap after done_
    split at step <;> try contradiction
    rename_i caller _
    obtain ⟨_, _, _, _, rfl⟩ := accepted_trap_groupExit src task done_ caller step
    exact tried (x := after) done_ rfl
  · cases step

/-- The boot processor view survives each accepted edge, including fault retries.
The scheduler therefore retains it when it switches PID 1 back in. -/
theorem scheduleReady (pass : PassFrame) {h s w u tid es} (inv : Invariant installed h s w)
    (src : SourceFacts h s) (step : Engine.step P s (.schedule tid) = .next u es) :
    VM.ProcessorReady u ∧ VM.SyscallSetup u := by
  have old : VM.ProcessorReady s ∧ VM.SyscallSetup s := by
    apply SourceFacts.carried (X := fun _ s => VM.ProcessorReady s ∧ VM.SyscallSetup s) _ _ inv src
    · intro b start _ loaded
      exact (privconst% ProvableZdr.Gate.Proof.Machine.Quiet.RestHostControls
        ProvableZdr.Gate.Proof.QuietRest.ready_of_controls) (Controls.boot (template := Machine.ThreadContext.capture start) loaded)
    · intro h s w d u es prior facts old ran
      have view : ctlView u = ctlView s := by
        by_cases run : ∃ i, d = .run i
        · obtain ⟨i,rfl⟩ := run
          exact runView pass facts.machine old.1 ran
        · exact hostView (kernelDecision facts.machine (fun i eq => run ⟨i,eq⟩) ran)
      have kept := EngineCpu.cpuKept_of_ctlView view
      exact ⟨kept.ready old.1,kept.setup old.2⟩
  have delivery := Files.DeliveryReady.of_process src.machine.pid1.pid1Process src.machine.defaultActions
  have kept := EngineCpu.cpuKept_of_ctlView
    (hostView (Controls.schedule (template := Machine.ThreadContext.capture s) delivery step))
  exact ⟨kept.ready old.1,kept.setup old.2⟩

end ProvableZdr.Gate.Proof.QuietRest.Processor
