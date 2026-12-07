import ProvableZdr.Gate.Contracts.Boot.EntryEffect
import ProvableZdr.Gate.Contracts.Boot.Prefix
import ProvableZdr.Gate.Proof.Invariant.NoArmedTimer
import LinuxUserProofs.Process.VsockDecisions
import ProvableZdr.Gate.LinuxLemmas.ExternalPipe

namespace ProvableZdr.Gate.Proof.Boot
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs
open GateCase

-- These three frame proofs are private to the nonempty-prefix scheduling theorem.
-- Its empty-prefix instance supplies the boot wire and filesystem facts here.
local macro "scheduleFact " n:ident : term => pure (Lean.mkIdent (Lean.mkPrivateNameCore
  `ProvableZdr.Gate.Contracts.Wire.Schedule (`ProvableZdr.Gate.Proof.GateCase ++ n.getId)))

/-- An accepted scheduler edge with identical endpoints has no wire, NSM,
or filesystem effect. The empty history supplies its boot wire separately. -/
theorem schedule_stutter {h s w} (inv : Invariant installed h s w)
    (wire : WireRefinement installed h s w) (shape : ModelFileShape s.external.fileSystem)
    (step : Engine.step P s (.schedule pid1) = .next s []) :
    Quiet h s w (.schedule pid1) := by
  let e := scheduleEdge s
  have call : e.call = none := rfl
  have edge : EdgeFacts installed e := by
    refine ⟨onlyModelFile_of_frame shape ⟨rfl,fun _ _ _ _ => rfl⟩,inv.endpoint.sockets,inv.endpoint.sockets,?_,?_,?_⟩
    · intro id; change ttyWritten s s id = []; unfold ttyWritten; cases s.external.tty? id <;> simp
    · simp [call]
    · intro _ ex; contradiction
  have facts : ChildFacts h w e := ⟨.other rfl rfl,by simp [call],edge,
    (schedule_frame h s).mon ▸ inv.endpoint.monitor,(scheduleFact schedule_cuts) inv.endpoint,(scheduleFact schedule_overflow) inv.endpoint,
    (scheduleFact schedule_refined) inv wire step,
    inv.endpoint.pid1Quiet,inv.endpoint.pid1Process,inv.endpoint.noKvm⟩
  unfold Quiet
  rw [step]
  exact ⟨child_effect inv facts,by simp [planned,framesAt,sessionFrames,vsockOut],
    congrArg Prod.fst (nsm_silent (e := e) rfl)⟩

abbrev NoTimerfd := Timerfd.NoTimerfd

theorem NoTimerfd.unarmed {k} (free : NoTimerfd k) : VM.NoArmedTimer k :=
  Timerfd.NoTimerfd.unarmed free

theorem loaded_no_timerfd {b s} (loaded : sBoot installed gateElf b = some s) :
    NoTimerfd s.external := Timerfd.loaded_no_timerfd loaded

/-- Every initial decision satisfies the boot post, including scheduling PID 1
before its first instruction. External actions with no corresponding initial
object are rejected. -/
theorem initial_quiet {s w} (inv : Invariant installed [] s w) (d : Decision) :
    Quiet [] s w d := by
  obtain ⟨b, _, loaded⟩ := initial_load inv.reached rfl
  let img : X86Proofs.VM.Image KernelData := ⟨fun _ => none, fun _ => none, Img.code⟩
  have machine := boot_machine (img := img) rfl loaded
  obtain ⟨ref, _, _⟩ := machine.user
  have cur := ref.selected
  obtain ⟨task, found, phase⟩ := (boot_pid1_process loaded).2
  have active : (s.external.task? pid1).any (fun t => t.phase.isUser) = true := by simp [found, phase, Task.Phase.isUser]
  have site : siteAt [] s = .boot := by
    simp only [siteAt, enterSite, cur, active, machine.entry, List.foldl_nil]
    rfl
  have noChild := GateCase.boot_scheduler inv (by simp)
  cases d with
  | run i => exact first_run_quiet inv i
  | schedule tid =>
    by_cases eq : tid = pid1
    · subst tid; exact schedule_stutter inv (entry_wire (.inl machine.entry) site) (loaded_file_shape loaded)
        (VM.engine_schedule_current (p := P) cur found (.inl phase))
    · exact noChild.1 tid eq
  | reply answers => exact rejected_nonrun (.reply cur found phase)
  | resume tid answers =>
    apply rejected_nonrun
    apply RejectedNonrun.resume
    intro old get en wait blocked
    have only := (show ProcessDomain s.external none from inv.endpoint.refined.lifetime.domain).onlyTask tid old get
    subst tid
    cases Option.some.inj (get.symm.trans found)
    rw [phase] at blocked
    contradiction
  | trigger fd answers =>
    exact rejected_nonrun (.triggerUnarmed (loaded_no_timerfd loaded).unarmed)
  | externalPipeEnd id =>
    unfold GateCase.Quiet
    exact LinuxLemmas.externalPipeEnd_match P s id trivial fun _ => rfl
  | reapExternal pid => exact noChild.2 pid
  | network id event =>
    have absent := boot_socket_none loaded id
    rcases EngineProjection.vsock_decision (p := P) s id event with reject | gap | ⟨u, es, step, _⟩
    · simp [Quiet, reject]
    · simp only [Quiet, gap]
      rfl
    · obtain ⟨_, found, _⟩ := EngineProjection.network_enabled_of_step step
      rw [absent] at found
      contradiction

end ProvableZdr.Gate.Proof.Boot
