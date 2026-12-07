import ProvableZdr.Gate.Proof.Sub.ChildSetup.ForkPrepared
import ProvableZdr.Gate.Proof.Sub.ChildSetup.RenderedInput

namespace ProvableZdr.Gate.Proof.InvariantExtra
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs CallSetup

variable {h : List Edge} {s : KernelState} {w : Cursor} {d : Decision} {u : KernelState} {es : List Event}

/-- Child-track step obligation. A positive fork seeds the walk, a collecting wait removes
it, and a surviving incarnation takes the observed edge from its current row. -/
theorem childTrack_step (inv : Invariant installed h s w) (src : SourceFacts h s)
    (target : MachineInv u) (step : Engine.step P s d = .next u es) :
    Extra.ChildTrack Extra.ChildTrack.rules (h ++ [⟨s,d,u,es⟩]) u := by
  apply Sub.ChildSetup.childTrack_step_of_kernel inv src step
  intro kernel
  cases kernel with
  | fork call pending nr seen positive =>
    apply Extra.ChildTrack.track_fork_reply inv src.machine src.prefixMachine src.extra.transfers
      src.extra.childTrack src.extra.pendingFork src.extra.prefixRest.bssValid pending nr step
    intro args n observed success
    exact Sub.ChildSetup.forkPrepared_of_close inv src pending nr @Sub.ChildSetup.renderedInputAtWrite
      (Sub.ChildSetup.forkPreparationAtClose inv src pending nr)

/-- A fork initializes the saved child context and descriptor table. Network events,
quiet parked switches and exit stages preserve setup directly. Other live pre-exec
tasks project their setup from the target walk. A collecting wait removes its child. -/
theorem childSetup_step (inv : Invariant installed h s w) (src : SourceFacts h s)
    (pending : Extra.PendingForkAt s) (target : MachineInv u)
    (step : Engine.step P s d = .next u es) :
    Extra.ChildSetup u := by
  apply Extra.ChildTrack.childSetup_step_cases inv src.machine src.extra.childSetup pending
    src.extra.transfers src.prefixMachine target step (fun _ => childTrack_step inv src target step)
  · intro answers tid args choice seen lo
    subst d
    exact KernelFrame.fork_child_bytes_of_mapping inv src.machine src.extra.prefixRest.bssValid step seen lo
  · intro answers decision tid args proc tracked seen arg flags group alive
    subst d
    apply Extra.ChildTrack.parentOnly_of_wait4_block inv src.machine step tracked seen arg
    constructor
    · exact fun _ _ _ found phase number => src.extra.stop.child_of_blocked_wait4 found phase number
    · intro t entry target addr usage found phase
      obtain ⟨_,_,_,_,zero,_,child,_,_,fd,mode⟩ := (src.extra.stop.blocked _ _ _ _ found phase (.inl rfl)).1
      exact ⟨zero,child,fd,mode⟩

end ProvableZdr.Gate.Proof.InvariantExtra
