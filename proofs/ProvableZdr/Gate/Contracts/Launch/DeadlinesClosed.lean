import ProvableZdr.Gate.Contracts.Launch.DeadlinesEntry
import ProvableZdr.Gate.Contracts.Launch.DeadlineSiteCase

/-! # Closure of `SiteEmission MachineInv .deadlines`

Moved from `DeadlinesEntry.lean`, unchanged: `deadlines_site_emission_closed` composes
`deadlines_entry_cut` with `deadlines_arrival_of_entry` (`DeadlinesForward.lean`) and
`deadlines_site_emission` (`DeadlineSiteCase.lean`). In its own file so that `DeadlinesEntry.lean`
does not import `DeadlineSiteCase.lean`, which imports `Proof.Release` and so
`Machine/Invariant.lean`: the PID-1 issue proofs that import `DeadlinesEntry.lean` stay below the
invariant's induction. -/

namespace ProvableZdr.Gate.Proof.Launch
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUserProofs.Bridge
open X86 X86.UserProcess X86.Helpers X86Proofs X86Proofs.Lift CryptoBridge CallSetup

/-- Closed `.deadlines` site emission obligation (`SiteEmission MachineInv .deadlines`),
parameterized only by `MachineInv` preservation and the external PID-1 premises. -/
theorem deadlines_site_emission_closed
    (machine : ∀ {h s w}, Invariant installed h s w → MachineInv s)
    (liveFramesOwn : Pid1LiveFramesOwn) (retAlignedOwn : Pid1RetAlignedOwn)
    (runCensus : Pid1RunCensus) (noNonRetToPrepCont : Pid1NoNonRetToPrepCont)
    (replyFrame : Pid1ReplyFrame) (resumeFrame : Pid1ResumeFrame) :
    SiteEmission MachineInv .deadlines :=
  deadlines_site_emission
    (deadlines_arrival_of_entry
      (deadlines_entry_cut machine liveFramesOwn retAlignedOwn runCensus
        noNonRetToPrepCont replyFrame resumeFrame))

end ProvableZdr.Gate.Proof.Launch
