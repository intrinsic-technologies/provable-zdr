import ProvableZdr.Gate.Proof.SiteCase
import ProvableZdr.Gate.Proof.Machine.Defs
import ProvableZdr.Gate.Contracts.Launch.DeadlinesSite

namespace ProvableZdr.Gate.Proof
open Spec Spec.Gate LinuxUser LinuxUserProofs

/-- `SiteEmission MachineInv .deadlines` via the actual emitting `clock_gettime` (228)
transition (`Launch.clock_reply_post`). -/
theorem deadlines_site_emission
    (arrive : Launch.DeadlinesEmittingArrival) : SiteEmission MachineInv .deadlines :=
  Launch.siteDeadlines_of_arrival arrive

end ProvableZdr.Gate.Proof
