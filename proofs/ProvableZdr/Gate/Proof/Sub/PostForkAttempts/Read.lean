import ProvableZdr.Gate.Proof.Sub.PostForkAttempts.AfterLast
import ProvableZdr.Gate.Proof.Sub.PostForkAttempts.Control
import ProvableZdr.Gate.Proof.Sub.PostForkAttempts.FirstPostExec

namespace ProvableZdr.Gate.Proof.Sub.PostForkAttempts

open Pid1OpenSites.Launch

/-- At every positive output read the held pipe contains the unread suffix
of the output recorded by the child projection. -/
theorem outputUnreadSuffix : OutputUnreadSuffix :=
  outputUnreadSuffix_of_last queueBeforeFirstRead queueAfterLastRead

end ProvableZdr.Gate.Proof.Sub.PostForkAttempts
