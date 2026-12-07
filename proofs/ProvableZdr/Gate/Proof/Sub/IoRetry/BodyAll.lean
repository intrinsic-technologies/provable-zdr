import ProvableZdr.Gate.Proof.Sub.IoRetry.BodyPipe
import ProvableZdr.Gate.Proof.Sub.IoRetry.BodyVsockWalk

/-! # Retried transfers: every chosen body

`bodyFrames`: from the started kernel, the chosen body of a pipe or VSOCK transfer wait ends in
`BodyPost`. A gate child waits only on pipes; PID 1 may also wait on VSOCK transfers. -/

namespace ProvableZdr.Gate.Proof.Sub.IoRetry
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls

theorem bodyFrames : BodyFrames := by
  intro g tid task entry wait body c mid out src pick start ran
  have run0 : BodyWalk.St g tid task (BodyWalk.running tid entry) c.kernel := start ▸ BodyWalk.started src
  have «ends» : BodyWalk.Ends g tid task entry (BodyWalk.running tid entry) body := by
    by_cases isInit : tid = pid1
    · rcases src.transfer with p | p | p | p | p | p
      · exact BodyWalk.ends_chosen_pipe src.solo pick (Or.inl p)
      · exact BodyWalk.ends_chosen_pipe src.solo pick (Or.inr (Or.inl p))
      · exact BodyWalk.ends_chosen_pipe src.solo pick (Or.inr (Or.inr (Or.inl p)))
      · exact BodyWalk.ends_chosen_pipe src.solo pick (Or.inr (Or.inr (Or.inr p)))
      · exact BodyWalk.ends_chosen_vsock isInit src.solo pick (Or.inl p)
      · exact BodyWalk.ends_chosen_vsock isInit src.solo pick (Or.inr p)
    · exact BodyWalk.ends_chosen_pipe src.solo pick (src.childPipe isInit)
  exact («ends» run0 ran).post

end ProvableZdr.Gate.Proof.Sub.IoRetry
