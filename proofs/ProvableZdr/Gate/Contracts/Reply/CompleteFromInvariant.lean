import ProvableZdr.Gate.Contracts.Reply.ParserBoundary
import ProvableZdr.Gate.Contracts.Reply.Heartbeat

namespace ProvableZdr.Gate.Contracts.Reply
open Spec Spec.Gate Proof LinuxUser

/-- A caller that already holds a reservation must have passed the first
socket lifetime. The other three alternate writers target inode 7 or a pipe. -/
theorem reserved_write_target {h s w f} (site : OtherWriteSite) (descriptor : ReachedDescriptorAt site)
    (atCall : Invariant installed h s w) (selected : Control.selected s)
    (pc : s.RIP.toNat = site.pc) (held : w.tail = some f) :
    ∃ ofd original, descriptorId s pid1 (s.regValue .rdi |>.setWidth 32).toNat = some ofd ∧
      s.external.openFiles.openFiles.get? ofd = some original ∧
      (original.target = .file 7 ∨ ∃ pipe, original.target = .pipe pipe) := by
  obtain ⟨ofd,original,lookup,opened,role⟩ := descriptor atCall selected pc
  refine ⟨ofd,original,lookup,opened,?_⟩
  cases site with
  | heartbeat => exact (tail_excludes_heartbeat atCall held role.1).elim
  | weights => exact .inl role
  | childStdin | childStatus => exact .inr role

end ProvableZdr.Gate.Contracts.Reply
