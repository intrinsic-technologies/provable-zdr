import ProvableZdr.Gate.Proof.Invariant

namespace ProvableZdr.Gate.Contracts.Reply
open Spec Spec.Gate Proof LinuxUser

inductive OtherWriteSite where
  | heartbeat | weights | childStdin | childStatus

def OtherWriteSite.pc : OtherWriteSite → Nat
  | .heartbeat => 0x40057f
  | .weights => 0x4031e9
  | .childStdin => 0x403379
  | .childStatus => 0x405dcd

/-- The heartbeat uses the first socket lifetime; any peer of its socket is the heartbeat
endpoint (a host reset can leave it with none). The other three sites
write the checkpoint or a pipe. All descriptors are resolved at the caller,
before the CPU pushes its return address. -/
def ReachedDescriptorAt (site : OtherWriteSite) : Prop :=
  ∀ {h s w}, Invariant installed h s w → Control.selected s → s.RIP.toNat = site.pc →
    ∃ ofd file, descriptorId s pid1 (s.regValue .rdi |>.setWidth 32).toNat = some ofd ∧
      s.external.openFiles.openFiles.get? ofd = some file ∧
      match site with
      | .heartbeat => (socketHistory installed (history h)).creations = 1 ∧
          ∃ id, file.target = .socket id ∧ ∀ p, installed.vsock.peer s file = some p → p = (3,9000)
      | .weights => file.target = .file 7
      | .childStdin | .childStatus => ∃ pipe, file.target = .pipe pipe

end ProvableZdr.Gate.Contracts.Reply
