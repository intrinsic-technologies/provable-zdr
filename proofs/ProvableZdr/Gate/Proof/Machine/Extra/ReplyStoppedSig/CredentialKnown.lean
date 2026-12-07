import ProvableZdr.Gate.Proof.Machine.Extra.ChildCredentials

namespace ProvableZdr.Gate.Proof.Extra.KernelStop.ReplyCases
open LinuxUser Syscalls

/-- A later transition back to effective UID zero may restore the permitted mask.
Keep its knowledge flags alongside those of the effective mask. -/
structure KnownIds (c : Credentials) : Prop where
  saved : c.sgid.isSome
  uid : c.capabilities.setuidKnown
  gid : c.capabilities.setgidKnown
  permittedUid : c.permittedCapabilities.setuidKnown
  permittedGid : c.permittedCapabilities.setgidKnown

theorem knownIds_init : KnownIds Credentials.initCred := by constructor <;> decide

end ProvableZdr.Gate.Proof.Extra.KernelStop.ReplyCases
