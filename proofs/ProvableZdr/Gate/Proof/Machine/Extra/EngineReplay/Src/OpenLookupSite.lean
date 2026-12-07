import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.OpenPair
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.OpenPathSite

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay.Src
open Spec Spec.Gate ProvableZdr.Gate.FrameProofs LinuxUser LinuxUserPrelude LinuxUser.Syscalls LinuxUser.Syscalls.Files
open LinuxUserProofs LinuxUserProofs.EngineProjection LinuxUserProofs.VM

/-- On a regular inode the read-only open has the same late errors on filesystems
with the same implementation whenever the solo side admits lease breaks. -/
theorem openLateRegular {p mode : BitVec 64} {a b : FileMetadata}
    (ja : a.kind = .regular) (sb : b.kind = .regular) (fs : a.fileSystemType = b.fileSystemType)
    (jExec sExec jLease : Bool) (jMinor sMinor : Option Nat) (error : Errno) :
    Open.existingAfterLookupErrorAllowed (openRequest p mode) a false jExec jLease error jMinor = true →
    Open.existingAfterLookupErrorAllowed (openRequest p mode) b false sExec false error sMinor = true := by
  have writes : (openRequest p mode).writes = false := by change (openRequest 0 0).writes = false; decide +kernel
  have ordinary : (openRequest p mode).pathOnly = false := by change (openRequest 0 0).pathOnly = false; decide +kernel
  cases jLease <;> simp [Open.existingAfterLookupErrorAllowed,openOrdinary,ja,sb,writes,ordinary,FileKind.specialDevice?,
    openReadOnly,Open.ext4FileOpenErrorAllowed,implementationOf,fs,Open.leaseBreakErrorAllowed] <;> grind

theorem openTargetRegular (k : KernelData) (q : Open.Request) (id : FileId) (md : FileMetadata) (reg : md.kind = .regular) :
    Open.openTarget k q id md = .ok (.file id,k) := by
  simp [Open.openTarget,reg]

end ProvableZdr.Gate.Proof.Extra.EngineReplay.Src
