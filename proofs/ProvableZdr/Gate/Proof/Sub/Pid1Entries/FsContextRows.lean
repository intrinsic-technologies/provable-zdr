import ProvableZdr.Gate.Proof.Sub.Pid1Entries.FsContexts
import ProvableZdr.Gate.Proof.Machine.Extra

namespace ProvableZdr.Gate.Proof.Pid1Entries.FsContexts
open Spec Spec.Gate LinuxUser LinuxUserProofs

def catalogRows : List Nat := [0, 1, 9, 10, 11, 12, 16, 19, 20, 42, 59, 302]

def otherRows : List Nat := [2, 3, 8, 33, 34, 41, 61, 62, 117, 119, 158, 218, 228, 230, 293, 318]

/-- A raw syscall handler preserves the predicate at its own source and result. -/
def RawRows (q : FsContext → Prop) (numbers : List Nat) : Prop :=
  ∀ {h s w tid answers r} (call : KernelData.PendingSyscall s.external tid),
    Invariant installed h s w → SourceFacts h s → s.external.pendingSyscall? tid = some call →
    (Engine.syscallNumber call.entry.context).toNat ∈ numbers →
    Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r →
    All q s.external → All q r.kernel

/-- Retrying a blocked call preserves the predicate on surviving contexts. -/
def Retries (q : FsContext → Prop) : Prop :=
  ∀ {s u tid answers es}, MachineInv s → Engine.step P s (.resume tid answers) = .next u es →
    All q s.external → All q u.external

abbrev DefaultMask (fs : FsContext) : Prop := fs.umask = 0o022

end ProvableZdr.Gate.Proof.Pid1Entries.FsContexts
