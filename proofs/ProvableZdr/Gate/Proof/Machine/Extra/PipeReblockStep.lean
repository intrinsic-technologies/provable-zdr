import ProvableZdr.Gate.Proof.Machine.Extra.PauseStep
import ProvableZdr.Gate.Proof.Machine.Extra.ConnectResume
import ProvableZdr.Gate.Proof.Machine.Extra.RetryRelease
import ProvableZdr.Gate.LinuxLemmas.Close
import LinuxUserProofs.Process.PipePrefix

namespace ProvableZdr.Gate.Proof.Extra.KernelStop
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls

inductive PipeWriter (file : OpenFileId) : Wait → List UserBuffer → Nat → Nat → Prop where
  | scalar (addr : BitVec 64) (n done : Nat) : PipeWriter file (.pipeWrite file addr n done) [⟨addr.toNat,n⟩] n done
  | vector (bs : List UserBuffer) (n done : Nat) : PipeWriter file (.pipeWritev file bs n done) bs n done

def pipeRetryCaller (k : KernelData) (tid : Tid) (t : Task) (entry : SyscallEntry) : KernelData :=
  {k with current := some tid}.setTask tid {t with phase := .syscall entry}

end ProvableZdr.Gate.Proof.Extra.KernelStop
