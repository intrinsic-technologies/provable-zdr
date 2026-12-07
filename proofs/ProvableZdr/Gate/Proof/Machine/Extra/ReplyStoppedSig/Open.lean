import ProvableZdr.Gate.Proof.Machine.Extra.ReplyStoppedFd.OpenPacket
import ProvableZdr.Gate.Proof.Machine.Extra.ReplyStoppedSig.OpenLookup

namespace ProvableZdr.Gate.Proof.Extra.KernelStop.ReplyCases
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs Syscalls Syscalls.Files

theorem openStopped : Stopped 2 := by
  apply openStopped_of_path
  intro h s w inv src call nr request c same
  refine ⟨pendingOpenString inv src call nr same,?_⟩
  intro rs read
  obtain ⟨_,_,_,_,_,atSpace,_⟩ := Proof.Files.open_resources_of_ok read
  obtain ⟨sel,found,_⟩ := pendingSyscall_lookup call
  have space : s.external.space? call.task.space = some rs.space := by
    simpa [same,KernelData.currentSpace?,KernelData.currentTask?,sel,found] using atSpace
  obtain ⟨path,prepared,choice⟩ := pendingOpenPrepare inv src call nr space
  obtain ⟨minor,tree⟩ := OpenPaths.treeAt inv src
  let req := (Open.Arguments.decode (Engine.syscallArguments call.entry.context)).toRequest
  have safe : OpenPaths.SafeResult s.external req (Open.lookup s.external rs req path) := by
    rcases choice with ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩
    · exact OpenPaths.lookupSafe inv src tree .marker rs req
    · exact OpenPaths.lookupSafe inv src tree .nsm rs req
    · exact OpenPaths.lookupSafe inv src tree .model rs req
  -- the proofs package: `OpenNoGap` ends with the truncation and the interpreter parts.
  refine ⟨?_,?_,?_,?_,VM.OpenInterpreterNoGap.of_none src.extra.noInterpreter⟩
  · intro reason eq; cases prepared.symm.trans eq
  · intro p prep reason gap
    cases prepared.symm.trans prep
    change Open.lookup s.external rs req path = .gap reason at gap
    rw [gap] at safe
    exact safe
  · intro p prep file md hit reason
    cases prepared.symm.trans prep
    rw [hit] at safe
    exact safe.1 _
  · intro p prep file md hit _ reg _
    cases prepared.symm.trans prep
    rw [hit] at safe
    rw [safe.2 reg]

end ProvableZdr.Gate.Proof.Extra.KernelStop.ReplyCases
