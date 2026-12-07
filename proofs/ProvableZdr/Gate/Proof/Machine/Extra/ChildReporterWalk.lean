import ProvableZdr.Gate.Proof.Machine.Extra.ChildReporterEntry
import ProvableZdr.Gate.Proof.Machine.Extra.ChildReporterSchedule

namespace ProvableZdr.Gate.Proof.Extra.ChildTrack.ReporterStep
open Spec Spec.Gate LinuxUser LinuxUserProofs X86 X86Proofs Sub.ChildExecPath Sub.ExecIsolation.ExecReplyPathProof KernelFrame CallSetup

theorem savedFrame_iff {s tid p} :
    (ForkMemory s tid ∧ ChildProcessor s tid ∧ (∀ r, taskResume? s tid = some r → r.ctx.get .rsp = setupSp r.pc) ∧
      SessionFrame s tid p ∧ SavedOperands s tid p) ↔ At s tid p :=
  ⟨fun ⟨mem,cpu,sp,session,saved⟩ => ⟨⟨mem,cpu,sp,session⟩,saved⟩,
   fun ⟨frame,saved⟩ => ⟨frame.memory,frame.cpu,frame.stack,frame.session,saved⟩⟩

end ProvableZdr.Gate.Proof.Extra.ChildTrack.ReporterStep
