import ProvableZdr.Gate.Contracts.CallSetup.ExpandNoncePointers
import ProvableZdr.Gate.Contracts.CallSetup.ExtractDescriptorWords
import ProvableZdr.Gate.Contracts.CallSetup.LoadOpenPointers
import ProvableZdr.Gate.Contracts.CallSetup.PublicPointer
import ProvableZdr.Gate.Contracts.CallSetup.ReadySession
import ProvableZdr.Gate.Contracts.CallSetup.Sec1Tag
import ProvableZdr.Gate.Proof.Machine.Defs
import ProvableZdr.Gate.Contracts.CallSetup.Scalar
import ProvableZdr.Gate.Proof.Crypto.History
import ProvableZdr.Gate.Proof.Crypto.KeySchedule
import ProvableZdr.Gate.Frozen

namespace ProvableZdr.Gate.Proof
open ProvableZdr.Gate.Proof.Crypto

theorem Crypto.secretKeyFromBytesAtCall : AtCall secretOp :=
  ⟨GateContract.callSetup_secretKeyFromBytes, secretKeyFromBytes⟩

namespace GateContract

section

open Spec Spec.Gate LinuxUser CallSetup

variable (rmi : ∀ {h s w}, Invariant installed h s w → MachineInv s)
variable (cover : GateTransferCoverage)
include rmi cover

theorem callSetup_labeledExtract_of : Setup extractOp :=
  callSetup_labeledExtract_of_callers (extract_callers_of_direction cover
    (fun _ {h s w} inv selected _ => (rmi inv).pid1Ctx.df selected))

theorem callSetup_labeledExpand_of (pointers : ExpandSavedPointers) : Setup expandOp :=
  callSetup_labeledExpand_of_callers (expand_callers_of_saved_pointers cover pointers
    (fun _ {h s w} inv selected _ => (rmi inv).pid1Ctx.df selected))

theorem callSetup_sec1Decode_of (session : Receive.LoadSession) : Setup sec1Op :=
  callSetup_sec1Decode_of_callers (sec1_callers_of_session cover session
    (fun inv selected _ => (rmi inv).pid1Ctx.df selected))

theorem callSetup_gcmOpen_of (weights : WeightsBlockSource) (record : RecordStart) : Setup openOp :=
  callSetup_gcmOpen_of_callers (open_callers_of_packets cover weights record
    (fun inv selected _ => (rmi inv).pid1Ctx.df selected))

theorem callSetup_gcmSeal_of (ready : ReadySession)
    (reply : ∀ {h s w}, Invariant installed h s w → Control.selected s → s.RIP = 0x40659f →
      reg s .rdi = 0x451070 ∧ reg s .rdx = 0x4072d8 ∧ reg s .rcx = 15 ∧ reg s .r8 = 0x5510f1) :
    Setup sealOp :=
  callSetup_gcmSeal_of_callers (seal_callers_of_session cover ready
    (fun inv selected _ => (rmi inv).pid1Ctx.df selected)
    (fun inv selected pc => ⟨(rmi inv).pid1Ctx.df selected, reply inv selected pc⟩))

end

end GateContract
end ProvableZdr.Gate.Proof
