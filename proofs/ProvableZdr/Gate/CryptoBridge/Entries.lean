import ProvableZdr.Gate.CryptoBridge.Sites
import ProvableZdr.Gate.CryptoBridge.KernelFrame
import LinuxUserProofs.Bridge.Ascon
import X86Proofs.Instructions.Push.Step
import Elf.Read
import ProvableZdr.Spec.Gate.Statements
import LinuxUserProofs.Process.EngineProjection

namespace ProvableZdr.Gate.CryptoBridge

theorem release_eq_gateElf : release = Spec.Gate.gateElf := rfl

theorem eligible.refusal {bytes} (yes : eligible bytes = true) :
    LinuxUserProofs.refusalFree bytes = true := by
  unfold eligible at yes
  unfold LinuxUserProofs.refusalFree
  cases h : LinuxUser.Machine.opcodeAt (fun i => bytes[i]?) 0 with
  | none => simp [h] at yes
  | some op =>
    rw [h] at yes
    exact (Bool.and_eq_true_iff.mp yes).2

inductive Wrapper
  | secretKey | publicKey | sec1 | ecdh | extract | expand | openGcm | sealGcm

def Wrapper.text : Wrapper → Text
  | .secretKey | .publicKey | .sec1 | .ecdh => p256Text
  | .extract | .expand => hkdfText
  | .openGcm | .sealGcm => aesText

def Wrapper.offset : Wrapper → Nat
  | .secretKey => 0x19f0
  | .publicKey => 0x1d10
  | .sec1 => 0x17d0
  | .ecdh => 0x67c0
  | .extract => 0x1420
  | .expand => 0x1220
  | .openGcm => 0x1240
  | .sealGcm => 0x1380

/-- The ELF program headers map the whole designated text interval. -/
def Text.linked (im : Text) : Prop :=
  (Elf.segments Spec.Gate.gateElf).toOption.bind (·.fileOffset? im.base im.lengths.size) =
    some im.fileOffset

instance (im : Text) : Decidable im.linked := inferInstanceAs (Decidable (_ = _))

end ProvableZdr.Gate.CryptoBridge
