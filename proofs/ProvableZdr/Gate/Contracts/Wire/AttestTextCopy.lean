import ProvableZdr.Gate.Contracts.Wire.AttestKeyMoves
import ProvableZdr.Gate.Proof.SegmentLayout

namespace ProvableZdr.Gate.Contracts.Wire
open Spec Spec.Gate Proof Proof.CallSetup LinuxUser LinuxUserProofs CryptoBridge

inductive AttestText where
  | userData | nonce | publicKey

def AttestText.source : AttestText → Nat
  | .userData => 0x40724f | .nonce => 0x407258 | .publicKey => 0x40725d

def AttestText.bytes : AttestText → ByteArray
  | .userData => "user_data".toUTF8 | .nonce => "nonce".toUTF8 | .publicKey => "public_key".toUTF8

private def rodata : Loader.LoadSegment := ⟨4,0x2a000,0x407000,0x318,0x318,4096⟩

private theorem text_image (site : AttestText) :
    ∀ j : Fin site.bytes.size,
      Qemu.image.byte (rodata.offset + (site.source-0x407000+j.val)) = site.bytes[j.val] := by
  cases site <;> decide +kernel

/-- The three CBOR names are immutable bytes of the measured read-only ELF segment. -/
theorem attest_text_source {h s} (m : Control.MachineControl h s) (active : Control.selected s)
    (site : AttestText) (j : Fin site.bytes.size) :
    Control.gateByte s (site.source+j.val) = some site.bytes[j.val] := by
  have member : rodata ∈ Qemu.image.loads := List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
  have bounds : 0x407000 ≤ site.source ∧ site.source+site.bytes.size ≤ 0x407318 := by
    cases site <;> decide +kernel
  have below := j.isLt
  have off : site.source-0x407000+j.val < 0x318 := by omega
  obtain ⟨sp,_,_,vm,_,_,_,_,read⟩ := m.images.segment member off
  obtain ⟨ref,_,_⟩ := m.user active
  have task : s.external.task? pid1 = some ref.task := Option.get_mem ref.present
  have value := read (by decide +kernel) off
  have addr : rodata.vaddr + (site.source-0x407000+j.val) = site.source+j.val := by
    change 0x407000 + _ = _; omega
  rw [addr,text_image site j] at value
  have user : AddressSpace.isUserAddress (site.source+j.val) = true := by
    change decide (_ < 2^47-4096) = true; exact decide_eq_true (by omega)
  simpa only [Control.gateByte,task,Option.bind_some,bind,m.images.taskSpace _ task,vm,user,ite_true] using value

end ProvableZdr.Gate.Contracts.Wire
