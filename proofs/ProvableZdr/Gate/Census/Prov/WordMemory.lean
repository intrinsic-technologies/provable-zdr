import ProvableZdr.Gate.Census.Prov.Facts
import ProvableZdr.Gate.Contracts.CallSetup.LivePush

namespace ProvableZdr.Gate.Proof.Census.Prov
open Spec Spec.Gate LinuxUser LinuxUserProofs CallSetup X86 X86Proofs X86.UserProcess

private theorem byteAddress (addr : BitVec 64) {j : Nat} (i : j < 8) (fits : addr.toNat + 8 ≤ 2^64) :
    (addr + BitVec.ofNat 64 j).toNat = addr.toNat + j := by
  rw [BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)]

theorem WordAt.memLoad_eq {s : KernelState} (on : Control.selected s) {addr val : BitVec 64}
    (word : WordAt s addr.toNat val.toNat) : memLoad s.external addr 64 = val := by
  apply memLoad_eq_of_memByte (by decide)
  intro j small
  apply (privconst% ProvableZdr.Gate.Contracts.CallSetup.ReturnSlots ProvableZdr.Gate.Proof.CallSetup.selected_byte) on
  rw [byteAddress addr small word.2.1]
  exact word.2.2 j small

theorem WordAt.of_bss_load {h s u} (m : Control.MachineControl h s) (on : Control.selected s)
    (keep : u.external = {s.external with backing := u.external.backing}) {addr val : BitVec 64}
    (lo : 0x408000 ≤ addr.toNat) (hi : addr.toNat + 8 ≤ 0x554728)
    (word : memLoad u.external addr 64 = val) : WordAt u addr.toNat val.toNat := by
  have fits : addr.toNat + 8 ≤ 2^64 := by omega
  have after_ : Control.selected u := by
    unfold Control.selected
    rw [keep]
    exact on
  obtain ⟨ref,_,_⟩ := m.user on
  refine ⟨BitVec.isLt _,fits,?_⟩
  intro j small
  have presence := (privconst% ProvableZdr.Gate.Contracts.CallSetup.LivePush ProvableZdr.Gate.Proof.CallSetup.byte_presence)
    s u keep (addr.toNat + j)
  have present : (Control.gateByte u (addr.toNat + j)).isSome := presence.trans
    (m.images.gateBssReadable (Option.get_mem ref.present) (by omega) (by omega))
  obtain ⟨v,got⟩ := Option.isSome_iff_exists.mp present
  have byte := (privconst% ProvableZdr.Gate.Contracts.CallSetup.ReturnSlots ProvableZdr.Gate.Proof.CallSetup.selected_byte)
    (a := addr + BitVec.ofNat 64 j) after_ (by rw [byteAddress addr small fits]; exact got)
  rw [← storedByte_memLoad u.external addr j (show j < 64/8 from small),word] at byte
  exact got.trans (congrArg some byte.symm)

end ProvableZdr.Gate.Proof.Census.Prov
