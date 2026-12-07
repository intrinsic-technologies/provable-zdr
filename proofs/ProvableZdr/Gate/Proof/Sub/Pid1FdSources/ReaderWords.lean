import ProvableZdr.Gate.Proof.Sub.Pid1Table.RunAgreement
import ProvableZdr.Gate.Proof.Sub.Pid1FdSources.Words
import ProvableZdr.Gate.Proof.Pid1Prov.ForkPairChoice
import ProvableZdr.Gate.Proof.Sub.Pid1OpenSites.Ledger

/-! # The descriptor named by a pipe's reader word -/

namespace ProvableZdr.Gate.Proof.Sub.Pid1FdSources
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserPrelude LinuxUserProofs
open LinuxUser.Syscalls LinuxUser.Syscalls.Files LinuxUserProofs.Bridge
open X86 X86.UserProcess X86.Helpers X86Proofs X86Proofs.Lift CallSetup Sub.Pid1OpenSites Sub.Kept

/-- The word holds the reader's actual descriptor number and the ledger holds that pipe.
The number is the one selected by the kernel, including on tables with holes. -/
def ReaderWord (h : List Edge) (s : KernelState) (addr : Nat) : Prop :=
  ∃ fd file id, fd < 2^32 ∧ WordAt s addr fd ∧ pid1FdLedger h fd = some file ∧
    file.target = .pipe id ∧ file.status = OpenFlags.O_RDONLY

/-- The four bytes of a descriptor word give the measured instruction's selected 32-bit operand. -/
theorem WordAt.load32 {s : KernelState} {addr : BitVec 64} {fd : Nat}
    (on : Control.selected s) (small : addr.toNat + 4 ≤ 2^64) (fits : fd < 2^32)
    (word : WordAt s addr.toNat fd) : memLoad s.external addr 32 = BitVec.ofNat 32 fd := by
  apply memLoad_eq_of_memByte (by decide)
  intro j hj
  have lt : j < 4 := hj
  have encoded := word j (by simpa [Extra.leBytes] using lt)
  have pos : (addr + BitVec.ofNat 64 j).toNat = addr.toNat + j := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show j < 2^64 by omega),
      Nat.mod_eq_of_lt (by omega)]
  change Control.gateByte s (addr.toNat + j) = _ at encoded
  have byte := Launch.selected_gateByte_memByte on (pos.symm ▸ encoded)
  simpa [Extra.leBytes,storedByte,BitVec.toNat_ofNat,Nat.mod_eq_of_lt fits,
    Nat.shiftRight_eq_div_pow,Nat.pow_mul] using byte

/-- A selected load observes the recorded pipe, using only archived machine states for agreement. -/
theorem readerWord_lookup {h s w} (inv : Invariant installed h s w)
    (past : ∀ e ∈ h, MachineInv e.before) (on : Control.selected s) {addr : BitVec 64}
    (bounded : addr.toNat + 4 ≤ 2^64) (word : ReaderWord h s addr.toNat) :
    ∃ f id, descriptorFile? s pid1 (memLoad s.external addr 32).toNat = some f ∧
      f.target = .pipe id ∧ f.status = OpenFlags.O_RDONLY := by
  obtain ⟨fd, file, id, fits, bytes, slot, target, status⟩ := word
  rw [bytes.load32 on bounded fits, BitVec.toNat_ofNat, Nat.mod_eq_of_lt fits]
  obtain ⟨f, found, same, kept⟩ := (Sub.Pid1Table.ledgerAgrees_of_history inv past).held fd file slot
  exact ⟨f, id, found, (kept.eq ⟨by rw [target]; nofun, by rw [target]; nofun,
    by rw [target]; nofun⟩).trans target, same.trans status⟩

end ProvableZdr.Gate.Proof.Sub.Pid1FdSources
