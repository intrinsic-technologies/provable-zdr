import ProvableZdr.Gate.Contracts.CallSetup.Census
import ProvableZdr.Gate.Contracts.CallSetup.Stack
import ProvableZdr.Gate.Contracts.CallSetup.Regions
import ProvableZdr.Gate.Contracts.CallSetup.Loaded

namespace ProvableZdr.Gate.Proof.CallSetup
open Spec Spec.Gate LinuxUser LinuxUserProofs X86 X86Proofs Crypto Prelude

/-- The return-address store at each of the twenty linked PCs lies inside
gate BSS. All three images consequently remain loaded in the snapshot. -/
theorem call_images {h e im ret} (m : Control.MachineControl h e.before) (call : CryptoCall im e ret)
    (ref : KernelData.UserExecution e.before.external pid1) :
    immutable (snapshot ref.space e.after.external.backing) := by
  have pid : e.before.external.task? pid1 = some ref.task := (Option.some_get ref.present).symm
  have vm : e.before.external.space? ref.task.space = some ref.space := (Option.some_get ref.spacePresent).symm
  have vm0 : e.before.external.space? ⟨0⟩ = some ref.space := (m.images.taskSpace ref.task pid) ▸ vm
  apply immutable_snapshot (call_push m call) m.images vm0 (selected_space ref)
  intro i bound
  suffices low : 0x408000 ≤ (pushAddr e.before + BitVec.ofNat 64 i).toNat ∧
      (pushAddr e.before + BitVec.ofNat 64 i).toNat < 0x554728 from ⟨gateBss low.1 low.2, low⟩
  have stack := (call_stack m call).1
  change ((e.before.regValue .rsp).toNat) = _ at stack
  change 0x408000 ≤ (e.before.regValue .rsp - 8 + BitVec.ofNat 64 i).toNat ∧
    (e.before.regValue .rsp - 8 + BitVec.ofNat 64 i).toNat < 0x554728
  by_cases rep : e.before.RIP = 0x40659f
  · have sp : e.before.regValue .rsp = 0x4479b0 := BitVec.toNat_inj.mp (by rw [ite_eq_left rep] at stack; exact stack)
    rw [sp]
    change 0x408000 ≤ (0x4479a8+i%2^64)%2^64 ∧ (0x4479a8+i%2^64)%2^64 < 0x554728
    omega
  · have sp : e.before.regValue .rsp = 0x4479d0 := BitVec.toNat_inj.mp (by rw [ite_eq_right rep] at stack; exact stack)
    rw [sp]
    change 0x408000 ≤ (0x4479c8+i%2^64)%2^64 ∧ (0x4479c8+i%2^64)%2^64 < 0x554728
    omega

/-- The source address space can read the gate stack and session buffers with the
destination backing store. At each CALL, `call_push` preserves that address space. -/
theorem call_bss {h : List Edge} {e : Edge} (m : Control.MachineControl h e.before)
    (ref : KernelData.UserExecution e.before.external pid1) {a n : Nat}
    (lo : 0x408000 ≤ a) (hi : a+n ≤ 0x554728) :
    ∀ i : Fin n, readable e.after ref.space (BitVec.ofNat 64 (a+i.val)) := by
  have pid : e.before.external.task? pid1 = some ref.task := (Option.some_get ref.present).symm
  have vm : e.before.external.space? ref.task.space = some ref.space := (Option.some_get ref.spacePresent).symm
  apply readable_range (e := e) (by omega)
  intro addr above below
  have rd := m.images.gateBssReadable pid (addr := addr) (by omega) (by omega)
  have user : AddressSpace.isUserAddress addr = true := decide_eq_true (show addr < 2^47-4096 by omega)
  simpa [Control.gateByte, pid, vm, user] using rd

end ProvableZdr.Gate.Proof.CallSetup
