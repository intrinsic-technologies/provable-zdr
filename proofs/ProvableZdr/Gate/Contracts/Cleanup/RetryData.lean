import ProvableZdr.Gate.Contracts.Cleanup.RetryHistory
import ProvableZdr.Gate.Contracts.Cleanup.Path
import ProvableZdr.Gate.Contracts.Cleanup.FlagBranch
import ProvableZdr.Gate.Contracts.Cleanup.ChildFlag
import ProvableZdr.Gate.Contracts.CallSetup.SlotStores
import ProvableZdr.Gate.Proof.Crypto.Memory

namespace ProvableZdr.Gate.Proof.Cleanup
open Spec Spec.Gate LinuxUser LinuxUserProofs X86 X86Proofs

private def requestBytes : List UInt8 := 1 :: List.replicate 15 0

/-- The retry request as observed in PID 1's mappings, including while it is blocked. -/
def RetryRequest (s : KernelState) : Prop :=
  ∀ j : Fin 16, Control.gateByte s (0x44dfb8+j.val) = some (requestBytes[j.val]'(by exact j.isLt))

theorem retry_request_time {s : KernelState} (req : RetryRequest s) : timespec s 0x44dfb8 = some 1000000000 := by
  obtain ⟨t,found⟩ : ∃ t, s.external.task? pid1 = some t := by
    cases atTask : s.external.task? pid1 with
    | none => have bad := req 0; simp [Control.gateByte,atTask] at bad
    | some t => exact ⟨t,rfl⟩
  obtain ⟨sp,vm⟩ : ∃ sp, s.external.space? t.space = some sp := by
    cases atVm : s.external.space? t.space with
    | none => have bad := req 0; simp [Control.gateByte,found,atVm] at bad
    | some sp => exact ⟨sp,rfl⟩
  have readback := (Crypto.readPrefix_bytes (backing := s.external.backing) (space := sp) requestBytes 0x44dfb8).mpr (by
    intro k
    have lt : k.val < 16 := k.isLt
    have user : AddressSpace.isUserAddress (0x44dfb8+k.val) = true := by
      change decide (0x44dfb8+k.val < 0x7ffffffff000) = true
      exact decide_eq_true (by omega)
    refine ⟨user,?_⟩
    have read := req ⟨k.val,lt⟩
    simp only [Control.gateByte,found,vm,bind,Option.bind,user,↓reduceIte] at read
    exact read)
  have bytes : memory s pid1 0x44dfb8 16 = some (octets requestBytes) := by
    change (sp.readPrefix s.external.backing .read 0x44dfb8 16).bytes = requestBytes at readback
    simp [memory,found,vm,readback,requestBytes,guard]
  unfold timespec
  rw [show (0x44dfb8 : BitVec 64).toNat = 0x44dfb8 from rfl,bytes]
  decide +kernel

end ProvableZdr.Gate.Proof.Cleanup
