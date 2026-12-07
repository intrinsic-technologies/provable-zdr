import ProvableZdr.Gate.Contracts.CallSetup.StoreBytes

namespace ProvableZdr.Gate.Proof.CallSetup
open Spec Spec.Gate LinuxUser LinuxUserProofs X86 X86Proofs X86.UserProcess

private def memoryRange (w : Write) : Option (BitVec 64 × Nat) :=
  match w with
  | @Write.mk n (.mem a) _ => some (a, n / 8)
  | _ => none

/-- Preserve hardware address wrap in each word or string iteration. -/
noncomputable def pid1StoreRanges (s : KernelState) (i : StepInputs) : List (BitVec 64 × Nat) :=
  match Control.locate s.RIP with
  | none => []
  | some loc => (writesAt s.RIP (attemptState s i.bits) loc.body).filterMap memoryRange

theorem pid1StoreRange_of_byte {s i x} (byte : x ∈ pid1Stores s i) :
    ∃ a n, (a,n) ∈ pid1StoreRanges s i ∧ ∃ j < n, x.1 = (a + BitVec.ofNat 64 j).toNat := by
  unfold pid1Stores at byte
  unfold pid1StoreRanges
  cases loc : Control.locate s.RIP with
  | none => simp [loc] at byte
  | some l =>
    simp only [loc, List.mem_flatMap] at byte
    obtain ⟨w,member,stored⟩ := byte
    rcases w with @⟨n,dst,v⟩
    cases dst <;> simp [writeBytes] at stored
    obtain ⟨j,inside,rfl⟩ := stored
    exact ⟨_,_,List.mem_filterMap.mpr ⟨_,member,rfl⟩,j,inside,by simp⟩

/-- In the first dispatcher interval, a single store range at a fixed RSP
displacement in the low 0x5e8 local bytes stays below the saved registers and return slot. -/
theorem dispatcher_local_byte {h s i x offset width} (m : Control.MachineControl h s)
    (active : Control.selected s) (pc : 0x4011b1 ≤ s.RIP.toNat ∧ s.RIP.toNat ≤ 0x4057e4)
    (range : pid1StoreRanges s i = [(s.regValue .rsp + BitVec.ofNat 64 offset,width)])
    (localSize : offset + width ≤ 0x5e8) (byte : x ∈ pid1Stores s i) :
    0x4479d0 ≤ x.1 ∧ x.1 < 0x447fb8 := by
  obtain ⟨a,n,mem,j,hj,addr⟩ := pid1StoreRange_of_byte byte
  rw [range, List.mem_singleton] at mem
  cases mem
  have sp : (s.regValue .rsp).toNat = 0x4479d0 :=
    m.dispatcher.stack _ (Control.activeContext active.1 active.2) (.inl pc)
  rw [addr]
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat, sp, Nat.reducePow]
  omega

end ProvableZdr.Gate.Proof.CallSetup
