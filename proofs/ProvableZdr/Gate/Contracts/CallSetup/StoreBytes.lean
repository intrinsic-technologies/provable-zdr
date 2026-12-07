import ProvableZdr.Gate.Contracts.Cleanup.StoreFootprint

namespace ProvableZdr.Gate.Proof.CallSetup
open Spec Spec.Gate LinuxUser LinuxUserProofs X86 X86Proofs X86.UserProcess

/-- Byte writes in the order used by the x86 operand semantics. Register
writes contribute no bytes. Addresses wrap at the hardware word size. -/
def writeBytes (w : Write) : List (Nat × UInt8) :=
  match w with
  | @Write.mk n (.mem addr) value =>
    (List.range (n / 8)).map fun i =>
      ((addr + BitVec.ofNat 64 i).toNat, UInt8.ofNat (value.toNat >>> (8 * i)))
  | _ => []

private theorem memStore_bytes (k : KernelData) (addr : BitVec 64) {n : Nat}
    (v : BitVec n) :
    memStore k addr v = {k with backing := Cleanup.applyByteStores (LinuxUserProofs.Memory.space k) k.backing (writeBytes ⟨.mem addr, v⟩)} := by
  unfold memStore writeBytes Cleanup.applyByteStores
  rw [List.foldl_map]
  generalize List.range (n / 8) = indices
  induction indices generalizing k with
  | nil => rfl
  | cons i rest ih =>
    simp only [List.foldl_cons]
    rw [ih]
    have write (a : BitVec 64) (b : UInt8) : Machine.PhysicalMemory.write k a b =
        {k with backing := LinuxUserProofs.Memory.writeByte (LinuxUserProofs.Memory.space k) k.backing a.toNat b} :=
      LinuxUserProofs.Memory.writeByte_eq k a.toNat b
    rw [write]
    rfl

/-- Applying an arbitrary lifted effect to Linux kernel memory is exactly
the consumer's ordered fold of its byte writes, including repeated addresses. -/
theorem applyWrites_byteStores (s : KernelState) (ws : List Write) :
    (applyWrites s ws).external = {s.external with backing := Cleanup.applyByteStores (LinuxUserProofs.Memory.space s.external) s.external.backing (ws.flatMap writeBytes)} := by
  induction ws generalizing s with
  | nil => rfl
  | cons w ws ih =>
    rw [applyWrites_cons, ih, List.flatMap_cons]
    have one : (w.apply s).external = {s.external with backing := Cleanup.applyByteStores (LinuxUserProofs.Memory.space s.external) s.external.backing (writeBytes w)} := by
      rcases w with @⟨n, dst, val⟩
      cases dst <;> first | rfl | exact memStore_bytes _ _ _
    rw [one]
    simp only [Cleanup.applyByteStores, List.foldl_append]
    rfl

/-- Each emitted exec carries the concrete x86 effect evaluated on the
attempt state. Block terminators and SSA outputs introduce no operand writes. -/
def writesAt (pc : BitVec 64) (s : KernelState) {n : Nat} :
    X86Proofs.VM.Body KernelData n → List Write
  | .terminate _ => []
  | .letOp op _ tail =>
    match op with
    | .exec addr _ eff _ => if pc = addr then (eff s).writes else writesAt pc s tail
    | _ => writesAt pc s tail

noncomputable def pid1Stores (s : KernelState) (i : StepInputs) : List (Nat × UInt8) :=
  match Control.locate s.RIP with
  | none => []
  | some loc => (writesAt s.RIP (attemptState s i.bits) loc.body).flatMap writeBytes

end ProvableZdr.Gate.Proof.CallSetup
