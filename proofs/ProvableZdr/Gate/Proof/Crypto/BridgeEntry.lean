import ProvableZdr.Gate.Proof.Crypto.Operation
import ProvableZdr.Gate.Proof.Crypto.Slices
import Hkdf.Proofs.Common.Machine.Boundary
import P256.Proofs.Program.Entry
import X86Proofs.Refine.Lemma.Region

namespace ProvableZdr.Gate.Proof.Crypto

open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUserProofs.Bridge Prelude X86 X86.Machine X86Proofs

local instance bridgeEntryBindings : Bindings := Platform.Profile.bindings 0

/-- All eight primitive preconditions reserve the stack budget used by the write frame. -/
theorem stackOfValid (w : CryptoBridge.Wrapper) {r args} (h : (operation w).2.valid r args) :
    Stack.Valid r w.stackBudget := by
  cases w with
  | secretKey | publicKey | sec1 | ecdh =>
    obtain ⟨slices, call⟩ := h
    exact call.stackAvailable.1
  | extract | expand =>
    obtain ⟨addresses, call⟩ := h
    exact call.stack
  | openGcm | sealGcm => exact h.stack

private theorem continuationBound {im e ret} (h : CryptoCall im e ret) : ret < 2^64 := by
  have table : ReleasePC.cryptoCalls.all (fun x => decide (x.2.2 < 2^64)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp table _ h.call)

/-- The actual CALL edge and the caller-selected RAM determine a common return boundary.
The stored continuation, both RSPs and the path refer to this invocation. -/
theorem entryPath {im e ret r fuel f} (call : CryptoCall im e ret) (v : EntryView e.after r)
    (w : CryptoBridge.Wrapper) (args : (operation w).1)
    (machine : MachineReady r) (valid : (operation w).2.valid r args)
    (footprint : Footprint v im) (run : UniqueExecution r fuel f) :
    let b := X86Proofs.returnBoundary r
    nearReturn64Boundary r = .ok b ∧ b.rip.toNat = ret ∧ b.rsp = e.before.regValue .rsp ∧
      Path b fuel r f := by
  intro b
  have bare := P256.Proofs.Program.readyToStep machine.2 machine.1
  have near : nearReturn64Boundary r = .ok b :=
    nearReturn64Boundary_eq r bare.dataReady bare.ram.cpu.ss
      (Hkdf.Proofs.Common.Machine.stack_return_readable (stackOfValid w valid))
  have read : wordAt e.after (reg e.after .rsp) ret := by
    change memory e.after pid1 _ (littleBytes 8 ret).size = _
    rw [littleBytes_size]
    simpa only [reg, littleBytes] using call.saved
  have word : (Stack.returnSlot r).Word64At r.external (BitVec.ofNat 64 ret) := by
    simpa [Stack.returnSlot, Stack.returnAddressBytes, reg, v.registers] using
      v.word read (by simpa [Stack.returnSlot, Stack.returnAddressBytes, reg, v.registers] using footprint.returnSlot)
  have pc : b.rip = BitVec.ofNat 64 ret := by
    change memLoad r.external (r.regValue .rsp) 64 = _
    simpa [Stack.returnSlot] using X86Proofs.Refine.memLoad_of_word64At word
  have sp : b.rsp = e.before.regValue .rsp := by
    change r.regValue .rsp + (8 : BitVec 64) = _
    rw [v.registers]
    apply BitVec.toNat_inj.mp
    rw [BitVec.toNat_add, show (8 : BitVec 64).toNat = 8 from rfl, call.stack]
    exact Nat.mod_eq_of_lt (e.before.regValue .rsp).isLt
  obtain ⟨b', computed, path⟩ := path_of_unique run
  cases Except.ok.inj (computed.symm.trans near)
  exact ⟨near, by rw [pc, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (continuationBound call)], sp, path⟩

end ProvableZdr.Gate.Proof.Crypto
