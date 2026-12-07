import P256.Proofs.Program.Input
import ProvableZdr.Gate.CryptoBridge.AesGcm.MappedInput
import ProvableZdr.Gate.CryptoBridge.Walk.GuardSequence
import X86Proofs.Lift.Lockstep

namespace ProvableZdr.Gate.CryptoBridge.P256Body

open Proof Proof.Crypto Spec Spec.Gate X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs
open Prelude P256.Spec.Program.Routines P256.Proofs.Program
attribute [local instance] bodyBindings

abbrev EcdhAt {e : Edge} {r} (v : EntryView e.after r) (tick : Nat) (pc : BitVec 64)
    (flags : StatusFlag → Prop := GuardOp.live) :=
  RegisterEffect.AtPC table (Wrapper.ecdh.writeFootprint (CryptoImage.p256.output e.after)
    (stackPtr e.after).toNat (stackPtr e.after).toNat) (returnBoundary r) v.watch r (runnerRAM v) e.after tick pc flags

/-- Readability in the selected RAM and byte observation in PID 1 at the same address. -/
def EcdhRead {s r} (v : EntryView s r) (addr : BitVec 64) (size : Nat) : Prop :=
  MemReadable r addr size ∧ ∀ j < size, v.watch (addr + BitVec.ofNat 64 j)

/-- Both descriptor pairs and their payloads are covered, including payloads selected
by pointers that the raw contract permits in either identity-translation page. -/
theorem ecdh_input_reads {s r args} (v : EntryView s r) (fp : Footprint v .p256)
    (valid : ecdhOp.valid r args) (obs : ecdhOp.observed s args) (i : Nat) (bs : ByteArray)
    (member : [args.1, args.2][i]? = some bs) :
    let ptr := r.regValue .rdi + BitVec.ofNat 64 (8*i)
    let len := r.regValue .rdx + BitVec.ofNat 64 (8*i)
    EcdhRead v ptr 8 ∧ EcdhRead v len 8 ∧ EcdhRead v (memLoad r.external ptr 64) bs.size := by
  obtain ⟨slices, call⟩ := valid
  have holds := congrArg Array.size call.slicesHoldInputs
  have count : slices.size = 2 := by simpa [inputBytes] using holds
  have hi : i < slices.size := by
    have := List.getElem?_eq_some_iff.mp member
    simpa [count] using this.choose
  let index : Fin slices.size := ⟨i, hi⟩
  have rawBytes : slices[index].bytes = bs := by
    have h := congrArg (fun xs : Array ByteArray => xs[i]?) call.slicesHoldInputs
    simpa [inputBytes, hi, member, index] using h
  obtain ⟨addr, bounded, pword, lword, payload⟩ := obs.1.2.1 i bs member
  have word {regNo : Syntax.Reg} {value : Nat}
      (hb : (registerRegion r regNo (8*slices.size)).Bounded)
      (wordAtEntry : wordAt s (reg s regNo + 8*i) value) :
      let address := r.regValue regNo + BitVec.ofNat 64 (8*i)
      (∀ j < 8, v.watch (address + BitVec.ofNat 64 j)) ∧
        memLoad r.external address 64 = BitVec.ofNat 64 value := by
    have low : reg s regNo + 8*i + 8 < 2^32 := by
      change (r.regValue regNo).toNat + 8*slices.size < 2^32 at hb
      simp only [reg, ← v.registers]
      omega
    have cv : v.Covers ⟨reg s regNo + 8*i, 8⟩ := by
      simpa only [littleBytes_size] using fp.coversObserved wordAtEntry (by rw [littleBytes_size]; exact low)
    have address : BitVec.ofNat 64 (reg s regNo + 8*i) = r.regValue regNo + BitVec.ofNat 64 (8*i) := by
      simp only [reg, ← v.registers, BitVec.ofNat_add, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    refine ⟨fun j hj => ?_, ?_⟩
    · have watched := cv ⟨j, hj⟩
      change v.watch (BitVec.ofNat 64 (reg s regNo + 8*i + j)) at watched
      rw [← address, ← BitVec.ofNat_add]
      exact watched
    · rw [← address]
      apply word64_memLoad (s := r)
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      exact v.word wordAtEntry cv
  obtain ⟨pw, pval⟩ := word call.inputsInMemory.pointerTableValid.2 pword
  obtain ⟨lw, _⟩ := word call.inputsInMemory.lengthTableValid.2 lword
  have pointer := input_pointer_memLoad call.inputsInMemory index
  have actual : slices[index].address = BitVec.ofNat 64 addr := pointer.symm.trans pval
  have small : addr + bs.size < 2^32 := by
    have bound := (call.inputsInMemory.slicesValid index).2.2.2.1
    change slices[index].address.toNat + slices[index].bytes.size < 2^32 at bound
    simpa only [actual, rawBytes, BitVec.toNat_ofNat, Nat.mod_eq_of_lt bounded] using bound
  refine ⟨⟨input_pointer_memReadable call.inputsInMemory index, pw⟩,
    ⟨input_length_memReadable call.inputsInMemory index, lw⟩, ?_, ?_⟩
  · rw [show memLoad r.external (r.regValue .rdi + BitVec.ofNat 64 (8*i)) 64 = slices[index].address from pointer, ← rawBytes]
    exact input_memReadable call.inputsInMemory index
  · intro j hj
    have found := fp.coversObserved payload small ⟨j, hj⟩
    simpa only [pval, BitVec.ofNat_add] using found

end ProvableZdr.Gate.CryptoBridge.P256Body
