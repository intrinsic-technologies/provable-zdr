import ProvableZdr.Gate.Contracts.CallSetup.Arguments
import ProvableZdr.Gate.Contracts.CallSetup.Return
import ProvableZdr.Gate.Contracts.CallSetup.Geometry
import ProvableZdr.Gate.Proof.Crypto.Slices
import P256.Proofs.Program.Code
import P256.Proofs.SecretKeyFromBytes.Model
import X86Proofs.Refine.Lemma.Region

namespace ProvableZdr.Gate.Proof.CallSetup
open Spec Spec.Gate LinuxUser LinuxUserProofs X86 Prelude Crypto X86Proofs
open P256.Spec.Program.Routines
local instance secretBindings : X86.Machine.Bindings := Platform.Profile.bindings 0

/-- Post-CALL layout at the first P-256 entry. The callee's RSP is eight bytes below
the dispatcher RSP. The two descriptor tables, 32-byte payload and 73-byte scratch
are distinct parts of the gate_phase frame. -/
structure SecretFrame (s : KernelState) : Prop where
  sp : reg s .rsp = 0x4479c8
  ptrs : reg s .rdi = 0x447b10
  count : reg s .rsi = 1
  lens : reg s .rdx = 0x447ac8
  output : reg s .rcx = 0x447bb0
  capacity : reg s .r8 = 73
  heap : reg s .r9 = 0x301000
  forward : s.RFLAGS.DF = 0
  pointerWord : wordAt s 0x447b10 0x4479f0
  lengthWord : wordAt s 0x447ac8 32
  heapWord : wordAt s 0x4479d0 0

theorem secret_observed {s : KernelState} (frame : SecretFrame s) {seed : ByteArray}
    (size : seed.size = 32) (data : bytesAt s 0x4479f0 seed) : secretOp.observed s seed := by
  refine ⟨⟨frame.count, ?_, frame.capacity, ?_⟩, size⟩
  · intro i b index
    cases i with
    | zero =>
      obtain rfl : seed = b := by simpa using index
      refine ⟨0x4479f0, by decide, ?_, ?_, data⟩
      · simpa [frame.ptrs] using frame.pointerWord
      · simpa [frame.lens, size] using frame.lengthWord
    | succ i => simp at index
  · simpa [frame.sp] using frame.heapWord

theorem secret_payload {s : KernelState} (frame : SecretFrame s) {seed : ByteArray}
    (obs : secretOp.observed s seed) : bytesAt s 0x4479f0 seed := by
  obtain ⟨⟨_, args, _, _⟩, _⟩ := obs
  obtain ⟨p, low, ptr, _, data⟩ := args 0 seed (by simp)
  have atSlot : wordAt s 0x447b10 p := by simpa [frame.ptrs] using ptr
  obtain rfl := wordAt_unique low (by decide) atSlot frame.pointerWord
  exact data

/-- Assemble the first wrapper's raw P-256 validator from the reached concrete
frame, the immutable sections and the two readable memory ranges. -/
theorem secret_valid {e pc r seed} (call : CryptoCall .p256 e pc)
    (entry : e.after.RIP.toNat = secretOp.entry) (v : EntryView e.after r)
    (frame : SecretFrame e.after) (ready : MachineReady r) (image : ProgramLoaded r)
    (stack : ∀ a n, 0x447798 ≤ a → a+n ≤ 0x447bf9 → v.Covers ⟨a,n⟩)
    (statics : ∀ a n, 0x300000 ≤ a → a+n ≤ 0x300028 → v.Covers ⟨a,n⟩)
    (obs : secretOp.observed e.after seed) : secretOp.valid r seed := by
  letI (x : MemoryRegion) : Decidable x.Bounded :=
    inferInstanceAs (Decidable (x.start + x.size < Prelude.userAddressLimit))
  letI (x : MemoryRegion) : Decidable (ValidTable x) :=
    inferInstanceAs (Decidable (x.start ≠ 0 ∧ x.Bounded))
  let fn := secretKeyFromBytes
  let slice : P256.Spec.Program.Routines.Input := ⟨0x4479f0, seed⟩
  have size : seed.size = 32 := obs.2
  have value (g : Syntax.Reg) : (r.regValue g).toNat = reg e.after g :=
    congrArg BitVec.toNat (v.registers g)
  have sp := (value .rsp).trans frame.sp
  have out := (value .rcx).trans frame.output
  have num := (value .rsi).trans frame.count
  have capacity := (value .r8).trans frame.capacity
  have arena := (value .r9).trans frame.heap
  have ptr := (value .rdi).trans frame.ptrs
  have len := (value .rdx).trans frame.lens
  have pt : pointerTable r 1 = ⟨0x447b10,8⟩ := by simp [pointerTable, registerRegion, ptr]
  have lt : lengthTable r 1 = ⟨0x447ac8,8⟩ := by simp [lengthTable, registerRegion, len]
  have stackSize : fn.minStackBytes = 560 := rfl
  have whole : callStack fn r = ⟨0x447798,576⟩ := by
    simp [callStack, Stack.region, Stack.returnAddressBytes, stackSize, sp]
  have localStack : Stack.region r fn.minStackBytes = ⟨0x447798,568⟩ := by
    simp [Stack.region, Stack.returnAddressBytes, stackSize, sp]
  have retSlot : Stack.returnSlot r = ⟨0x4479c8,8⟩ := by simp [Stack.returnSlot, sp, Stack.returnAddressBytes]
  have retRead : (Stack.returnSlot r).Word64At r.external (BitVec.ofNat 64 pc) := by
    rw [retSlot]
    exact v.word (frame.sp ▸ return_word call) (stack _ _ (by decide) (by decide))
  have heapRegionEq : heapRegion fn r = ⟨0x301000,0⟩ := by
    simp [heapRegion, registerRegion, fn, secretKeyFromBytes, arena]
  have dataRegion : slice.region = ⟨0x4479f0,32⟩ := by simp [P256.Spec.Program.Routines.Input.region, slice, size]
  have reads : readRegions r #[slice] = [⟨0x447b10,8⟩, ⟨0x447ac8,8⟩, ⟨0x4479f0,32⟩] := by
    simp [readRegions, pt, lt, dataRegion]
  have fullOutput (ok : fn.accepts #[seed] = true) : fn.outputBytes #[seed] = 32 := by
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp ok
    exact P256.Proofs.SecretKeyFromBytes.secretKeyFromBytes_outputBytes hb
  have outRegion (ok : fn.accepts #[seed] = true) : outputRegion fn r [seed] = ⟨0x447bb0,40⟩ := by
    change (⟨(r.regValue .rcx).toNat, 8 + fn.outputBytes #[seed]⟩ : MemoryRegion) = _
    rw [out, fullOutput ok]
  refine ⟨#[slice], ?_⟩
  refine ⟨⟨v.direction.trans frame.forward⟩, image, ?_, num, ?_, by simp [inputBytes, slice], ?_, ?_, ?_, ?_, ?_,
    v.allocated (statics _ _ (by decide) (by decide)),
    v.allocated (statics _ _ (by decide) (by decide)), ?_, ?_, ?_, ?_⟩
  · exact BitVec.toNat_inj.mp ((congrArg BitVec.toNat v.rip).trans entry)
  · exact (P256.Proofs.SecretKeyFromBytes.secretKeyFromBytes_arguments seed).2 size
  · refine ⟨?_, ?_, ?_⟩
    · change ValidTable (pointerTable r 1)
      rw [pt]; decide
    · change ValidTable (lengthTable r 1)
      rw [lt]; decide
    · intro i
      obtain rfl : i = 0 := Fin.ext (by change i.val = 0; have hi : i.val < 1 := i.isLt; omega)
      change (tableEntry (pointerTable r 1) 0).Word64At _ 0x4479f0 ∧
        (tableEntry (lengthTable r 1) 0).Word64At _ (BitVec.ofNat 64 seed.size) ∧
        (0x4479f0 : BitVec 64) ≠ 0 ∧ slice.region.Bounded ∧ slice.region.HasBytes _ seed
      rw [pt, lt]
      refine ⟨v.word frame.pointerWord (stack _ _ (by decide) (by decide)), ?_, by decide, ?_, ?_⟩
      · rw [size]
        exact v.word frame.lengthWord (stack _ _ (by decide) (by decide))
      · rw [dataRegion]; decide
      · apply hasBytes_of_bytesAt v.pid v.vm (secret_payload frame obs) v.bytes
        exact stack _ seed.size (by decide) (by rw [size]; decide)
  · change (r.regValue .rcx).toNat ≠ 0
    rw [out]; decide
  · intro ok
    change 8 + fn.outputBytes #[seed] ≤ (r.regValue .r8).toNat
    rw [capacity, fullOutput ok]; decide
  · intro ok
    unfold ValidOutput
    rw [outRegion ok]
    exact ⟨by decide, by decide, v.allocated (stack _ _ (by decide) (by decide))⟩
  · refine ⟨0, ?_, ?_⟩
    · have slot : heapLengthSlot r = ⟨0x4479d0, 8⟩ := by simp [heapLengthSlot, sp, Stack.returnAddressBytes]
      rw [slot]
      exact v.word frame.heapWord (stack _ _ (by decide) (by decide))
    · change ValidHeap fn r 0
      simp [ValidHeap, heapRegionEq, MemoryRegion.Allocated, MemoryRegion.Contains]
      intro a lo hi; omega
  · refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
    · rw [localStack]; decide
    · rw [localStack]; exact v.allocated (stack _ _ (by decide) (by decide))
    · change fn.minStackBytes ≤ (r.regValue .rsp).toNat
      rw [stackSize, sp]; decide
    · rw [retSlot]; unfold MemoryRegion.Aligned; decide
    · rw [whole]; decide
  · rw [heapRegionEq, whole, reads]
    exact secret_separation.1
  · intro ok
    rw [outRegion ok, heapRegionEq, whole, reads]
    exact secret_separation.2
  · have rb := return_pc call
    have bound : pc < 2^64 := by omega
    have addr : (returnBoundary r).rip = BitVec.ofNat 64 pc := by
      change memLoad r.external (r.regValue .rsp) 64 = _
      simpa [Stack.returnSlot] using Refine.memLoad_of_word64At retRead
    have readable : MemReadable r (stackPtr r) 8 := by
      have rd : Refine.Readable r.external (r.regValue .rsp) 8 := by
        simpa [Stack.returnSlot] using Refine.readable_of_word64At retRead (by rw [retSlot]; decide)
      exact ⟨rd.low, rd.present⟩
    refine ⟨returnBoundary r, nearReturn64Boundary_eq r (P256.Proofs.Program.readyToStep ready.2 ready.1).dataReady
      ready.2.integer.ss readable, ?_, ?_⟩
    · rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt bound]
      change pc < 2^32
      omega
    · apply p256_outside
      rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt bound]
      omega

end ProvableZdr.Gate.Proof.CallSetup
