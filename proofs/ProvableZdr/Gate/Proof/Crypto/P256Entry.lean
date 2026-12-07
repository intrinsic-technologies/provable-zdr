import ProvableZdr.Gate.Proof.Crypto.Slices
import P256.Spec.Program
import X86Proofs.Program.Execution
import X86Proofs.Refine.Lemma.Region

namespace ProvableZdr.Gate.Proof.Crypto
open Spec Spec.Gate Prelude X86 P256.Spec.Program.Routines

/-- Geometry and machine information for the P-256 release caller. Byte contents
of tables, the heap-length argument and the return address are obtained at the observed entry. -/
structure P256Layout [Machine.Bindings] {s r} (v : EntryView s r) (fn : Routine)
    (inputs : List ByteArray) (slices : Array P256.Spec.Program.Routines.Input) : Prop where
  df : DirectionFlagUnset r
  image : ProgramLoaded r
  output : ReadRegion v (outputRegion fn r inputs)
  size : fn.accepts inputs.toArray = true → 8 + fn.outputBytes inputs.toArray ≤ 73
  allocator : v.Covers allocatorStateRegion
  random : v.Covers randomSourceRegion
  heapWord : v.Covers (heapLengthSlot r)
  stack : Stack.Valid r fn.minStackBytes ∧ (callStack fn r).Bounded
  separate : MemorySeparation #v[heapRegion fn r, allocatorStateRegion, randomSourceRegion,
    callStack fn r] (readRegions r slices)
  written : fn.accepts inputs.toArray = true →
    MemorySeparation #v[outputRegion fn r inputs, heapRegion fn r, allocatorStateRegion,
      randomSourceRegion, callStack fn r] (readRegions r slices)
  dataReady : X86Proofs.DataReady r
  ss : r.SS = X86.UserProcess.userStackSegment
  stackRead : X86Proofs.MemReadable r (X86Proofs.stackPtr r) 8
  returnSlot : v.Covers (Stack.returnSlot r)
  returnTarget : ∀ pc, wordAt s (reg s .rsp) pc → pc < 2^64 →
    pc < userAddressLimit ∧ ¬ InProgram (BitVec.ofNat 64 pc)

theorem p256ValidCall [Machine.Bindings] {s r} {fn : Routine} {inputs : List ByteArray} {slices : Array P256.Spec.Program.Routines.Input}
    (v : EntryView s r) (ip : s.RIP.toNat = fn.entryAddress.toNat)
    (pc : Nat) (returnRead : wordAt s (reg s .rsp) pc) (pcBound : pc < 2^64)
    (count : reg s .rsi = inputs.length) (capacity : reg s .r8 = 73)
    (heap : wordAt s (reg s .rsp+8) 0) (heapSize : fn.heapBytes inputs.length = 0)
    (args : fn.arguments inputs.toArray = true) (payloads : inputBytes slices = inputs.toArray)
    (tables : ValidInputs r slices) (layout : P256Layout v fn inputs slices) :
    ValidCall fn r inputs := by
  have ret := layout.returnTarget pc returnRead pcBound
  have num : (r.regValue .rsi).toNat = inputs.length := by simpa [reg, v.registers] using count
  have cap : (r.regValue .r8).toNat = 73 := by simpa [reg, v.registers] using capacity
  refine ⟨slices, ⟨layout.df, layout.image, ?_, ?_, args, payloads, tables, layout.output.nonzero,
    ?_, ?_, ?_, v.allocated layout.allocator, v.allocated layout.random, layout.stack,
    layout.separate, layout.written, ?_⟩⟩
  · exact BitVec.toNat_inj.mp ((congrArg BitVec.toNat v.rip).trans ip)
  · exact num
  · rw [cap]
    exact layout.size
  · intro _
    exact ⟨layout.output.nonzero, layout.output.bounded, v.allocated layout.output.covers⟩
  · refine ⟨0, ?_, ?_⟩
    · simpa [heapLengthSlot, Stack.returnAddressBytes, reg, v.registers] using
        v.word heap (by simpa [heapLengthSlot, Stack.returnAddressBytes, reg, v.registers] using layout.heapWord)
    · simp [ValidHeap, heapRegion, num, heapSize, MemoryRegion.Allocated, registerRegion, MemoryRegion.Contains]
      intro addr lower upper
      omega
  · have hword : (Stack.returnSlot r).Word64At r.external (BitVec.ofNat 64 pc) := by
      simpa [Stack.returnSlot, Stack.returnAddressBytes, reg, v.registers] using
        v.word returnRead (by simpa [Stack.returnSlot, Stack.returnAddressBytes, reg, v.registers] using layout.returnSlot)
    have hpc : (X86Proofs.returnBoundary r).rip = BitVec.ofNat 64 pc := by
      have load := X86Proofs.Refine.memLoad_of_word64At hword
      change X86Proofs.memLoad r.external (r.regValue .rsp) 64 = BitVec.ofNat 64 pc
      simpa [Stack.returnSlot] using load
    refine ⟨X86Proofs.returnBoundary r, X86Proofs.nearReturn64Boundary_eq r layout.dataReady layout.ss layout.stackRead, ?_, ?_⟩
    · simpa [hpc, BitVec.toNat_ofNat, Nat.mod_eq_of_lt pcBound] using ret.1
    · rw [hpc]
      exact ret.2

end ProvableZdr.Gate.Proof.Crypto
