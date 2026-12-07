import ProvableZdr.Gate.Proof.Crypto.KeyWatched
import ProvableZdr.Gate.Proof.Crypto.BridgeEntry
import P256.Proofs.Program.Code

namespace ProvableZdr.Gate.Proof.Crypto

open X86 X86.Machine X86.UserProcess X86Proofs LinuxUserProofs Prelude
local instance keyCallBindings : Bindings := Platform.Profile.bindings 0

private theorem tableWordBound {reg : MemoryRegion} {n i} (bound : reg.Bounded)
    (size : reg.size = 8*n) (index : i < n) : (⟨reg.start + 8*i, 8⟩ : MemoryRegion).Bounded := by
  change reg.start + reg.size < 2^32 at bound
  change reg.start + 8*i + 8 < 2^32
  omega

private theorem returnBound {r : RamState} {n} (stack : Stack.Valid r n) : (Stack.returnSlot r).Bounded := by
  have bound := stack.1
  change (r.regValue .rsp).toNat - n + ((r.regValue .rsp).toNat + 8 - ((r.regValue .rsp).toNat - n)) < 2^32 at bound
  change (r.regValue .rsp).toNat + 8 < 2^32
  omega

section Hkdf
open Hkdf.Spec.Program

private theorem hkdfLoaded {s r im} {v : EntryView s r} (fp : Footprint v im)
    (loaded : ProgramLoaded r) : ProgramLoaded (runnerRAM v) := by
  intro a b member
  rw [runnerRAM_read fp a (Hkdf.Proofs.Common.Machine.inProgram_low ⟨b, member⟩)]
  exact loaded _ _ member

private theorem hkdfInput {s r im reg bs} {v : EntryView s r} (fp : Footprint v im)
    (input : ValidInput r.external reg bs) : ValidInput (runnerRAM v).external reg bs :=
  ⟨input.1, runnerRAM_bytes fp input.1 input.2⟩

private theorem hkdfOutput {s r im reg} {v : EntryView s r} (fp : Footprint v im)
    (out : ValidOutput r.external reg) : ValidOutput (runnerRAM v).external reg :=
  ⟨out.1, runnerRAM_allocated fp out.1 out.2⟩

private theorem hkdfReturn {s r im n} {v : EntryView s r} (fp : Footprint v im)
    (stack : Stack.Valid r n) (ret : ValidReturnAddress r) : ValidReturnAddress (runnerRAM v) := by
  obtain ⟨addr, word, rest⟩ := ret
  exact ⟨addr, runnerRAM_word (reg := Stack.returnSlot r) fp (returnBound stack) word, rest⟩

theorem runnerRAM_extract {s r im routine salt ikm} {v : EntryView s r} (fp : Footprint v im)
    (call : ValidExtractCall routine r salt ikm) : ValidExtractCall routine (runnerRAM v) salt ikm := by
  refine {call with
    programLoaded := hkdfLoaded fp call.programLoaded, ikmInMemory := ?_,
    saltInMemory := fun bs mem => hkdfInput fp (call.saltInMemory bs mem),
    outputInMemory := hkdfOutput fp call.outputInMemory, stack := runnerRAM_stack fp call.stack,
    returnAddress := hkdfReturn fp call.stack call.returnAddress}
  intro i
  obtain ⟨addr, size, input⟩ := call.ikmInMemory i
  have positive : 0 < ikm.size := Nat.zero_lt_of_lt i.isLt
  exact ⟨runnerRAM_word fp (tableWordBound (call.pointerTableValid positive) rfl i.isLt) addr,
    runnerRAM_word fp (tableWordBound (call.lengthTableValid positive) rfl i.isLt) size,
    hkdfInput fp input⟩

theorem runnerRAM_expand {s r im entry n prk info len} {v : EntryView s r} (fp : Footprint v im)
    (call : ValidExpandCall entry n r prk info len) : ValidExpandCall entry n (runnerRAM v) prk info len := by
  refine {call with
    programLoaded := hkdfLoaded fp call.programLoaded,
    prkInMemoryIfAccepted := fun h => hkdfInput fp (call.prkInMemoryIfAccepted h),
    infoInMemoryIfWritten := ?_, outputInMemoryIfWritten := fun a b c => hkdfOutput fp (call.outputInMemoryIfWritten a b c),
    stack := runnerRAM_stack fp call.stack, returnAddress := hkdfReturn fp call.stack call.returnAddress}
  intro key pos lim
  obtain ⟨table, entries⟩ := call.infoInMemoryIfWritten key pos lim
  refine ⟨table, fun i => ?_⟩
  have full := table (Nat.zero_lt_of_lt i.isLt)
  have size : (sliceTable r info.size).size = 8*(2*info.size) := by
    change 16*info.size = 8*(2*info.size)
    omega
  obtain ⟨word, length, input⟩ := entries i
  have index := i.isLt
  exact ⟨runnerRAM_word fp (tableWordBound full size (i := 2*i.val) (by omega)) word,
    runnerRAM_word fp (tableWordBound full size (i := 2*i.val+1) (by omega)) length, hkdfInput fp input⟩

end Hkdf

/-- Both bare runners pop the same return address under the fixed identity mapping. -/
theorem runnerRAM_boundary {s r im n} {v : EntryView s r} (fp : Footprint v im)
    (machine : MachineReady r) (stack : Stack.Valid r n) :
    nearReturn64Boundary (runnerRAM v) = nearReturn64Boundary r := by
  have bare := P256.Proofs.Program.readyToStep machine.2 machine.1
  have filtered := runnerRAM_ready v machine
  have other := P256.Proofs.Program.readyToStep filtered.2 filtered.1
  rw [nearReturn64Boundary_eq r bare.dataReady bare.ram.cpu.ss
    (Hkdf.Proofs.Common.Machine.stack_return_readable stack),
    nearReturn64Boundary_eq _ other.dataReady other.ram.cpu.ss
    (Hkdf.Proofs.Common.Machine.stack_return_readable (runnerRAM_stack fp stack))]
  have same : memLoad (runnerRAM v).external (stackPtr r) 64 = memLoad r.external (stackPtr r) 64 := by
    apply memLoad_congr
    intro i hi
    have bound : (stackPtr r).toNat + 8 < 2^32 := returnBound stack
    change ((runnerRAM v).external[_]?).getD 0 = (r.external[_]?).getD 0
    rw [runnerRAM_read fp _ (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)]
  unfold returnBoundary
  change Except.ok (ReturnBoundary.mk (memLoad (runnerRAM v).external (stackPtr r) 64) _) = _
  rw [same]
  rfl

section P256
open P256.Spec.Program.Routines

private theorem p256Inputs {s r im slices} {v : EntryView s r} (fp : Footprint v im)
    (old : ValidInputs r slices) : ValidInputs (runnerRAM v) slices := by
  refine ⟨old.pointerTableValid, old.lengthTableValid, fun i => ?_⟩
  obtain ⟨address, length, nonzero, bound, bytes⟩ := old.slicesValid i
  exact ⟨runnerRAM_word (reg := tableEntry (pointerTable r _) i) fp
      (tableWordBound old.pointerTableValid.2 rfl i.isLt) address,
    runnerRAM_word (reg := tableEntry (lengthTable r _) i) fp
      (tableWordBound old.lengthTableValid.2 rfl i.isLt) length,
    nonzero, bound, runnerRAM_bytes fp bound bytes⟩

private theorem p256Heap {s r im routine length} {v : EntryView s r} (fp : Footprint v im)
    (heap : ValidHeap routine r length) : ValidHeap routine (runnerRAM v) length := by
  refine ⟨heap.1, heap.2.1, ?_⟩
  by_cases zero : (heapRegion routine r).size = 0
  · intro a member
    change (heapRegion routine r).start ≤ a.toNat ∧ a.toNat < (heapRegion routine r).start + (heapRegion routine r).size at member
    omega
  · apply runnerRAM_allocated (reg := heapRegion routine r) fp _ heap.2.2
    have size := heap.1
    have limit := (heap.2.1 (Nat.pos_of_ne_zero zero)).2.2
    change (r.regValue .r9).toNat + length < 2^32 at limit
    change (r.regValue .r9).toNat + (heapRegion routine r).size < 2^32
    omega

theorem runnerRAM_p256 {s r im routine inputs slices} {v : EntryView s r} (fp : Footprint v im)
    (machine : MachineReady r) (call : ValidCallWithSlices routine r inputs slices) :
    ValidCallWithSlices routine (runnerRAM v) inputs slices := by
  refine {call with
    programLoaded := ?_
    inputsInMemory := p256Inputs fp call.inputsInMemory
    outputInMemoryIfAccepted := ?_
    heapInMemory := ?_
    allocatorStateInMemory := runnerRAM_allocated fp (by change 0x300000+24 < 2^32; decide) call.allocatorStateInMemory
    randomSourceInMemory := runnerRAM_allocated fp (by change 0x300018+16 < 2^32; decide) call.randomSourceInMemory
    stackAvailable := ⟨runnerRAM_stack fp call.stackAvailable.1, call.stackAvailable.2⟩
    returnAddress := ?_}
  · intro a b member
    rw [runnerRAM_read fp a (P256.Proofs.Program.inProgram_low ⟨b, member⟩)]
    exact call.programLoaded _ _ member
  · intro accepted
    obtain ⟨nonzero, bound, alloc⟩ := call.outputInMemoryIfAccepted accepted
    exact ⟨nonzero, bound, runnerRAM_allocated (reg := outputRegion routine r inputs) fp bound alloc⟩
  · obtain ⟨len, word, heap⟩ := call.heapInMemory
    have bound := call.stackAvailable.2
    let sp := (r.regValue .rsp).toNat
    let floor := sp - routine.minStackBytes
    change floor + (sp + 16 - floor) < 2^32 at bound
    have fits : (heapLengthSlot r).Bounded := by
      change sp + 8 + 8 < 2^32
      dsimp [floor] at bound
      omega
    exact ⟨len, runnerRAM_word (reg := heapLengthSlot r) fp fits word, p256Heap fp heap⟩
  · obtain ⟨b, ret, tail⟩ := call.returnAddress
    exact ⟨b, (runnerRAM_boundary fp machine call.stackAvailable.1).trans ret, tail⟩

end P256

end ProvableZdr.Gate.Proof.Crypto
