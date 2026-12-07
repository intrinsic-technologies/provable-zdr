import Hkdf.Proofs.Common.Encoding.Serialize.PushStack
import Hkdf.Proofs.Common.Machine.Boundary
import Hkdf.Proofs.Standard.State
import Hkdf.Proofs.Common.ExtractCaller.EnterKey
import Hkdf.Proofs.Common.ExtractCaller.Normalize
import Hkdf.Proofs.Common.ExtractCaller.Spill
import Hkdf.Proofs.Common.ExtractCaller.Prepare
import Hkdf.Proofs.Common.Machine.StackRegion
import Hkdf.Proofs.Common.ExtractCaller.Allocate
import Hkdf.Proofs.Common.Encoding.Serialize.Prologue
import Hkdf.Proofs.Common.CallFrame
import Hkdf.Proofs.Common.Machine.Code

set_option autoImplicit false

namespace Hkdf.Proofs.Common.ExtractCaller

open Prelude X86 X86.Machine X86.UserProcess X86Proofs
open Hkdf.Spec.Program
open Hkdf.Proofs.Common
open Hkdf.Proofs.Common.Machine

theorem save_registers [bindings : Bindings]
    {initial : RamState} {salt : Option ByteArray} {inputs : Array Input}
    {routine : Routine} {codeOffset : Nat}
    (environment : MachineRamUnitStrideDecodable bindings initial)
    (machine : SupportedIntegerMachineState bindings.processor initial)
    (call : ValidExtractCall routine initial salt inputs)
    (reserve : 48 ≤ routine.minStackBytes)
    (entry : routine.entryAddress = Extracted.textAddress + BitVec.ofNat 64 codeOffset)
    (code : Hkdf.Proofs.Common.Encoding.Serialize.SaveCode codeOffset) :
    ∃ s, Advances (returnBoundary initial) 6 initial s ∧ ReadyToStep s ∧
      CallFrame.Running initial (returnBoundary initial)
        #v[Stack.region initial routine.minStackBytes] s ∧
      s.RIP = Extracted.textAddress + BitVec.ofNat 64 (codeOffset + 10) ∧
      stackPtr s = stackPtr initial - 48 ∧
      s.external = Hkdf.Proofs.Common.Encoding.Serialize.saveMemory initial ∧
      AgreesExcept (Hkdf.Proofs.Common.Encoding.Serialize.saveFrame initial) initial s := by
  have ready := (Hkdf.Proofs.Common.Machine.entryReady bindings environment machine
    call.programLoaded).ready
  have outside := (Hkdf.Proofs.Common.Machine.returnBoundary_valid
    ready call.stack call.returnAddress).2.2
  have push : Hkdf.Proofs.Common.Encoding.Serialize.PushSteps initial (returnBoundary initial) := by
    constructor
    intro s ready loaded grow src offset codeOffset rsp rip bound align size bytes
    exact Hkdf.Proofs.Common.Encoding.Serialize.push_exists_of_stack call.stack
      (call.stackSeparation.2 _ (by simp)).2 outside ready loaded grow src offset codeOffset
      rsp rip (by omega) align size bytes
  obtain ⟨s, run, readyS, loaded, rip, rsp, memory, agrees⟩ :=
    Hkdf.Proofs.Common.Encoding.Serialize.save_registers_of_push push ready call.programLoaded
      (call.entry.trans entry) code
  have initialRunning : CallFrame.Running initial (returnBoundary initial)
      #v[Stack.region initial routine.minStackBytes] initial :=
    CallFrame.Running.initial (Hkdf.Proofs.Program.SupportedMachine.of_root
      bindings initial machine environment) call.programLoaded call.directionFlagUnset
  have within {offset : BitVec 64} (bound : offset.toNat ≤ routine.minStackBytes)
      (lower : 8 ≤ offset.toNat) {address : BitVec 64}
      (covered : (Component.mem (stackPtr initial - offset) 8).Covers address) :
      (Stack.region initial routine.minStackBytes).Contains address.toNat := by
    apply Hkdf.Proofs.Common.Machine.stackRegion_contains_sub call.stack.2.2.1 bound lower
    simpa only [BitVec.ofNat_toNat, BitVec.setWidth_eq] using covered
  have writes : WritesWithin (Hkdf.Proofs.Common.Encoding.Serialize.saveFrame initial)
      #v[Stack.region initial routine.minStackBytes] := by
    intro component member address covered
    simp only [Hkdf.Proofs.Common.Encoding.Serialize.saveFrame, List.mem_cons,
      List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact covered.elim
    · exact covered.elim
    all_goals exact ⟨Stack.region initial routine.minStackBytes, by simp,
      within (by simp only [BitVec.reduceToNat]; omega) (by decide) covered⟩
  have running := initialRunning.of_agrees run readyS agrees writes
    (fun region member address contained inProgram ↦
      (call.stackSeparation.2 region member).2 address contained (.inl inProgram))
    (by simp only [Hkdf.Proofs.Common.Encoding.Serialize.saveFrame, List.mem_cons,
      List.not_mem_nil, or_false, reduceCtorEq, not_false_eq_true])
  exact ⟨s, run, readyS, running, rip, rsp, memory, agrees⟩

theorem prologue [bindings : Bindings]
    {initial : RamState} {salt : Option ByteArray} {inputs : Array Input}
    {routine : Routine} {codeOffset : Nat} {amount : BitVec 32}
    (environment : MachineRamUnitStrideDecodable bindings initial)
    (machine : SupportedIntegerMachineState bindings.processor initial)
    (call : ValidExtractCall routine initial salt inputs)
    (reserve : 48 ≤ routine.minStackBytes)
    (entry : routine.entryAddress = Extracted.textAddress + BitVec.ofNat 64 codeOffset)
    (code : Hkdf.Proofs.Common.Encoding.Serialize.SaveCode codeOffset)
    (bounded : codeOffset + 17 < 115149)
    (bytes : Extracted.textBytes.toListFrom (codeOffset + 10) 7 =
      0x48 :: 0x81 :: 0xec :: immBytes 32 amount) :
    ∃ s, Advances (returnBoundary initial) 7 initial s ∧ ReadyToStep s ∧
      CallFrame.Running initial (returnBoundary initial)
        #v[Stack.region initial routine.minStackBytes] s ∧
      s.RIP = Extracted.textAddress + BitVec.ofNat 64 (codeOffset + 17) ∧
      stackPtr s = stackPtr initial - 48 - amount.signExtend 64 ∧
      s.external = Hkdf.Proofs.Common.Encoding.Serialize.saveMemory initial ∧
      AgreesExcept (Hkdf.Proofs.Common.Encoding.Serialize.saveFrame initial ++
        [.reg 4, .flags, .rip]) initial s := by
  obtain ⟨s, run, ready, running, rip, rsp, memory, agrees⟩ :=
    save_registers environment machine call reserve entry code
  have initialReady := (Hkdf.Proofs.Common.Machine.entryReady bindings environment machine
    call.programLoaded).ready
  have outside := (Hkdf.Proofs.Common.Machine.returnBoundary_valid
    initialReady call.stack call.returnAddress).2.2
  obtain ⟨t, runSub, readyT, _, _, ripT, rspT, frame, memoryT⟩ :=
    Allocate.sub_rsp ready running.machine running.loaded outside rip bounded bytes
  have writes : WritesWithin [.reg 4, .flags, .rip]
      #v[Stack.region initial routine.minStackBytes] := by
    intro component member address covered
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl <;> exact covered.elim
  have runningT := running.of_agrees runSub readyT frame writes
    (fun region member address contained inProgram ↦
      (call.stackSeparation.2 region member).2 address contained (.inl inProgram))
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq,
      not_false_eq_true])
  exact ⟨t, run.trans runSub, readyT, runningT, ripT,
    rspT.trans (congrArg (fun p ↦ p - amount.signExtend 64) rsp),
    memoryT.trans memory, agrees.trans frame⟩

theorem standard_prologue [bindings : Bindings]
    {initial : RamState} {salt : Option ByteArray} {inputs : Array Input}
    (context : Hkdf.Proofs.Standard.Context initial salt inputs) :
    ∃ s, Advances (returnBoundary initial) 7 initial s ∧ ReadyToStep s ∧
      CallFrame.Running initial (returnBoundary initial)
        #v[Stack.region initial hkdfSha256Extract.minStackBytes] s ∧
      s.RIP = 0x20001431 ∧ stackPtr s = stackPtr initial - 520 ∧
      s.external = Hkdf.Proofs.Common.Encoding.Serialize.saveMemory initial ∧
      AgreesExcept (Hkdf.Proofs.Common.Encoding.Serialize.saveFrame initial ++
        [.reg 4, .flags, .rip]) initial s := by
  obtain ⟨s, run, ready, running, rip, rsp, memory, agrees⟩ :=
    prologue (codeOffset := 0x1420) (amount := 472)
      context.environment context.machine context.call (by decide +kernel)
      (by decide +kernel) (by constructor <;> decide +kernel) (by decide +kernel)
      (by decide +kernel)
  refine ⟨s, run, ready, running, rip.trans (by decide +kernel), ?_, memory, agrees⟩
  rw [BitVec.sub_sub,
    show (48 : BitVec 64) + (BitVec.signExtend 64 (472 : BitVec 32)) = 520
      by decide +kernel] at rsp
  exact rsp

end Hkdf.Proofs.Common.ExtractCaller
