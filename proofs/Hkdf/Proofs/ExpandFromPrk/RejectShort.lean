import Hkdf.Proofs.ExpandFromPrk.Dispatch
import Hkdf.Proofs.ExpandFromPrk.Return

namespace Hkdf.Proofs.ExpandFromPrk

open Hkdf.Spec Hkdf.Spec.Program Hkdf.Proofs.Program Hkdf.Proofs.Common
open Hkdf.Proofs.Common.CallFrame Hkdf.Proofs.Common.Machine
open Prelude X86 X86.Machine X86.UserProcess X86Proofs

/-- The short-PRK rejection branch of the call-level contract, for an arbitrary
info array and output length. The wrapper reads neither the PRK nor the output. -/
theorem rejects_short_prk [bindings : Bindings] {initial : RamState} {prk : ByteArray}
    {info : Array Input} {length : Nat}
    (environment : MachineRamUnitStrideDecodable bindings initial)
    (supported : SupportedIntegerMachineState bindings.processor initial)
    (call : ValidExpandCall Extracted.hkdfSha256ExpandAddress hkdfSha256ExpandMinStackBytes
      initial prk info length) (short : prk.size < 32) :
    ∃ fuel final, UniqueExecution initial fuel final ∧
      SupportedIntegerMachineState bindings.processor final ∧
      MachineRamUnitStrideDecodable bindings final ∧ CalleeSavedRegistersUnchanged initial final ∧
      DirectionFlagUnset final ∧ FailureStatus final invalidPrkLengthStatus ∧
      MemoryWriteFrame initial final #v[Stack.region initial hkdfSha256ExpandMinStackBytes] := by
  have machine := SupportedMachine.of_root bindings initial supported environment
  have outside : ¬ InProgram (returnBoundary initial).rip := by
    obtain ⟨address, word, _, notProgram⟩ := call.returnAddress
    have eq := Hkdf.Proofs.Common.Memory.memLoad_of_loadBytes64 word.2
    change memLoad initial.external (BitVec.ofNat 64 (stackPtr initial).toNat) 64 = address at eq
    change ¬ InProgram (memLoad initial.external (stackPtr initial) 64)
    simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq] at eq
    rwa [eq]
  obtain ⟨s, running, regs, sp, status, target⟩ := dispatch call machine outside
  obtain ⟨_, t, returned, machineT, saved, df, mem, retStatus⟩ :=
    finishReturn call.stack call.returnAddress regs sp (by simpa [short] using target)
      running.machine running.loaded running.directionFlag running.allocated
  obtain ⟨_, before⟩ := running.execution
  have ready := supportedMachine_readyToStep machine
  have readable : MemReadable initial (stackPtr initial) 8 := by
    simpa using stack_readable call.stack (fun _ h => h)
      (offset := 0) (len := 8) (by omega) (by omega)
  obtain ⟨fuel, unique⟩ := Returns.unique_of_boundary
    (nearReturn64Boundary_eq initial ready.dataReady ready.ram.cpu.ss readable)
    (before.returns returned)
  refine ⟨fuel, t, unique, machineT.supported, machineT.to_environment environment.stringStride,
    saved, df, ?_, ?_⟩
  · change (t.regValue .rax).setWidth 32 = 1
    rw [retStatus, status]
    rfl
  · intro a notStack
    rw [mem]
    exact running.frame a notStack

end Hkdf.Proofs.ExpandFromPrk
