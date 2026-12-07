import Hkdf.Proofs.ExpandFromPrk.BodyFrame
import Hkdf.Proofs.ExpandFromPrk.Return
import Hkdf.Proofs.ExpandFromPrk.Status
import Hkdf.Proofs.Common.Model
import Hkdf.Proofs.Common.Memory.Output

namespace Hkdf.Proofs.ExpandFromPrk

open Hkdf.Spec Hkdf.Spec.Program Hkdf.Proofs.Program Hkdf.Proofs.Common
open Hkdf.Proofs.Common.CallFrame Hkdf.Proofs.Common.Machine
open Hkdf.Proofs.NewExpand (ExpandResult writtenLength)
open Prelude X86 X86.Machine X86.UserProcess X86Proofs

attribute [local irreducible] RFC5869.expandFromPrk

/-- The conclusion of the exported contract for a particular initial state. -/
def CallResult [bindings : Bindings] (initial : RamState) (prk : ByteArray) (info : Array Input)
    (length : Nat) : Prop :=
  ∃ (fuel : Nat) (final : Machine.RamState),
      UniqueExecution initial fuel final ∧
      SupportedIntegerMachineState bindings.processor final ∧
      MachineRamUnitStrideDecodable bindings final ∧
      CalleeSavedRegistersUnchanged initial final ∧
      DirectionFlagUnset final ∧
      match RFC5869.expandFromPrk .sha256 prk (concatenation info) length with
      | .ok okm =>
        SuccessfulStatus final ∧
        MemoryWriteFrame initial final
          #v[expandOutputRegion initial length,
            Stack.region initial hkdfSha256ExpandMinStackBytes] ∧
        readOutput (expandOutputRegion initial length) final.external = .ok okm
      | .error .invalidPrkLength =>
        FailureStatus final invalidPrkLengthStatus ∧
        MemoryWriteFrame initial final #v[Stack.region initial hkdfSha256ExpandMinStackBytes]
      | .error .invalidLength =>
        FailureStatus final invalidLengthStatus ∧
        MemoryWriteFrame initial final #v[Stack.region initial hkdfSha256ExpandMinStackBytes]

theorem returnFromBody [bindings : Bindings] {initial c d : RamState} {prk : ByteArray}
    {info : Array Input} {length : Nat}
    (env : MachineRamUnitStrideDecodable bindings initial)
    (supported : SupportedIntegerMachineState bindings.processor initial)
    (call : ValidExpandCall Extracted.hkdfSha256ExpandAddress hkdfSha256ExpandMinStackBytes initial prk info length)
    (enough : 32 ≤ prk.size) (outside : ¬ InProgram (returnBoundary initial).rip)
    (core : BodyEntry initial c) (result : ExpandResult c d (returnBoundary initial) prk (concatenation info) length) :
    CallResult initial prk info length := by
  have machine := SupportedMachine.of_root bindings initial supported env
  obtain ⟨saved, frame⟩ := bodyFrame call enough core result
  have sp : stackPtr d = stackPtr initial - 376 := by rw [show stackPtr d = _ from result.rsp, core.boundary]
  have pc : d.RIP = 0x20001401 := by rw [result.rip, core.boundary]
  obtain ⟨u, statusRun, readyU, target, converted, kept⟩ :=
    expandStatus (supportedMachine_readyToStep result.machine) result.loaded pc outside
  have noMem : ∀ a c, c ∈ ([.reg 0,.flags,.rip] : List Component) → ¬ c.Covers a := by simp [Component.Covers]
  have memU := kept.external (fun c hc a => noMem a c hc)
  have spU : stackPtr u = stackPtr initial - 376 := (kept.read (n := 64) (r := 4) (by decide)).trans sp
  have loadedU : ProgramLoaded u := fun a b belongs =>
    (Crypto.Compat.ram_byte_unchanged kept a (noMem a)).trans (result.loaded a b belongs)
  obtain ⟨_, final, returned, supportedF, registers, direction, memF, retStatus⟩ := finishReturn
    call.stack call.returnAddress (saved.of_agrees kept noMem) spU target
    (supportedMachine_of_ready_agrees result.machine readyU kept) loadedU
    (kept.directionFlagClear (by decide) result.abi.2.1)
    (fun a ha => kept.grow _ (result.allocated a (core.run.allocated a ha)))
  have memory := memF.trans memU
  have status := (congrArg (BitVec.setWidth 32) retStatus).trans converted
  obtain ⟨_, toCore⟩ := core.run.execution
  obtain ⟨_, body⟩ := result.execution
  have ready := Hkdf.Proofs.Common.Machine.supportedMachine_readyToStep machine
  have readable : MemReadable initial (stackPtr initial) 8 := by
    simpa using CallFrame.stack_readable call.stack (fun _ h => h)
      (offset := 0) (len := 8) (by omega) (by omega)
  obtain ⟨fuel, unique⟩ := Returns.unique_of_boundary
    (nearReturn64Boundary_eq initial ready.dataReady ready.ram.cpu.ss readable)
    (((toCore.trans body).trans statusRun).returns returned)
  refine ⟨fuel, final, unique, supportedF.supported, supportedF.to_environment env.stringStride,
    registers, direction, ?_⟩
  by_cases large : 8160 < length
  · have reject := (expandFromPrk_sha256_invalidLength_iff prk (concatenation info) length).2 ⟨enough, large⟩
    rw [reject]
    refine ⟨?_, ?_⟩
    · change (final.regValue .rax).setWidth 32 = invalidLengthStatus
      simp only [status, result.status, large, ↓reduceIte]
      rfl
    · intro addr outside
      rw [memory]
      apply frame addr
      intro region member contains
      rcases (show region = expandOutputRegion initial (writtenLength length) ∨
          region = Stack.region initial hkdfSha256ExpandMinStackBytes by simpa using member) with rfl | rfl
      · simp [writtenLength, Nat.not_le.mpr large, expandOutputRegion, registerRegion, MemoryRegion.Contains] at contains
        omega
      · exact outside _ (Vector.mem_singleton_self _) contains
  · have small := Nat.le_of_not_gt large
    obtain ⟨bytes, model, stored⟩ := result.output small
    rw [model]
    refine ⟨?_, ?_, ?_⟩
    · change (final.regValue .rax).setWidth 32 = 0
      simp only [status, result.status, large, ↓reduceIte]
      rfl
    · intro addr outside
      rw [memory]
      exact frame addr (by simpa only [writtenLength, small, ↓reduceIte] using outside)
    · rw [memory]
      have same : registerRegion c .rcx length = expandOutputRegion initial length := by
        change (⟨(c.regValue .rcx).toNat, length⟩ : MemoryRegion) = ⟨(initial.regValue .r8).toNat, length⟩
        rw [core.output]
      rw [same] at stored
      exact Hkdf.Proofs.Common.Memory.readOutput_of_hasBytes stored

end Hkdf.Proofs.ExpandFromPrk
