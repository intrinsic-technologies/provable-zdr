import P256.Proofs.SecretKeyWrapper.Interface
import P256.Proofs.Program.State
import P256.Proofs.Program.Code
import P256.Proofs.Program.Stack

set_option autoImplicit false

namespace P256.Proofs.SecretKeyWrapper.Epilogue

open P256.Spec P256.Spec.Program P256.Spec.Program.Routines P256.Proofs.Program
open Prelude X86 X86.Machine X86.UserProcess X86Proofs

structure State [bindings : Bindings] (initial t : RamState) : Prop where
  bindingsSupported : MachineRamUnitStrideDecodable bindings t
  machine : SupportedIntegerMachineState bindings.processor t
  loaded : ProgramLoaded t
  directionFlag : DirectionFlagUnset t
  rsp : stackPtr t = stackPtr initial - 216
  output : t.regValue .rbx = initial.regValue .rcx
  capacity : t.regValue .r14 = initial.regValue .r8
  saved : ∀ entry ∈ savedRegisters,
    memLoad t.external (stackPtr initial - BitVec.ofNat 64 entry.2) 64 =
      initial.regValue entry.1
  returnAddress : memLoad t.external (stackPtr initial) 64 = (returnBoundary initial).rip
  allocated : ∀ a : BitVec 64, (initial.external[a]?).isSome → (t.external[a]?).isSome

theorem State.of_inline [Bindings] {initial t : RamState}
    (state : InlineState initial t) : State initial t :=
  ⟨state.bindingsSupported, state.machine, state.loaded, state.directionFlag,
    state.rsp, state.output, state.capacity, state.saved, state.returnAddress, state.allocated⟩

theorem State.after_registers [Bindings] {initial t u : RamState} {cs : List Component}
    (state : State initial t) (ready : ReadyToStep u) (agrees : AgreesExcept cs t u)
    (memory : ∀ c ∈ cs, ∀ a, ¬ c.Covers a)
    (registers : ∀ r ∈ [4, 3, 14], Component.reg r ∉ cs)
    (df : Component.df ∉ cs) : State initial u := by
  have hm := agrees.external memory
  refine ⟨bindingsSupported_of_ready_agrees state.bindingsSupported ready agrees,
    supportedMachine_of_ready_agrees state.machine ready agrees,
    ?_, agrees.directionFlagClear df state.directionFlag,
    (agrees.read (n := 64) (registers 4 (by simp))).trans state.rsp,
    (agrees.read (n := 64) (registers 3 (by simp))).trans state.output,
    (agrees.read (n := 64) (registers 14 (by simp))).trans state.capacity,
    ?_, ?_, ?_⟩
  · simpa only [ProgramLoaded, hm] using state.loaded
  · simpa only [hm] using state.saved
  · simpa only [hm] using state.returnAddress
  · intro a ha
    rw [hm]
    exact state.allocated a ha

end P256.Proofs.SecretKeyWrapper.Epilogue
