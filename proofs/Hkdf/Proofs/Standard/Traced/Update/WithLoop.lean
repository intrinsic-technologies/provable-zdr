import Hkdf.Proofs.Standard.Traced.Update.WithLong
import Hkdf.Proofs.Standard.Traced.Update.WithEntry

set_option autoImplicit false

namespace Hkdf.Proofs.Standard.Update

open Hkdf.Spec.Program Prelude X86 X86.Machine X86.UserProcess X86Proofs

theorem absorb_one_with [Bindings] {initial s : RamState} {salt : Option ByteArray}
    {inputs : Array Input} {index : Nat} (ctx : Context initial salt inputs)
    (state : LoopState initial s salt inputs index)
    (selected : RamState → Prop) (hooks : UpdateHooks initial salt inputs selected) (sel : selected s) :
    ∃ fuel t, Advances (returnBoundary initial) fuel s t ∧ selected t ∧ ReadyToStep t ∧
      ((index + 1 = inputs.size ∧ Completed initial t salt inputs) ∨
        LoopState initial t salt inputs (index + 1)) := by
  obtain ⟨short, prepareFuel, u, prepareRun, selU, readyU, prepared⟩ := prepare_input_with ctx state selected hooks sel
  have consumed : ∃ fuel v, Advances (returnBoundary initial) fuel u v ∧ selected v ∧ ReadyToStep v ∧
      InputDone initial v salt inputs index short := by
    cases short
    · exact long_input_with ctx readyU prepared selected hooks selU
    · exact Short.short_input_with ctx readyU prepared selected hooks selU
  obtain ⟨inputFuel, v, inputRun, selV, readyV, done⟩ := consumed
  obtain ⟨finishFuel, t, finishRun, selT, readyT, outcome⟩ := finish_input_with ctx readyV done selected hooks selV
  exact ⟨prepareFuel + inputFuel + finishFuel, t,
    (prepareRun.trans inputRun).trans finishRun, selT, readyT, outcome⟩

theorem absorb_all_with [Bindings] {initial s : RamState} {salt : Option ByteArray}
    {inputs : Array Input} {index : Nat} (ctx : Context initial salt inputs)
    (state : LoopState initial s salt inputs index)
    (selected : RamState → Prop) (hooks : UpdateHooks initial salt inputs selected) (sel : selected s) :
    ∃ fuel t, Advances (returnBoundary initial) fuel s t ∧ selected t ∧ ReadyToStep t ∧
      Completed initial t salt inputs := by
  generalize remainingEq : inputs.size - index = remaining
  induction remaining generalizing s index with
  | zero => have := state.remaining; omega
  | succ remaining ih =>
    obtain ⟨fuel, u, run, selU, readyU, done | more⟩ := absorb_one_with ctx state selected hooks sel
    · exact ⟨fuel, u, run, selU, readyU, done.2⟩
    · obtain ⟨tailFuel, t, tailRun, selT, readyT, completed⟩ :=
        ih more selU (by have := state.remaining; omega)
      exact ⟨fuel + tailFuel, t, run.trans tailRun, selT, readyT, completed⟩

theorem from_initialized_with [Bindings] {initial s : RamState} {salt : Option ByteArray}
    {inputs : Array Input} (ctx : Context initial salt inputs) (ready : ReadyToStep s)
    (initialized : Initialized initial s salt)
    (selected : RamState → Prop) (hooks : UpdateHooks initial salt inputs selected) (sel : selected s) :
    ∃ fuel t, Advances (returnBoundary initial) fuel s t ∧ selected t ∧ ReadyToStep t ∧
      Completed initial t salt inputs := by
  obtain ⟨fuel, u, run, selU, readyU, done | more⟩ := start_with ctx ready initialized selected hooks sel
  · exact ⟨fuel, u, run, selU, readyU, done.2⟩
  · obtain ⟨tailFuel, t, tailRun, selT, readyT, completed⟩ := absorb_all_with ctx more selected hooks selU
    exact ⟨fuel + tailFuel, t, run.trans tailRun, selT, readyT, completed⟩

end Hkdf.Proofs.Standard.Update
