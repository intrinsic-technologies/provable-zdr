import Hkdf.Proofs.Common.StreamPadding.Execution.Control

set_option autoImplicit false

namespace Hkdf.Proofs.Common.StreamPadding.Execution

open Prelude X86 X86.Machine X86.UserProcess X86Proofs
open Hkdf.Spec.Program Hkdf.Proofs.Common.Machine Hkdf.Proofs.Common.CallFrame
open Hkdf.Proofs.Common.Machine

variable [Bindings] {initial s : RamState} {boundary : ReturnBoundary} {inputBytes : Nat}


/-- Bytes covered by a padding helper's stack scratch and hash regions. -/
def PaddingByte (v : Variant) (s : RamState) (a : BitVec 64) : Prop :=
  ∃ region ∈ writes v (stackPtr s), region.Contains a.toNat

theorem copy_observed (v : Variant) (last : Bool)
    (pre : CalleePre initial boundary v.helperEntry inputBytes v.outputBytes v.reserve)
    (running : Running initial boundary (regions v initial) s)
    (rsp : stackPtr s = base v initial) (rip : s.RIP = Stages.copyStart v last)
    (decode : RamState → Option (List Write)) (registered : _root_.Crypto.BlockRow.Checked decode (Stages.copyRows v last)) :
    ∃ t, Advances boundary (if last then 18 else 19) s t ∧ ReadyToStep t ∧
      Running initial boundary (regions v initial) t ∧ (Stages.copyEffect v last s).Holds s t ∧
      _root_.Crypto.StoreTrace decode boundary s (if last then 18 else 19) (PaddingByte v s) := by
  obtain ⟨t,run,ready,_,effect,trace⟩ := Stages.copy_checked v last boundary pre.outerBoundary decode registered
    s (supportedMachine_readyToStep running.machine) (Stages.copy_code running.loaded v last)
      (copy_pre v last pre running rsp rip)
  have within := copy_writes v last s (local_bounds v pre rsp).2
  refine ⟨t,run,ready,?_,effect,trace.mono ?_⟩
  case refine_2 =>
    rintro a ⟨w,member,hit⟩
    exact within w.component (List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨w,member,rfl⟩))) a hit
  exact running_of_local v pre running rsp run ready effect.agrees
    (copy_writes v last s (local_bounds v pre rsp).2)
    (by simp [Stages.copyEffect, Effect.components, Write.component, Operand.component])

theorem zero_observed (v : Variant)
    (pre : CalleePre initial boundary v.helperEntry inputBytes v.outputBytes v.reserve)
    (running : Running initial boundary (regions v initial) s)
    (rsp : stackPtr s = base v initial) (rip : s.RIP = v.pc .zero)
    (decode : RamState → Option (List Write)) (registered : _root_.Crypto.BlockRow.Checked decode (Stages.zeroRows v)) :
    ∃ t, Advances boundary 7 s t ∧ ReadyToStep t ∧
      Running initial boundary (regions v initial) t ∧ (Stages.zeroEffect v s).Holds s t ∧
      _root_.Crypto.StoreTrace decode boundary s 7 (PaddingByte v s) := by
  obtain ⟨t,run,ready,_,effect,trace⟩ := Stages.zero_checked v boundary pre.outerBoundary decode registered
    s (supportedMachine_readyToStep running.machine) (Stages.zero_code v running.loaded)
      (zero_pre v pre running rsp rip)
  have within := zero_writes v s (local_bounds v pre rsp).2
  refine ⟨t,run,ready,?_,effect,trace.mono ?_⟩
  case refine_2 =>
    rintro a ⟨w,member,hit⟩
    exact within w.component (List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨w,member,rfl⟩))) a hit
  exact running_of_local v pre running rsp run ready effect.agrees
    (zero_writes v s (local_bounds v pre rsp).2)
    (by simp [Stages.zeroEffect, Effect.components, Write.component, Operand.component])

theorem length_observed (v : Variant)
    (pre : CalleePre initial boundary v.helperEntry inputBytes v.outputBytes v.reserve)
    (running : Running initial boundary (regions v initial) s)
    (rsp : stackPtr s = base v initial) (rip : s.RIP = v.pc .length)
    (decode : RamState → Option (List Write)) (registered : _root_.Crypto.BlockRow.Checked decode (Stages.lengthRows v)) :
    ∃ t, Advances boundary 5 s t ∧ ReadyToStep t ∧
      Running initial boundary (regions v initial) t ∧ (Stages.lengthEffect v s).Holds s t ∧
      _root_.Crypto.StoreTrace decode boundary s 5 (PaddingByte v s) := by
  obtain ⟨t,run,ready,_,effect,trace⟩ := Stages.length_checked v boundary pre.outerBoundary decode registered
    s (supportedMachine_readyToStep running.machine) (Stages.length_code v running.loaded)
      (length_pre v pre running rsp rip)
  have within := length_writes v s (local_bounds v pre rsp).2
  refine ⟨t,run,ready,?_,effect,trace.mono ?_⟩
  case refine_2 =>
    rintro a ⟨w,member,hit⟩
    exact within w.component (List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨w,member,rfl⟩))) a hit
  exact running_of_local v pre running rsp run ready effect.agrees
    (length_writes v s (local_bounds v pre rsp).2)
    (by simp [Stages.lengthEffect, Effect.components, Write.component, Operand.component])

end Hkdf.Proofs.Common.StreamPadding.Execution
