import Hkdf.Proofs.ExpandFromPrk.SaveRegisters
import Hkdf.Proofs.Common.CallFrame.Stack
import Hkdf.Proofs.Common.Field.Operations.Run.Trace
import X86Proofs.Instructions.Add.Generated.Imm32.Triple
import X86Proofs.Instructions.Pop.Triple

set_option autoImplicit false

namespace Hkdf.Proofs.ExpandFromPrk

open Hkdf.Spec Hkdf.Spec.Program Hkdf.Proofs.Program Prelude X86 X86.Machine X86.UserProcess X86Proofs
open Hkdf.Proofs.Common.Field (AdvanceTriple)
open Hkdf.Proofs.Common.Machine

private def returnBytes : List UInt8 :=
  [0x48,0x81,0xc4,0x48,1,0,0,0x5b,0x41,0x5c,0x41,0x5d,0x41,0x5e,0x41,0x5f,0x5d,0xc3]

private structure ReturnPre (s : RamState) : Prop where
  rip : s.RIP = 0x20001406
  readable : ∀ offset : BitVec 64, offset.toNat ≤ 376 →
    MemReadable s (stackPtr s + offset) 8

private def returnPrefixEffect (s : RamState) : Effect where
  rip := 0x20001417
  writes :=
    [⟨(Operand.reg 4 : Operand 64), stackPtr s + 376⟩,
     ⟨(Operand.reg 3 : Operand 64), (Operand.mem (stackPtr s + 328) : Operand 64).read s⟩,
     ⟨(Operand.reg 12 : Operand 64), (Operand.mem (stackPtr s + 336) : Operand 64).read s⟩,
     ⟨(Operand.reg 13 : Operand 64), (Operand.mem (stackPtr s + 344) : Operand 64).read s⟩,
     ⟨(Operand.reg 14 : Operand 64), (Operand.mem (stackPtr s + 352) : Operand 64).read s⟩,
     ⟨(Operand.reg 15 : Operand 64), (Operand.mem (stackPtr s + 360) : Operand 64).read s⟩,
     ⟨(Operand.reg 5 : Operand 64), (Operand.mem (stackPtr s + 368) : Operand 64).read s⟩]
  flags := some (.ofStatusFlags (addSpec (stackPtr s) 328).2)

local macro "epilogue_next " outside:term "," offset:term : tactic =>
  `(tactic| exact boundary_ne_program $outside (inProgram_of_textOffset $offset (by decide)))

local macro "epilogue_pop_mid " outside:term "," offset:term "," site:term : tactic => `(tactic| (
  intro s t hp hh ho
  refine ⟨⟨hh.rip_of (by x86_norm), ?_⟩,
    Effect.Avoids.of_noMem (by simp [Component.Covers]) _, ?_⟩
  · have hsp : stackPtr t = stackPtr s + $offset := by
      have hs := (ho true).read_reg (n := 64) 4
      x86_norm at hs
      exact hs.symm
    rw [hsp]
    exact (hp.readable $offset (by decide)).of_holds hh
  · epilogue_next $outside, $site))

private def returnRows [Bindings] : List _root_.Crypto.BlockRow :=
  [_root_.Crypto.BlockRow.ofStep 0x20001406 (show StepEffect (σ := Ram) (fun s => s.RIP = 0x20001406)
    (codeRange 0x20001406 [0x48,0x81,0xc4,0x48,1,0,0]) (addR64Imm32Effect 0x20001406 4 328) from
    add_r64_imm32_effect_step 0x20001406 0x48 0xc4 328 (by simp [RexWPrefix]) rfl rfl),
   _root_.Crypto.BlockRow.ofStep 0x2000140d (pop_r64_effect_step 0x2000140d 0x5b (by decide) (by decide)),
   _root_.Crypto.BlockRow.ofStep 0x2000140e (pop_r64_rex_effect_step 0x2000140e 0x41 0x5c (by simp [RexPrefix]) (by decide) (by decide)),
   _root_.Crypto.BlockRow.ofStep 0x20001410 (pop_r64_rex_effect_step 0x20001410 0x41 0x5d (by simp [RexPrefix]) (by decide) (by decide)),
   _root_.Crypto.BlockRow.ofStep 0x20001412 (pop_r64_rex_effect_step 0x20001412 0x41 0x5e (by simp [RexPrefix]) (by decide) (by decide)),
   _root_.Crypto.BlockRow.ofStep 0x20001414 (pop_r64_rex_effect_step 0x20001414 0x41 0x5f (by simp [RexPrefix]) (by decide) (by decide)),
   _root_.Crypto.BlockRow.ofStep 0x20001416 (pop_r64_effect_step 0x20001416 0x5d (by decide) (by decide))]

private theorem returnPrefix [Bindings] (boundary : ReturnBoundary)
    (outside : ¬ InProgram boundary.rip) (decode : RamState → Option (List Write))
    (registered : _root_.Crypto.BlockRow.Checked decode returnRows) :
    _root_.Crypto.TracedBlock decode boundary ReturnPre (codeRange 0x20001406 returnBytes) returnPrefixEffect 7 := by
  trace_advance_begin (show StepEffect (σ := Ram) (fun s => s.RIP = 0x20001406)
    (codeRange 0x20001406 [0x48,0x81,0xc4,0x48,1,0,0]) (addR64Imm32Effect 0x20001406 4 328) from
    add_r64_imm32_effect_step 0x20001406 0x48 0xc4 328 (by simp [RexWPrefix]) rfl rfl) using
    (registered _ (List.getElem_mem (l := returnRows) (n := 0) (by exact of_decide_eq_true rfl)))
  case next => intro s hp; epilogue_next outside, 0x140d
  trace_advance_then (pop_r64_effect_step 0x2000140d 0x5b (by decide) (by decide)) using
    (registered _ (List.getElem_mem (l := returnRows) (n := 1) (by exact of_decide_eq_true rfl)))
  case sub => exact codeRange_slice_subset 0x20001406 returnBytes 7 1
  case mid => epilogue_pop_mid outside, 328, 0x140e
  trace_advance_then (pop_r64_rex_effect_step 0x2000140e 0x41 0x5c (by simp [RexPrefix]) (by decide) (by decide)) using
    (registered _ (List.getElem_mem (l := returnRows) (n := 2) (by exact of_decide_eq_true rfl)))
  case sub => exact codeRange_slice_subset 0x20001406 returnBytes 8 2
  case mid => epilogue_pop_mid outside, 336, 0x1410
  trace_advance_then (pop_r64_rex_effect_step 0x20001410 0x41 0x5d (by simp [RexPrefix]) (by decide) (by decide)) using
    (registered _ (List.getElem_mem (l := returnRows) (n := 3) (by exact of_decide_eq_true rfl)))
  case sub => exact codeRange_slice_subset 0x20001406 returnBytes 10 2
  case mid => epilogue_pop_mid outside, 344, 0x1412
  trace_advance_then (pop_r64_rex_effect_step 0x20001412 0x41 0x5e (by simp [RexPrefix]) (by decide) (by decide)) using
    (registered _ (List.getElem_mem (l := returnRows) (n := 4) (by exact of_decide_eq_true rfl)))
  case sub => exact codeRange_slice_subset 0x20001406 returnBytes 12 2
  case mid => epilogue_pop_mid outside, 352, 0x1414
  trace_advance_then (pop_r64_rex_effect_step 0x20001414 0x41 0x5f (by simp [RexPrefix]) (by decide) (by decide)) using
    (registered _ (List.getElem_mem (l := returnRows) (n := 5) (by exact of_decide_eq_true rfl)))
  case sub => exact codeRange_slice_subset 0x20001406 returnBytes 14 2
  case mid => epilogue_pop_mid outside, 360, 0x1416
  trace_advance_then (pop_r64_effect_step 0x20001416 0x5d (by decide) (by decide)) using
    (registered _ (List.getElem_mem (l := returnRows) (n := 6) (by exact of_decide_eq_true rfl)))
  case sub => exact codeRange_slice_subset 0x20001406 returnBytes 16 1
  case mid => epilogue_pop_mid outside, 368, 0x1417
  trace_advance_finish [returnPrefixEffect, stackPtr, rspOf, Operand.read_reg64, BitVec.setWidth_setWidth]

theorem finishReturnObserved [bindings : Bindings] {initial s : RamState}
    (stack : Stack.Valid initial hkdfSha256ExpandMinStackBytes)
    (ret : ValidReturnAddress initial) (regs : SavedRegisters initial s)
    (rsp : stackPtr s = stackPtr initial - 376) (rip : s.RIP = 0x20001406)
    (machine : SupportedMachine bindings s) (loaded : ProgramLoaded s)
    (direction : DirectionFlagUnset s)
    (allocated : ∀ a : BitVec 64, (initial.external[a]?).isSome → (s.external[a]?).isSome) :
    ∃ u t, Advances (returnBoundary initial) 7 s u ∧ u.RIP = 0x20001417 ∧
      stackPtr u = stackPtr initial ∧ (stackTop u).toNat < 2^32 ∧ Returns (returnBoundary initial) 1 u t ∧
      SupportedMachine bindings t ∧ CalleeSavedRegistersUnchanged initial t ∧
      DirectionFlagUnset t ∧ t.external = s.external ∧
      t.regValue .rax = s.regValue .rax := by
  obtain ⟨address, word, low, outside⟩ := ret
  have addressEq : (returnBoundary initial).rip = address := by
    have loadedWord := word.2
    change X86.Machine.loadBytes _ (BitVec.ofNat 64 (stackPtr initial).toNat) 8 = _ at loadedWord
    simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq] at loadedWord
    exact Hkdf.Proofs.Common.Memory.memLoad_of_loadBytes64 loadedWord
  have stackAddr (offset : BitVec 64) (bound : offset.toNat ≤ 376) :
      stackPtr s + offset = stackPtr initial - BitVec.ofNat 64 (376 - offset.toNat) := by
    have hsub : BitVec.ofNat 64 (376 - offset.toNat) = 376 - offset := by
      rw [← BitVec.ofNat_sub_ofNat_of_le 376 offset.toNat (by omega) bound, BitVec.ofNat_toNat]
      rfl
    rw [rsp, hsub, BitVec.sub_eq_add_neg (376 : BitVec 64) offset, ← BitVec.sub_sub, BitVec.sub_neg]
  have readable (offset : BitVec 64) (bound : offset.toNat ≤ 376) :
      MemReadable s (stackPtr s + offset) 8 := by
    rw [stackAddr offset bound]
    exact Hkdf.Proofs.Common.CallFrame.stack_readable stack allocated
      (show 376 - offset.toNat ≤ 2648 by omega) (by omega)
  have code : CodeIn (codeRange 0x20001406 returnBytes) s :=
    programText_slice (programLoaded_codeIn loaded) 0x1406 returnBytes
      (by decide +kernel) (by decide +kernel)
  obtain ⟨u, run, ready, code', prefixEffect, _⟩ :=
    returnPrefix (returnBoundary initial) (by rw [addressEq]; exact outside) _ (_root_.Crypto.BlockRow.ignore _).checked s
      (supportedMachine_readyToStep machine) code ⟨rip, readable⟩
  have mem : u.external = s.external :=
    prefixEffect.agrees.external (by simp [returnPrefixEffect, Effect.components, Component.Covers])
  have prefixRsp : stackPtr u = stackPtr s + 376 := prefixEffect.writes.1
  have sp : stackPtr u = stackPtr initial := by
    rw [prefixRsp, rsp, BitVec.sub_add_cancel]
  have top : stackTop u = (returnBoundary initial).rip := by
    change memLoad u.external (stackPtr u) 64 = _
    rw [sp, mem]
    exact regs.ret
  have retCode : CodeIn (codeRange 0x20001417 [0xc3]) u :=
    code'.mono (codeRange_slice_subset 0x20001406 returnBytes 17 1)
  have retPre : RetPre 0x20001417 u := by
    refine ⟨⟨prefixEffect.rip, ?_⟩, ?_⟩
    · rw [prefixRsp]
      exact (readable 376 (by decide)).of_external_eq mem
    · rw [top, addressEq]
      exact low
  obtain ⟨t, step, ready', effect⟩ := ret_effect_step 0x20001417 u ready retCode retPre
  have returned : Returns (returnBoundary initial) 1 u t := by
    apply Returns.of_step step (effect.rip.trans top)
    have hsp : stackPtr t = stackPtr u + 8 := effect.writes
    exact hsp.trans (congrArg (· + 8) sp)
  have agrees := prefixEffect.agrees.trans effect.agrees
  refine ⟨u, t, run, prefixEffect.rip, sp, by rwa [top,addressEq], returned,
    supportedMachine_of_ready_agrees machine ready' agrees, ?_,
    agrees.directionFlagClear (by rw [retEffect_components]; simp [returnPrefixEffect, Effect.components]) direction,
    (effect.agrees.external (by simp [Component.Covers])).trans mem, ?_⟩
  · have restore (r : BitVec 5) (offset : BitVec 64) (other : r ≠ 4)
        (bound : offset.toNat ≤ 376)
        (value : (Operand.reg r : Operand 64).read u =
          (Operand.mem (stackPtr s + offset) : Operand 64).read s) :
        (Operand.reg r : Operand 64).read t =
          memLoad s.external (stackPtr initial - BitVec.ofNat 64 (376 - offset.toNat)) 64 := by
      rw [effect.agrees.read (by simpa using other), value]
      change memLoad s.external (stackPtr s + offset) 64 = _
      rw [stackAddr offset bound]
    intro reg hreg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hreg
    rcases hreg with rfl | rfl | rfl | rfl | rfl | rfl
    · exact (restore 3 328 (by decide) (by decide) prefixEffect.writes.2.1).trans regs.rbx
    · exact (restore 5 368 (by decide) (by decide) prefixEffect.writes.2.2.2.2.2.2).trans regs.rbp
    · exact (restore 12 336 (by decide) (by decide) prefixEffect.writes.2.2.1).trans regs.r12
    · exact (restore 13 344 (by decide) (by decide) prefixEffect.writes.2.2.2.1).trans regs.r13
    · exact (restore 14 352 (by decide) (by decide) prefixEffect.writes.2.2.2.2.1).trans regs.r14
    · exact (restore 15 360 (by decide) (by decide) prefixEffect.writes.2.2.2.2.2.1).trans regs.r15
  · exact agrees.read (n := 64) (r := 0)
      (by rw [retEffect_components]; simp [returnPrefixEffect, Effect.components])


theorem finishReturn [bindings : Bindings] {initial s : RamState}
    (stack : Stack.Valid initial hkdfSha256ExpandMinStackBytes)
    (ret : ValidReturnAddress initial) (regs : SavedRegisters initial s)
    (rsp : stackPtr s = stackPtr initial - 376) (rip : s.RIP = 0x20001406)
    (machine : SupportedMachine bindings s) (loaded : ProgramLoaded s)
    (direction : DirectionFlagUnset s)
    (allocated : ∀ a : BitVec 64, (initial.external[a]?).isSome → (s.external[a]?).isSome) :
    ∃ fuel t, Returns (returnBoundary initial) fuel s t ∧
      SupportedMachine bindings t ∧ CalleeSavedRegistersUnchanged initial t ∧
      DirectionFlagUnset t ∧ t.external = s.external ∧
      t.regValue .rax = s.regValue .rax := by
  obtain ⟨u,t,run,_,_,_,returned,post⟩ := finishReturnObserved stack ret regs rsp rip machine loaded direction allocated
  exact ⟨8,t,run.returns returned,post⟩

end Hkdf.Proofs.ExpandFromPrk
