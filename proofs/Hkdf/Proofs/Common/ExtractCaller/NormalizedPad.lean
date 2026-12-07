import Hkdf.Proofs.Common.Machine.Boundary
import Hkdf.Proofs.Common.CallFrame.Stack
import Hkdf.Proofs.Common.Pad.Interface
import Hkdf.Proofs.Key.State
import X86Proofs.Refine.Lemma.Store

set_option autoImplicit false

namespace Hkdf.Proofs.Common.ExtractCaller.Normalize

open Hkdf.Spec.Program Prelude X86 X86.Machine X86.UserProcess X86Proofs
open Hkdf.Proofs.Common.CallFrame

theorem to_pad_after_return [bindings : Bindings] {initial s u : RamState}
    {reserve inputBytes : Nat} {key : ByteArray}
    {v : Pad.Variant} {returnPC : BitVec 64}
    (stack : Stack.Valid initial reserve)
    (avoid : (Stack.region initial reserve).Avoids
      (fun a ↦ InProgram a ∨ Hkdf.Proofs.Program.InPageTables a))
    (running : Running initial (returnBoundary initial)
      #v[Stack.region initial reserve] s)
    (ctx : Key.Context s (returnBoundary initial) key)
    (result : Common.Machine.CalleeResult s u (returnBoundary initial) 64 720)
    (stored : (registerRegion s .rdi 64).HasBytes u.external (HMAC.keyBlock key))
    (layout : Hkdf.Proofs.Common.CallFrame.StackCallLayout reserve inputBytes 64 720)
    (rsp : stackPtr s = stackPtr initial - BitVec.ofNat 64 layout.stackOffset)
    (output : s.regValue .rdi = stackPtr initial - BitVec.ofNat 64 layout.outputOffset)
    (ret : returnBoundary s =
      ⟨returnPC, stackPtr initial - BitVec.ofNat 64 (layout.stackOffset - 8)⟩)
    (first : (Pad.layout v).first = 3)
    (buffer : layout.stackOffset = layout.outputOffset + (Pad.layout v).bufferOffset + 8)
    (entry : ∀ u, Running initial (returnBoundary initial)
        #v[Stack.region initial reserve] u → u.RIP = returnPC →
      ∃ t, Advances (returnBoundary initial) 2 u t ∧ ReadyToStep t ∧
        t.RIP = v.entry ∧ t.regValue .rax = 3 ∧
        AgreesExcept [.reg 0, .rip] u t ∧ t.external = u.external) :
    ∃ t, Advances (returnBoundary initial) 2 u t ∧ ReadyToStep t ∧
      Running initial (returnBoundary initial)
        #v[Stack.region initial reserve] t ∧
      t.regValue .rsp = stackPtr initial - BitVec.ofNat 64 (layout.stackOffset - 8) ∧
      Pad.Pre v (returnBoundary initial) t
        (stackPtr initial - BitVec.ofNat 64 layout.outputOffset)
        (HMAC.keyBlock key) ∧
      MemoryWriteFrame s t #v[registerRegion s .rdi 64, Stack.region s 720] ∧
      Hkdf.Proofs.Program.PreservesABI s t := by
  have current : Running initial (returnBoundary initial)
      #v[Stack.region initial reserve] u :=
    running.of_callee result (by
      intro region member a contains
      exact ⟨Stack.region initial reserve, by simp,
        stack_layout_within stack layout rsp output region member a contains⟩)
  have ripU : u.RIP = returnPC := by
    rw [result.rip, ret]
  have rspU : u.regValue .rsp =
      stackPtr initial - BitVec.ofNat 64 (layout.stackOffset - 8) := by
    rw [result.rsp, ret]
  obtain ⟨t, run, ready, ripT, index, frame, memory⟩ := entry u current ripU
  have final : Running initial (returnBoundary initial)
      #v[Stack.region initial reserve] t :=
    current.of_agrees run ready frame (by
      intro c hc a ha
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl <;> exact ha.elim) (by
      intro region member a contains inside
      have equal : region = Stack.region initial reserve := by simpa using member
      subst region
      exact avoid a contains (.inl inside)) (by simp)
  have rspT : t.regValue .rsp =
      stackPtr initial - BitVec.ofNat 64 (layout.stackOffset - 8) :=
    (frame.read (n := 64) (r := 4) (by simp)).trans rspU
  have writable := Common.Machine.stack_writable stack
    (used := layout.outputOffset) (by
      have := layout.outputAbove
      have := layout.capacity
      omega) avoid
  have bufferWritable : Refine.Writable Extracted.programImage initial.external
      (stackPtr initial - BitVec.ofNat 64 layout.outputOffset) 64 :=
    writable.sub (Nat.le_refl _) (by have := layout.outputEnd; omega)
  have bytes : (⟨(stackPtr initial - BitVec.ofNat 64 layout.outputOffset).toNat, 64⟩ :
      MemoryRegion).HasBytes t.external (HMAC.keyBlock key) := by
    rw [memory]
    simpa only [registerRegion, output] using stored
  have relation : layout.outputOffset + (Pad.layout v).bufferOffset =
      layout.stackOffset - 8 := by omega
  have pre : Pad.Pre v (returnBoundary initial) t
      (stackPtr initial - BitVec.ofNat 64 layout.outputOffset)
      (HMAC.keyBlock key) := {
    machine := final.machine
    loaded := final.loaded
    directionFlag := final.directionFlag
    outside := ctx.outerBoundary
    rip := ripT
    index := by rw [first]; exact index
    base := by
      rw [rspT, ← relation, BitVec.ofNat_add]
      bv_omega
    bytes := bytes
    writable := ⟨⟨bufferWritable.readable.low,
      fun i hi ↦ final.allocated _ (bufferWritable.readable.present i hi)⟩,
      bufferWritable.tables, bufferWritable.notCode⟩
  }
  have abi : Hkdf.Proofs.Program.PreservesABI u t :=
    Hkdf.Proofs.Common.Machine.preservesABI_of_agrees frame current.directionFlag (by
      intro register member
      simp only [List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals first
        | exact frame.read (n := 64) (r := 3) (by simp)
        | exact frame.read (n := 64) (r := 5) (by simp)
        | exact frame.read (n := 64) (r := 12) (by simp)
        | exact frame.read (n := 64) (r := 13) (by simp)
        | exact frame.read (n := 64) (r := 14) (by simp)
        | exact frame.read (n := 64) (r := 15) (by simp)) (by simp) (by simp) (by simp)
  refine ⟨t, run, ready, final, rspT, pre, ?_,
    Common.Machine.preservesABI_trans result.abi abi⟩
  intro address outside
  rw [memory]
  exact result.frame address outside

theorem to_pad_of_normalized [bindings : Bindings] {initial s : RamState}
    {reserve inputBytes : Nat} {key : ByteArray}
    {v : Pad.Variant} {returnPC : BitVec 64}
    (stack : Stack.Valid initial reserve)
    (avoid : (Stack.region initial reserve).Avoids
      (fun a ↦ InProgram a ∨ Hkdf.Proofs.Program.InPageTables a))
    (running : Running initial (returnBoundary initial)
      #v[Stack.region initial reserve] s)
    (ctx : Key.Context s (returnBoundary initial) key)
    (normalized : ∃ u, Common.Machine.CalleeResult s u (returnBoundary initial) 64 720 ∧
      (registerRegion s .rdi 64).HasBytes u.external (HMAC.keyBlock key))
    (layout : Hkdf.Proofs.Common.CallFrame.StackCallLayout reserve inputBytes 64 720)
    (rsp : stackPtr s = stackPtr initial - BitVec.ofNat 64 layout.stackOffset)
    (output : s.regValue .rdi = stackPtr initial - BitVec.ofNat 64 layout.outputOffset)
    (ret : returnBoundary s =
      ⟨returnPC, stackPtr initial - BitVec.ofNat 64 (layout.stackOffset - 8)⟩)
    (first : (Pad.layout v).first = 3)
    (buffer : layout.stackOffset = layout.outputOffset + (Pad.layout v).bufferOffset + 8)
    (entry : ∀ u, Running initial (returnBoundary initial)
        #v[Stack.region initial reserve] u → u.RIP = returnPC →
      ∃ t, Advances (returnBoundary initial) 2 u t ∧ ReadyToStep t ∧
        t.RIP = v.entry ∧ t.regValue .rax = 3 ∧
        AgreesExcept [.reg 0, .rip] u t ∧ t.external = u.external) :
    ∃ fuel t, Advances (returnBoundary initial) fuel initial t ∧ ReadyToStep t ∧
      Running initial (returnBoundary initial)
        #v[Stack.region initial reserve] t ∧
      t.regValue .rsp = stackPtr initial - BitVec.ofNat 64 (layout.stackOffset - 8) ∧
      Pad.Pre v (returnBoundary initial) t
        (stackPtr initial - BitVec.ofNat 64 layout.outputOffset)
        (HMAC.keyBlock key) ∧
      MemoryWriteFrame s t #v[registerRegion s .rdi 64, Stack.region s 720] ∧
      Hkdf.Proofs.Program.PreservesABI s t := by
  obtain ⟨u, result, stored⟩ := normalized
  obtain ⟨t, _, ready, runningT, sp, pre, frame, abi⟩ :=
    to_pad_after_return stack avoid running ctx result stored layout rsp output ret first buffer entry
  obtain ⟨fuel, execution⟩ := runningT.execution
  exact ⟨fuel, t, execution, ready, runningT, sp, pre, frame, abi⟩

end Hkdf.Proofs.Common.ExtractCaller.Normalize
