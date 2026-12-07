import Hkdf.Proofs.ExpandFromPrk.BodyFrame
import Hkdf.Proofs.ExpandFromPrk.EnterKey
import Hkdf.Proofs.Common.CallFrame.Slots

namespace Hkdf.Proofs.ExpandFromPrk

open Hkdf.Spec.Program Hkdf.Proofs.Program Hkdf.Proofs.Common
open Hkdf.Proofs.Common.Machine Hkdf.Proofs.Common.CallFrame Hkdf.Proofs.Common.StackSlots
open Prelude X86 X86.Machine X86.UserProcess X86Proofs

/-- The wrapper reserves R12 and R15 for the table and its count. It keeps
the output pointer and length in the two slots immediately below the HMAC staging area. -/
structure Arguments (initial s : RamState) : Prop extends SavedRegisters initial s where
  table : s.regValue .r12 = initial.regValue .rdx
  count : s.regValue .r15 = initial.regValue .rcx
  output : memLoad s.external (slot initial 288) 64 = initial.regValue .r8
  length : memLoad s.external (slot initial 280) 64 = initial.regValue .r9

def Protects (initial : RamState) {n : Nat} (writes : Vector MemoryRegion n) : Prop :=
  ∀ r ∈ writes, (slotRegion initial 48 56).Disjoint r ∧ (slotRegion initial 288 16).Disjoint r

theorem saved_of_separate {initial s t : RamState} {n : Nat} {writes : Vector MemoryRegion n}
    (stack : Stack.Valid initial 2648) (saved : SavedRegisters initial s)
    (frame : MemoryWriteFrame s t writes) (apart : ∀ r ∈ writes, (slotRegion initial 48 56).Disjoint r) :
    SavedRegisters initial t := by
  apply saved.of_frame stack frame
  intro a lo hi r hr
  apply apart r hr a
  change (slot initial 48).toNat ≤ a ∧ a < (slot initial 48).toNat + 56
  rw [stack_sub_toNat stack (show 48 ≤ 2648 by decide)]
  have bounds := (stack_bounds stack).1
  omega

theorem Arguments.of_frame {initial s t : RamState} {n : Nat} {writes : Vector MemoryRegion n}
    (args : Arguments initial s) (stack : Stack.Valid initial 2648)
    (frame : MemoryWriteFrame s t writes) (kept : Protects initial writes)
    (table : t.regValue .r12 = s.regValue .r12) (count : t.regValue .r15 = s.regValue .r15) :
    Arguments initial t := by
  have bytes := slot_agrees stack frame (offset := 288) (size := 16) (by decide) (by decide)
    (fun r hr => (kept r hr).2)
  have address := slot_add initial (offset := 288) (delta := 8) (by decide)
  have lo := agrees_memLoad_offset (width := 64) (offset := 0) bytes (by decide)
  have hi := agrees_memLoad_offset (width := 64) (offset := 8) bytes (by decide)
  refine ⟨saved_of_separate stack args.toSavedRegisters frame (fun r hr => (kept r hr).1),
    table.trans args.table, count.trans args.count, ?_, ?_⟩
  · exact (by simpa using lo : memLoad t.external (slot initial 288) 64 = _).trans args.output
  · rw [address] at hi
    exact hi.trans args.length

theorem Arguments.of_abi {initial s t : RamState} {n : Nat} {writes : Vector MemoryRegion n}
    (args : Arguments initial s) (stack : Stack.Valid initial 2648)
    (frame : MemoryWriteFrame s t writes) (kept : Protects initial writes)
    (abi : PreservesABI s t) : Arguments initial t :=
  args.of_frame stack frame kept (abi.1 .r12 (by simp)) (abi.1 .r15 (by simp))

/-- Place a memory operand in the corresponding contiguous region of the wrapper stack. -/
theorem slot_contains_cover {initial : RamState} {offset size : Nat} {a : BitVec 64}
    (stack : Stack.Valid initial 2648) (lo : offset ≤ 2648) (hi : size ≤ offset + 8)
    (cover : (Component.mem (slot initial offset) size).Covers a) :
    (slotRegion initial offset size).Contains a.toNat := by
  obtain ⟨j,hj,rfl⟩ := cover
  have bound := slotBound stack lo hi
  change (slot initial offset).toNat ≤ _ ∧ _ < (slot initial offset).toNat + size
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  omega

theorem prepareArguments {initial s u : RamState}
    (stack : Stack.Valid initial 2648) (args : DispatchArgs initial s) (saved : SavedRegisters initial s)
    (sp : stackPtr s = slot initial 376) (effect : (prepareEffect s).Holds s u) :
    Arguments initial u := by
  have word88 : rspOf s + 88 = slot initial 288 := by
    change stackPtr s + _ = _
    rw [sp]
    exact slot_add initial (offset := 376) (delta := 88) (by decide)
  have word96 : rspOf s + 96 = slot initial 280 := by
    change stackPtr s + _ = _
    rw [sp]
    exact slot_add initial (offset := 376) (delta := 96) (by decide)
  have frame : MemoryWriteFrame s u #v[slotRegion initial 288 8, slotRegion initial 280 8] := by
    apply effect.agrees.memoryWriteFrame
    intro c hc a ha
    simp [prepareEffect,Effect.components,Write.component,Operand.component] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals try exact ha.elim
    · exact ⟨_, by simp, slot_contains_cover stack (offset := 288) (size := 8)
        (by decide) (by decide) (word88 ▸ ha)⟩
    · exact ⟨_, by simp, slot_contains_cover stack (offset := 280) (size := 8)
        (by decide) (by decide) (word96 ▸ ha)⟩
  have savedU := saved_of_separate stack saved frame (by
    intro r hr
    rcases (show r = _ ∨ r = _ by simpa using hr) with rfl | rfl
    all_goals exact slotRegion_disjoint stack (by decide) (by decide) (.inl (by decide)))
  obtain ⟨count,_,out,len,_⟩ := effect.writes
  refine ⟨savedU, (effect.agrees.read (n := 64) (r := 12) (by simp [prepareEffect, Effect.components])).trans args.table,
    count.trans args.count, ?_, ?_⟩
  · change memLoad u.external (rspOf s + 88) 64 = _ at out
    exact word88 ▸ out.trans args.output
  · change memLoad u.external (rspOf s + 96) 64 = _ at len
    exact word96 ▸ len.trans args.outputLength

end Hkdf.Proofs.ExpandFromPrk
