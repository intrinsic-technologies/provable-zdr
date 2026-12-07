import P256.Proofs.SecretKeyWrapper.Epilogue.State
import P256.Proofs.Common.Instructions.CrossPageStore

set_option autoImplicit false

namespace P256.Proofs.SecretKeyWrapper.Epilogue.Success

open P256.Spec P256.Spec.Program P256.Spec.Program.Routines P256.Proofs.Program
open Prelude X86 X86.Machine X86.UserProcess X86Proofs
open P256.Proofs.Common.Instructions

structure Pre (initial : RamState) : Prop where
  stack : Stack.Valid initial 560
  outputBounded : (registerRegion initial .rcx 40).Bounded
  outputAllocated : (registerRegion initial .rcx 40).Allocated initial.external
  separated : (registerRegion initial .rcx 40).Disjoint (Stack.region initial 560)
  avoids : ∀ r ∈ [registerRegion initial .rcx 40, Stack.region initial 560],
    r.Avoids (fun a => InProgram a ∨ InPageTables a)
  outside : ¬ InProgram (returnBoundary initial).rip
  capacity : 40 ≤ (initial.regValue .r8).toNat

def workRegion (initial : RamState) : MemoryRegion := ⟨(stackPtr initial).toNat - 216, 168⟩

theorem stack_address {initial t : RamState} (rsp : stackPtr t = stackPtr initial - 216)
    {off : Nat} (ho : off ≤ 216) :
    stackPtr t + BitVec.ofNat 64 off = stackPtr initial - BitVec.ofNat 64 (216-off) := by
  rw [← BitVec.ofNat_sub_ofNat_of_le 216 off (by omega) ho, rsp]
  simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg, BitVec.add_assoc]
  rfl

theorem stack_contains {initial : RamState} (pre : Pre initial) {off len : Nat} {a : BitVec 64}
    (ho : off ≤ 560) (hl : len ≤ off + 8)
    (ha : (Component.mem (stackPtr initial - BitVec.ofNat 64 off) len).Covers a) :
    (Stack.region initial 560).Contains a.toNat := by
  obtain ⟨i, hi, rfl⟩ := ha
  apply memoryRegion_contains_add pre.stack.1 (len := len) _ _ hi
  · rw [stack_sub_toNat pre.stack ho]
    change (stackPtr initial).toNat - 560 ≤ (stackPtr initial).toNat - off
    omega
  · rw [stack_region_end, stack_sub_toNat pre.stack ho]
    have := stack_bounds pre.stack
    omega

theorem work_contains {initial : RamState} (pre : Pre initial) {off len : Nat} {a : BitVec 64}
    (ho : off ≤ 216) (hl : len + 48 ≤ off)
    (ha : (Component.mem (stackPtr initial - BitVec.ofNat 64 off) len).Covers a) :
    (workRegion initial).Contains a.toNat := by
  obtain ⟨i, hi, rfl⟩ := ha
  have hn := stack_bounds pre.stack
  have he := stack_sub_toNat pre.stack (offset := off) (by omega)
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2^64),
    Nat.mod_eq_of_lt (by rw [he]; omega), he]
  change (stackPtr initial).toNat - 216 ≤ _ ∧ _ < (stackPtr initial).toNat - 216 + 168
  constructor <;> omega

theorem work_stack {initial : RamState} (pre : Pre initial) {a : Nat}
    (h : (workRegion initial).Contains a) : (Stack.region initial 560).Contains a := by
  have hn := stack_bounds pre.stack
  change (stackPtr initial).toNat - 216 ≤ a ∧ a < (stackPtr initial).toNat - 216 + 168 at h
  change (stackPtr initial).toNat - 560 ≤ a ∧ a < (Stack.region initial 560).start + (Stack.region initial 560).size
  rw [stack_region_end]
  constructor <;> omega

theorem frame_read_saved {initial t u : RamState} (pre : Pre initial)
    (frame : MemoryWriteFrame t u #v[registerRegion initial .rcx 40, workRegion initial])
    {off : Nat} (ho : off ≤ 48) :
    memLoad u.external (stackPtr initial - BitVec.ofNat 64 off) 64 =
      memLoad t.external (stackPtr initial - BitVec.ofNat 64 off) 64 := by
  apply memLoad_congr
  intro i hi
  change (u.external[stackPtr initial - BitVec.ofNat 64 off + BitVec.ofNat 64 i]?).getD 0 = _
  rw [frame _]
  · rfl
  intro r hr ha
  have hr' : r = registerRegion initial .rcx 40 ∨ r = workRegion initial := by simpa using hr
  rcases hr' with rfl | rfl
  · exact pre.separated _ ha (stack_contains pre (by omega) (by omega) ⟨i, hi, rfl⟩)
  · have hn := stack_bounds pre.stack
    have he := stack_sub_toNat pre.stack (offset := off) (by omega)
    change (stackPtr initial).toNat - 216 ≤ _ ∧ _ < (stackPtr initial).toNat - 216 + 168 at ha
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2^64),
      Nat.mod_eq_of_lt (by rw [he]; omega), he] at ha
    omega

theorem after [Bindings] {initial t u : RamState} {cs : List Component}
    (pre : Pre initial) (state : State initial t) (ready : ReadyToStep u)
    (agrees : AgreesExcept cs t u)
    (writes : WritesWithin cs #v[registerRegion initial .rcx 40, workRegion initial])
    (registers : ∀ r ∈ [4,3,14], Component.reg r ∉ cs)
    (df : Component.df ∉ cs) : State initial u := by
  have frame := agrees.memoryWriteFrame writes
  refine ⟨bindingsSupported_of_ready_agrees state.bindingsSupported ready agrees,
    supportedMachine_of_ready_agrees state.machine ready agrees, ?_,
    agrees.directionFlagClear df state.directionFlag,
    (agrees.read (n := 64) (registers 4 (by simp))).trans state.rsp,
    (agrees.read (n := 64) (registers 3 (by simp))).trans state.output,
    (agrees.read (n := 64) (registers 14 (by simp))).trans state.capacity,
    ?_, ?_, fun a ha => agrees.grow a (state.allocated a ha)⟩
  · intro a b hf
    rw [frame a]
    · exact state.loaded a b hf
    · intro r hr ha
      have hr' : r = registerRegion initial .rcx 40 ∨ r = workRegion initial := by simpa using hr
      rcases hr' with rfl | rfl
      · exact pre.avoids _ (by simp) a ha (.inl ⟨b,hf⟩)
      · exact pre.avoids _ (by simp) a (work_stack pre ha) (.inl ⟨b,hf⟩)
  · intro entry he
    apply (frame_read_saved pre frame (off := entry.2) ?_).trans (state.saved entry he)
    simp only [savedRegisters, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  · have h := frame_read_saved pre frame (off := 0) (by decide)
    simp only [BitVec.sub_zero] at h
    exact h.trans state.returnAddress

theorem output_writable [Bindings] {initial t : RamState} (pre : Pre initial)
    (state : State initial t) : CrossPageStore.Writable t (initial.regValue .rcx) 40 := by
  have hr := readable_of_grow
    (memoryRegion_memReadable pre.outputBounded pre.outputAllocated (Nat.le_refl _) (Nat.le_refl _))
    state.allocated
  refine ⟨hr, tables_of_not_reserved (by decide) hr.low ?_⟩
  intro i hi hp
  exact pre.avoids _ (by simp) _
    (memoryRegion_contains_add pre.outputBounded (Nat.le_refl _) (Nat.le_refl _) hi) (.inr hp)

theorem output_code {initial : RamState} (pre : Pre initial) {offset len : Nat}
    (bound : offset + len ≤ 118431) : RangeApart (initial.regValue .rcx) 40
      (Extracted.textAddress + BitVec.ofNat 64 offset) len := by
  intro i hi j hj he
  apply pre.avoids _ (by simp) _
    (memoryRegion_contains_add pre.outputBounded (Nat.le_refl _) (Nat.le_refl _) hi)
  left
  rw [he, BitVec.add_assoc, ← BitVec.ofNat_add]
  exact inProgram_of_textOffset (offset + j) (by omega)

theorem stack_readable [Bindings] {initial t : RamState} (pre : Pre initial)
    (state : State initial t) {off len : Nat} (bound : off + len ≤ 168) :
    MemReadable t (stackPtr t + BitVec.ofNat 64 off) len := by
  rw [stack_address state.rsp (by omega)]
  exact readable_of_grow (stack_sub_readable pre.stack (by omega) (by omega)) state.allocated

theorem stack_writable [Bindings] {initial t : RamState} (pre : Pre initial)
    (state : State initial t) {off len : Nat} (bound : off + len ≤ 168) (positive : 0 < len) :
    CrossPageStore.Writable t (stackPtr t + BitVec.ofNat 64 off) len := by
  have hr := stack_readable pre state bound
  refine ⟨hr, tables_of_not_reserved positive hr.low ?_⟩
  intro i hi hp
  apply pre.avoids (Stack.region initial 560) (by simp) _ ?_ (.inr hp)
  rw [stack_address state.rsp (by omega)]
  exact stack_contains pre (by omega) (by omega) ⟨i,hi,rfl⟩

theorem stack_code [Bindings] {initial t : RamState} (pre : Pre initial)
    (state : State initial t) {off len offset codeLen : Nat} (bound : off + len ≤ 168)
    (codeBound : offset + codeLen ≤ 118431) :
    RangeApart (stackPtr t + BitVec.ofNat 64 off) len
      (Extracted.textAddress + BitVec.ofNat 64 offset) codeLen := by
  intro i hi j hj he
  apply pre.avoids (Stack.region initial 560) (by simp)
    (stackPtr t + BitVec.ofNat 64 off + BitVec.ofNat 64 i) ?_ (.inl ?_)
  · rw [stack_address state.rsp (by omega)]
    exact stack_contains pre (by omega) (by omega) ⟨i,hi,rfl⟩
  · rw [he, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact inProgram_of_textOffset (offset+j) (by omega)

theorem output_contains {initial : RamState} (pre : Pre initial) {off len : Nat} {a : BitVec 64}
    (bound : off + len ≤ 40)
    (ha : (Component.mem (initial.regValue .rcx + BitVec.ofNat 64 off) len).Covers a) :
    (registerRegion initial .rcx 40).Contains a.toNat := by
  obtain ⟨i, hi, rfl⟩ := ha
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact memoryRegion_contains_add pre.outputBounded (Nat.le_refl _) (Nat.le_refl _) (show off + i < 40 by omega)

theorem output_read_of_work_frame {initial t u : RamState} (pre : Pre initial)
    (frame : MemoryWriteFrame t u #v[workRegion initial]) {off : Nat} (bound : off + 8 ≤ 40) :
    memLoad u.external (initial.regValue .rcx + BitVec.ofNat 64 off) 64 =
      memLoad t.external (initial.regValue .rcx + BitVec.ofNat 64 off) 64 := by
  apply memLoad_congr
  intro i hi
  change (u.external[initial.regValue .rcx + BitVec.ofNat 64 off + BitVec.ofNat 64 i]?).getD 0 = _
  rw [frame _]
  · rfl
  · intro r hr ha
    have he : r = workRegion initial := by simpa using hr
    subst r
    exact pre.separated _ (output_contains pre bound ⟨i,hi,rfl⟩) (work_stack pre ha)

end P256.Proofs.SecretKeyWrapper.Epilogue.Success
