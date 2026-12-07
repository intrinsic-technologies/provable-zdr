import P256.Proofs.SecretKeyWrapper.Interface
import P256.Proofs.Program.CallPre
import P256.Proofs.Program.Code
import P256.Proofs.Program.ScalarFrame.Memory

set_option autoImplicit false

namespace P256.Proofs.SecretKeyWrapper

open P256.Spec P256.Spec.Program P256.Spec.Program.Routines P256.Proofs.Program
open Prelude X86 X86.Machine X86.UserProcess X86Proofs

variable [bindings : Bindings] {initial s t : RamState} {input : ByteArray}

def inlineWorkRegion (initial : RamState) : MemoryRegion :=
  ⟨(stackPtr initial).toNat - 560, 512⟩

theorem inline_stack_address (state : InlineState initial s) {offset : Nat}
    (ho : offset ≤ 216) :
    stackPtr s + BitVec.ofNat 64 offset = stackPtr initial - BitVec.ofNat 64 (216-offset) :=
  ScalarFrame.scalar_stack_address state.rsp (by decide) ho

omit bindings in
theorem inline_work_contains (hs : Stack.Valid initial 560) {offset len : Nat}
    (ho : offset ≤ 560) (hl : len + 48 ≤ offset) {a : BitVec 64}
    (hc : (Component.mem (stackPtr initial-BitVec.ofNat 64 offset) len).Covers a) :
    (inlineWorkRegion initial).Contains a.toNat := by
  obtain ⟨i, hi, rfl⟩ := hc
  have bounds := stack_bounds hs
  have hn : (stackPtr initial-BitVec.ofNat 64 offset+BitVec.ofNat 64 i).toNat =
      (stackPtr initial).toNat-offset+i := by
    rw [BitVec.toNat_add,BitVec.toNat_ofNat,stack_sub_toNat hs ho]
    omega
  change (stackPtr initial).toNat-560 ≤ _ ∧ _ < (stackPtr initial).toNat-560+512
  rw [hn]
  constructor <;> omega

omit bindings in
theorem inline_work_frame (hs : Stack.Valid initial 560)
    (frame : MemoryWriteFrame s t #v[inlineWorkRegion initial]) :
    MemoryWriteFrame s t (wrapperRegions secretKeyFromBytes initial) := by
  intro a ha
  apply frame a
  intro region hr hc
  have er : region = inlineWorkRegion initial := by simpa using hr
  subst region
  apply ha (callStack secretKeyFromBytes initial) (by simp [wrapperRegions])
  have bounds := stack_bounds hs
  change (stackPtr initial).toNat-560 ≤ a.toNat ∧
    a.toNat < (stackPtr initial).toNat-560+
      ((stackPtr initial).toNat+16-((stackPtr initial).toNat-560))
  change (stackPtr initial).toNat-560 ≤ a.toNat ∧
    a.toNat < (stackPtr initial).toNat-560+512 at hc
  constructor <;> omega

omit bindings in
theorem inline_work_read (hs : Stack.Valid initial 560)
    (frame : MemoryWriteFrame s t #v[inlineWorkRegion initial])
    {off : Nat} (ho : off ≤ 48) :
    memLoad t.external (stackPtr initial-BitVec.ofNat 64 off) 64 =
      memLoad s.external (stackPtr initial-BitVec.ofNat 64 off) 64 := by
  apply memLoad_congr
  intro i hi
  have bounds := stack_bounds hs
  have hn : (stackPtr initial-BitVec.ofNat 64 off+BitVec.ofNat 64 i).toNat =
      (stackPtr initial).toNat-off+i := by
    rw [BitVec.toNat_add,BitVec.toNat_ofNat,stack_sub_toNat hs (by omega)]
    omega
  change (t.external[stackPtr initial-BitVec.ofNat 64 off+BitVec.ofNat 64 i]?).getD 0 = _
  rw [frame _ (by
    intro region hr hc
    have er : region = inlineWorkRegion initial := by simpa using hr
    subst region
    change (stackPtr initial).toNat-560 ≤ _ ∧ _ < (stackPtr initial).toNat-560+512 at hc
    rw [hn] at hc
    omega)]
  rfl

theorem InlineState.after_effect {cs : List Component}
    (hcall : ValidCall secretKeyFromBytes initial [input])
    (state : InlineState initial s) (ready : ReadyToStep t) (agrees : AgreesExcept cs s t)
    (writes : WritesWithin cs #v[inlineWorkRegion initial])
    (registers : ∀ r ∈ ([4,3,14] : List (Fin 16)), Component.reg r ∉ cs)
    (df : Component.df ∉ cs := by component_not_mem) : InlineState initial t := by
  obtain ⟨slices, call⟩ := hcall
  have memory := agrees.memoryWriteFrame writes
  have total := memoryWriteFrame_trans state.frame (inline_work_frame call.stackAvailable.1 memory)
  refine ⟨bindingsSupported_of_ready_agrees state.bindingsSupported ready agrees,
    supportedMachine_of_ready_agrees state.machine ready agrees,
    wrapper_frame_loaded call call.programLoaded total,
    agrees.directionFlagClear df state.directionFlag,
    (agrees.read (n:=64) (registers 4 (by simp))).trans state.rsp,
    (agrees.read (n:=64) (registers 3 (by simp))).trans state.output,
    (agrees.read (n:=64) (registers 14 (by simp))).trans state.capacity,
    ?_, ?_, fun a ha => agrees.grow a (state.allocated a ha), total⟩
  · intro entry he
    have bound : entry.2 ≤ 48 := by
      simp only [savedRegisters,List.mem_cons,List.not_mem_nil,or_false] at he
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    exact (inline_work_read call.stackAvailable.1 memory bound).trans (state.saved entry he)
  · have h := inline_work_read call.stackAvailable.1 memory (off:=0) (by decide)
    simp only [BitVec.sub_zero] at h
    exact h.trans state.returnAddress

theorem inline_stack_readable (hcall : ValidCall secretKeyFromBytes initial [input])
    (state : InlineState initial s) {off len : Nat} (ho : off+len ≤ 216) :
    MemReadable s (stackPtr s+BitVec.ofNat 64 off) len := by
  obtain ⟨slices,call⟩ := hcall
  rw [inline_stack_address state (by omega)]
  exact readable_of_grow (stack_sub_readable call.stackAvailable.1 (by change 216-off ≤ 560; omega) (by omega)) state.allocated

theorem inline_stack_writable (hcall : ValidCall secretKeyFromBytes initial [input])
    (state : InlineState initial s) {off len : Nat} (ho : off+len ≤ 216) (positive : 0<len) :
    Common.Instructions.CrossPageStore.Writable s (stackPtr s+BitVec.ofNat 64 off) len := by
  have readable := inline_stack_readable hcall state ho
  obtain ⟨slices,call⟩ := hcall
  refine ⟨readable, ?_⟩
  apply tables_of_not_reserved positive readable.low
  intro i hi hp
  apply (call.separation.2 (callStack secretKeyFromBytes initial) (by simp)).2
    (stackPtr s+BitVec.ofNat 64 off+BitVec.ofNat 64 i) ?_ (.inr hp)
  rw [inline_stack_address state (by omega)]
  exact stack_component_within call.stackAvailable.1 (offset:=216-off) (len:=len)
    (by change 216-off ≤ 560; omega) (by omega) ⟨i,hi,rfl⟩

theorem inline_stack_code (hcall : ValidCall secretKeyFromBytes initial [input])
    (state : InlineState initial s) {off len codeOff codeLen : Nat}
    (ho : off+len ≤ 216) (hb : codeOff+codeLen ≤ 118431) :
    RangeApart (stackPtr s+BitVec.ofNat 64 off) len
      (Extracted.textAddress+BitVec.ofNat 64 codeOff) codeLen := by
  obtain ⟨slices,call⟩ := hcall
  intro i hi j hj he
  apply (call.separation.2 (callStack secretKeyFromBytes initial) (by simp)).2
    (stackPtr s+BitVec.ofNat 64 off+BitVec.ofNat 64 i) ?_ (.inl ?_)
  · rw [inline_stack_address state (by omega)]
    exact stack_component_within call.stackAvailable.1 (offset:=216-off) (len:=len)
      (by change 216-off ≤ 560; omega) (by omega) ⟨i,hi,rfl⟩
  · rw [he,BitVec.add_assoc,← BitVec.ofNat_add]
    exact inProgram_of_textOffset (codeOff+j) (by omega)

end P256.Proofs.SecretKeyWrapper
