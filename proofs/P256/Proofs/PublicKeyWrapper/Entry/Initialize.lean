import P256.Proofs.Program.WrapperArena
import P256.Proofs.PublicKeyWrapper.Entry.Arena
import P256.Proofs.PublicKeyWrapper.Entry.Save

set_option autoImplicit false

namespace P256.Proofs.PublicKeyWrapper.Entry

open P256.Spec P256.Spec.Program P256.Spec.Program.Routines P256.Proofs.Program
open Prelude X86 X86.Machine X86.UserProcess X86Proofs

structure Initialized [Bindings] (initial s : RamState) : Prop where
  execution : ∃ fuel, Advances (returnBoundary initial) fuel initial s
  ready : ReadyToStep s
  loaded : ProgramLoaded s
  rip : s.RIP = 0x101d58
  rsp : stackPtr s = stackPtr initial - 344
  savedRbx : memLoad s.external (stackPtr initial - 48) 64 = initial.regValue .rbx
  savedR14 : memLoad s.external (stackPtr initial - 24) 64 = initial.regValue .r14
  savedR15 : memLoad s.external (stackPtr initial - 16) 64 = initial.regValue .r15
  otherRegisters : ∀ r ∈ [Syntax.Reg.rbp, .r12, .r13],
    memLoad s.external (stackPtr initial -
      (if r = .rbp then 8 else if r = .r12 then 40 else 32)) 64 = initial.regValue r
  returnAddress : memLoad s.external (stackPtr initial) 64 = (returnBoundary initial).rip
  heapBase : memLoad s.external 0x300000 64 = initial.regValue .r9
  heapCapacity : memLoad s.external 0x300008 64 =
    memLoad initial.external (stackPtr initial+8) 64
  heapUsed : memLoad s.external 0x300010 64 = 0
  agrees : AgreesExcept (saveComponents initial ++ arenaComponents) initial s
  frame : MemoryWriteFrame initial s (wrapperRegions secretKeyPublicKey initial)

theorem initialize_correct_exact [bindings : Bindings] {initial : RamState} {input : ByteArray}
    {slices : Array Input} (hb : MachineRamUnitStrideDecodable bindings initial)
    (hm : SupportedIntegerMachineState bindings.processor initial)
    (hcall : ValidCallWithSlices secretKeyPublicKey initial [input] slices) :
    ∃ t, Advances (returnBoundary initial) 13 initial t ∧ Initialized initial t := by
  obtain ⟨s, hs⟩ := save_correct hb hm hcall
  have pre : ArenaPre s := by
    refine ⟨hs.rip, ?_, ?_⟩
    · have hsp : stackPtr s + 352 = stackPtr initial + 8 := by
        rw [hs.rsp]
        simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
        rfl
      rw [hsp]
      exact heap_length_memReadable hcall hs.agrees.grow
    · intro off hoff
      exact call_statics_writable hcall hs.agrees.grow (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hoff
        omega)
  obtain ⟨t, run, ready, _, effect, _⟩ :=
    arena_correct_checked (returnBoundary initial) (outer_boundary hcall hm hb) _
      (_root_.Crypto.BlockRow.ignore arenaRows).checked s hs.ready
      (programText_slice (programLoaded_codeIn hs.loaded) 0x1d21 arenaBytes
        (by decide +kernel) (by decide +kernel)) pre
  have agrees : AgreesExcept arenaComponents s t := by
    simpa [arenaEffect, Effect.components, Write.component, Operand.component, arenaComponents] using effect.agrees
  have frame : MemoryWriteFrame s t (wrapperRegions secretKeyPublicKey initial) := by
    apply agrees.memoryWriteFrame
    have lift {off : Nat} (ho : off ∈ ([0,8,16,24,32] : List Nat)) {a : BitVec 64}
        (hc : (Component.mem (0x300000 + BitVec.ofNat 64 off) 8).Covers a) :
        ∃ region ∈ wrapperRegions secretKeyPublicKey initial, region.Contains a.toNat := by
      obtain ⟨region, hr, hc⟩ := static_component_within ho hc
      exact ⟨region, by
        have hr' : region = allocatorStateRegion ∨ region = randomSourceRegion := by simpa using hr
        rcases hr' with rfl | rfl <;> simp [wrapperRegions], hc⟩
    intro c hc a hv
    simp only [arenaComponents, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hv.elim
    · exact lift (off := 0) (by simp) hv
    · exact lift (off := 8) (by simp) hv
    · exact lift (off := 16) (by simp) hv
    · exact lift (off := 24) (by simp) hv
    · exact lift (off := 32) (by simp) hv
    · exact hv.elim
  have fullFrame := memoryWriteFrame_trans hs.frame frame
  have saved := saveMemory_words initial
  rw [← hs.memory] at saved
  have hb := (arena_preserves_stack_word hcall agrees (offset := 48) (by decide)).trans saved.1
  have h14 := (arena_preserves_stack_word hcall agrees (offset := 24) (by decide)).trans saved.2.1
  have h15 := (arena_preserves_stack_word hcall agrees (offset := 16) (by decide)).trans saved.2.2.1
  have hret := arena_preserves_stack_word hcall agrees (offset := 0) (by decide)
  simp only [BitVec.sub_zero] at hret
  have heapLength : memLoad s.external (stackPtr s+352) 64 =
      memLoad initial.external (stackPtr initial+8) 64 := by
    have addr : stackPtr s+352 = stackPtr initial+8 := by
      rw [hs.rsp]
      simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
      rfl
    rw [addr, hs.memory]
    exact saveMemory_heapLength initial
  refine ⟨t, hs.execution.trans run, ⟨⟨13, hs.execution.trans run⟩, ready,
    wrapper_frame_loaded hcall hcall.programLoaded fullFrame, effect.rip,
    (agrees.read (n := 64) (r := 4) (by simp [arenaComponents])).trans hs.rsp,
    hb, h14, h15, ?_, hret.trans saved.2.2.2, ?_, ?_, effect.writes.2.2.2.1,
    hs.agrees.trans agrees, fullFrame⟩⟩
  · intro r hr
    have before := saveMemory_other initial r hr
    rw [← hs.memory] at before
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact (arena_preserves_stack_word hcall agrees (offset := 8) (by decide)).trans before
    · exact (arena_preserves_stack_word hcall agrees (offset := 40) (by decide)).trans before
    · exact (arena_preserves_stack_word hcall agrees (offset := 32) (by decide)).trans before
  · exact effect.writes.2.1.trans (hs.agrees.read (n := 64) (r := 9)
      (by simp [saveComponents]))
  · exact effect.writes.2.2.1.trans heapLength

end P256.Proofs.PublicKeyWrapper.Entry
