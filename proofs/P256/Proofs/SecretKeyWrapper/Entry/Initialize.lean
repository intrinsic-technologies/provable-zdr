import P256.Proofs.Program.WrapperArena
import P256.Proofs.SecretKeyWrapper.Arena
import P256.Proofs.SecretKeyWrapper.Save

set_option autoImplicit false

namespace P256.Proofs.SecretKeyWrapper

open P256.Spec P256.Spec.Program P256.Spec.Program.Routines P256.Proofs.Program
open Prelude X86 X86.Machine X86.UserProcess X86Proofs

structure Initialized [Bindings] (initial s : RamState) : Prop where
  execution : ∃ fuel, Advances (returnBoundary initial) fuel initial s
  ready : ReadyToStep s
  loaded : ProgramLoaded s
  rip : s.RIP = 0x101a38
  rsp : stackPtr s = stackPtr initial - 216
  saved : ∀ entry ∈ savedRegisters,
    memLoad s.external (stackPtr initial - BitVec.ofNat 64 entry.2) 64 = initial.regValue entry.1
  returnAddress : memLoad s.external (stackPtr initial) 64 = (returnBoundary initial).rip
  agrees : AgreesExcept (saveComponents initial ++ arenaComponents) initial s
  frame : MemoryWriteFrame initial s (wrapperRegions secretKeyFromBytes initial)

theorem arena_pre_of_saved [Bindings] {initial s : RamState} {input : ByteArray} {slices : Array Input}
    (hcall : ValidCallWithSlices secretKeyFromBytes initial [input] slices) (hs : SavedEntry initial s) :
    ArenaPre s := by
  refine ⟨hs.rip, ?_, ?_⟩
  · have hsp : stackPtr s + 224 = stackPtr initial + 8 := by
      rw [hs.rsp]
      simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
      rfl
    rw [hsp]
    exact heap_length_memReadable hcall hs.agrees.grow
  · intro off hoff
    exact call_statics_writable hcall hs.agrees.grow (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hoff
      omega)

theorem initialize_exact [bindings : Bindings] {initial : RamState} {input : ByteArray}
    {slices : Array Input} (hb : MachineRamUnitStrideDecodable bindings initial)
    (hm : SupportedIntegerMachineState bindings.processor initial)
    (hcall : ValidCallWithSlices secretKeyFromBytes initial [input] slices) :
    ∃ t, Advances (returnBoundary initial) 13 initial t ∧ Initialized initial t := by
  obtain ⟨s, hs⟩ := save_correct hb hm hcall
  have pre := arena_pre_of_saved hcall hs
  obtain ⟨t, run, ready, _, effect, _⟩ :=
    arena_correct_checked (returnBoundary initial) (outer_boundary hcall hm hb) _
      (_root_.Crypto.BlockRow.ignore arenaRows).checked s hs.ready
      (programText_slice (programLoaded_codeIn hs.loaded) 0x1a01 arenaBytes
        (by decide +kernel) (by decide +kernel)) pre
  have agrees : AgreesExcept arenaComponents s t := by
    simpa [arenaEffect, Effect.components, Write.component, Operand.component, arenaComponents] using effect.agrees
  have frame : MemoryWriteFrame s t (wrapperRegions secretKeyFromBytes initial) := by
    apply agrees.memoryWriteFrame
    have lift {off : Nat} (ho : off ∈ ([0,8,16,24,32] : List Nat)) {a : BitVec 64}
        (hc : (Component.mem (0x300000 + BitVec.ofNat 64 off) 8).Covers a) :
        ∃ region ∈ wrapperRegions secretKeyFromBytes initial, region.Contains a.toNat := by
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
  have saved (entry : Syntax.Reg × Nat) (he : entry ∈ savedRegisters) :=
    saveMemory_saved initial entry he
  have hret := arena_preserves_stack_word hcall agrees (offset := 0) (by decide)
  simp only [BitVec.sub_zero] at hret
  refine ⟨t, hs.execution.trans run, ⟨⟨13, hs.execution.trans run⟩, ready,
    wrapper_frame_loaded hcall hcall.programLoaded fullFrame, effect.rip,
    (agrees.read (n := 64) (r := 4) (by simp [arenaComponents])).trans hs.rsp,
    ?_, ?_, hs.agrees.trans agrees, fullFrame⟩⟩
  · intro entry he
    have bound : entry.2 ≤ secretKeyFromBytes.minStackBytes := by
      simp only [savedRegisters, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    rw [arena_preserves_stack_word hcall agrees bound, hs.memory]
    exact saved entry he
  · rw [hret, hs.memory]
    exact savedMemory_return initial

end P256.Proofs.SecretKeyWrapper
