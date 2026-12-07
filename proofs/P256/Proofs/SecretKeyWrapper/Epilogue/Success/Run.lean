import P256.Proofs.SecretKeyWrapper.Epilogue.Success.Memory
import P256.Proofs.SecretKeyWrapper.Epilogue.Success.Serialize
import P256.Proofs.SecretKeyWrapper.Epilogue.Success.Zero

set_option autoImplicit false

namespace P256.Proofs.SecretKeyWrapper.Epilogue.Success

open P256.Spec P256.Spec.Program P256.Spec.Program.Routines P256.Proofs.Program
open Prelude X86 X86.Machine X86.UserProcess X86Proofs
open P256.Proofs.Common.Instructions

theorem serialize_pre [Bindings] {initial t : RamState} (pre : Pre initial)
    (state : State initial t) (rip : t.RIP = 0x101c29) : SerializePre t := by
  refine ⟨rip, ?_, ?_⟩
  · intro off ho
    change CrossPageStore.Writable t (t.regValue .rbx + BitVec.ofNat 64 off) 8
    rw [state.output]
    apply (output_writable pre state).add off
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl | rfl | rfl <;> decide
  · intro off ho offset len hb
    change RangeApart (t.regValue .rbx + BitVec.ofNat 64 off) 8 _ _
    rw [state.output]
    apply RangeApart.add_left (h := output_code pre hb) off
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl | rfl | rfl <;> decide

theorem serialize_run_exact [Bindings] {initial t : RamState} (pre : Pre initial)
    (state : State initial t) (rip : t.RIP = 0x101c29) {d : Nat}
    (limb0 : t.regValue .r15 = BitVec.ofNat 64 d)
    (limb1 : t.regValue .r12 = BitVec.ofNat 64 (d / 2^64))
    (limb2 : t.regValue .r13 = BitVec.ofNat 64 (d / 2^128))
    (limb3 : t.regValue .rbp = BitVec.ofNat 64 (d / 2^192)) :
    ∃ u, Advances (returnBoundary initial) 8 t u ∧ State initial u ∧
      u.RIP = 0x101c45 ∧
      MemoryWriteFrame t u #v[registerRegion initial .rcx 40, workRegion initial] ∧
      ∀ j < 4, memLoad u.external (initial.regValue .rcx + 8 + BitVec.ofNat 64 (8*j)) 64 =
        bswap64 (BitVec.ofNat 64 (d / 2^(64*(3-j)))) := by
  have hp := serialize_pre pre state rip
  obtain ⟨u,run,ready,_,effect,_⟩ := serialize_checked (returnBoundary initial) pre.outside _
    (_root_.Crypto.BlockRow.ignore serializeRows).checked t
    (readyToStep state.machine state.bindingsSupported)
    (programText_slice (programLoaded_codeIn state.loaded) 0x1c29 serializeBytes
      (by decide) (by decide +kernel)) hp
  have hout : (Operand.reg 3 : Operand 64).read t = initial.regValue .rcx := state.output
  have f : AgreesExcept [.reg 15,.reg 12,.reg 13,.reg 5,
      .mem (initial.regValue .rcx + 8#64) 8, .mem (initial.regValue .rcx + 16#64) 8,
      .mem (initial.regValue .rcx + 24#64) 8, .mem (initial.regValue .rcx + 32#64) 8,.rip] t u := by
    simpa only [serializeEffect, Effect.components, List.map_cons, List.map_nil,
      Write.component_reg, Write.component_mem, Nat.reduceDiv, List.append_nil,
      List.cons_append, List.nil_append, hout] using effect.agrees
  have writes : WritesWithin [.reg 15,.reg 12,.reg 13,.reg 5,
      .mem (initial.regValue .rcx + 8#64) 8, .mem (initial.regValue .rcx + 16#64) 8,
      .mem (initial.regValue .rcx + 24#64) 8, .mem (initial.regValue .rcx + 32#64) 8,.rip]
      #v[registerRegion initial .rcx 40, workRegion initial] := by
    intro c hc a ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals try exact ha.elim
    · exact ⟨_, by simp, output_contains pre (off := 8) (by decide) ha⟩
    · exact ⟨_, by simp, output_contains pre (off := 16) (by decide) ha⟩
    · exact ⟨_, by simp, output_contains pre (off := 24) (by decide) ha⟩
    · exact ⟨_, by simp, output_contains pre (off := 32) (by decide) ha⟩
  refine ⟨u,run,after pre state ready f writes (by simp) (by simp),effect.rip,
    f.memoryWriteFrame writes, ?_⟩
  rcases effect.writes with ⟨_,_,_,_,h0,h1,h2,h3⟩
  change memLoad u.external ((Operand.reg 3 : Operand 64).read t + 8#64) 64 = _ at h0
  change memLoad u.external ((Operand.reg 3 : Operand 64).read t + 16#64) 64 = _ at h1
  change memLoad u.external ((Operand.reg 3 : Operand 64).read t + 24#64) 64 = _ at h2
  change memLoad u.external ((Operand.reg 3 : Operand 64).read t + 32#64) 64 = _ at h3
  rw [hout] at h0 h1 h2 h3
  intro j hj
  have cases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
  rcases cases with rfl | rfl | rfl | rfl
  all_goals simp only [Nat.reduceSub, Nat.reduceMul, BitVec.ofNat_eq_ofNat,
    BitVec.add_assoc, BitVec.reduceAdd, BitVec.add_zero]
  · change _ = bswap64 (t.regValue .rbp) at h0
    rw [limb3] at h0
    exact h0
  · change _ = bswap64 (t.regValue .r13) at h1
    rw [limb2] at h1
    exact h1
  · change _ = bswap64 (t.regValue .r12) at h2
    rw [limb1] at h2
    exact h2
  · change _ = bswap64 (t.regValue .r15) at h3
    rw [limb0] at h3
    simpa only [Nat.pow_zero, Nat.div_one] using h3

theorem serialize_run [Bindings] {initial t : RamState} (pre : Pre initial)
    (state : State initial t) (rip : t.RIP = 0x101c29) {d : Nat}
    (limb0 : t.regValue .r15 = BitVec.ofNat 64 d)
    (limb1 : t.regValue .r12 = BitVec.ofNat 64 (d / 2^64))
    (limb2 : t.regValue .r13 = BitVec.ofNat 64 (d / 2^128))
    (limb3 : t.regValue .rbp = BitVec.ofNat 64 (d / 2^192)) :
    ∃ fuel u, Advances (returnBoundary initial) fuel t u ∧ State initial u ∧
      u.RIP = 0x101c45 ∧
      MemoryWriteFrame t u #v[registerRegion initial .rcx 40, workRegion initial] ∧
      ∀ j < 4, memLoad u.external (initial.regValue .rcx + 8 + BitVec.ofNat 64 (8*j)) 64 =
        bswap64 (BitVec.ofNat 64 (d / 2^(64*(3-j)))) := by
  obtain ⟨u,post⟩ := serialize_run_exact pre state rip limb0 limb1 limb2 limb3
  exact ⟨8,u,post⟩

theorem zeroize_run_exact [Bindings] {initial t : RamState} (pre : Pre initial)
    (state : State initial t) (rip : t.RIP = 0x101c45) :
    ∃ u, Advances (returnBoundary initial) 12 t u ∧ State initial u ∧
      u.RIP = 0x101c9b ∧ MemoryWriteFrame t u #v[workRegion initial] := by
  have hp : ZeroPre t := by
    refine ⟨rip, ?_, ?_⟩
    · intro off ho
      apply stack_writable pre state _ (by decide)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
      rcases ho with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    · intro off ho offset len hb
      apply stack_code pre state _ hb
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
      rcases ho with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  obtain ⟨u,run,ready,_,effect,_⟩ := zeroize_checked (returnBoundary initial) pre.outside _
    (_root_.Crypto.BlockRow.ignore zeroRows).checked t
    (readyToStep state.machine state.bindingsSupported)
    (programText_slice (programLoaded_codeIn state.loaded) 0x1c45 zeroBytes
      (by decide) (by decide +kernel)) hp
  have writes : WritesWithin (zeroEffect t).components #v[workRegion initial] := by
    intro c hc a ha
    simp only [zeroEffect, Effect.components, List.map_cons, List.map_nil,
      Write.component_reg, Write.component_mem, Nat.reduceDiv, List.append_nil,
      List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals try exact ha.elim
    all_goals refine ⟨workRegion initial, by simp, ?_⟩
    all_goals rw [stack_address state.rsp (by decide)] at ha
    all_goals exact work_contains pre (by decide) (by decide) ha
  have wider : WritesWithin (zeroEffect t).components
      #v[registerRegion initial .rcx 40,workRegion initial] := by
    intro c hc a ha
    obtain ⟨r,hr,hh⟩ := writes c hc a ha
    exact ⟨r, by simpa using Or.inr hr, hh⟩
  refine ⟨u,run,after pre state ready effect.agrees wider ?_ ?_,effect.rip,
    effect.agrees.memoryWriteFrame writes⟩
  · simp [zeroEffect, Effect.components]
  · simp [zeroEffect, Effect.components]

theorem zeroize_run [Bindings] {initial t : RamState} (pre : Pre initial)
    (state : State initial t) (rip : t.RIP = 0x101c45) :
    ∃ fuel u, Advances (returnBoundary initial) fuel t u ∧ State initial u ∧
      u.RIP = 0x101c9b ∧ MemoryWriteFrame t u #v[workRegion initial] := by
  obtain ⟨u,post⟩ := zeroize_run_exact pre state rip
  exact ⟨12,u,post⟩

end P256.Proofs.SecretKeyWrapper.Epilogue.Success
