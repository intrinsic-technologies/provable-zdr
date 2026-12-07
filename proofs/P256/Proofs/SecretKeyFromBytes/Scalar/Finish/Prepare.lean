import P256.Proofs.SecretKeyFromBytes.Scalar.Finish.State
import P256.Proofs.SecretKeyFromBytes.Scalar.Finish.Prepare.Stores
import P256.Proofs.SecretKeyFromBytes.Scalar.Finish.Prepare.Arguments
import P256.Proofs.SecretKeyFromBytes.Scalar.Representation
import P256.Proofs.SecretKeyFromBytes.Scalar.Entry

set_option autoImplicit false

open P256.Proofs.Program (CalleePre programLoaded_codeIn programText_slice readyToStep)

namespace P256.Proofs.SecretKeyFromBytes.Scalar.Finish

open P256.Proofs.Program P256.Proofs.SecretKeyWrapper

open P256.Spec P256.Spec.Program P256.Spec.Program.Routines Prelude X86 X86.Machine X86.UserProcess X86Proofs

theorem prepare_exact [bindings : Bindings] {s t : RamState} {input : ByteArray} {d : Nat}
    (hc : ValidCall secretKeyFromBytes s [input])
    (hb : MachineRamUnitStrideDecodable bindings s)
    (hm : SupportedIntegerMachineState bindings.processor s)
    (state : Stage s t) (rip : t.RIP = 0x101ba9) (bound : d < 2^256)
    (limb0 : t.regValue .r15 = BitVec.ofNat 64 d)
    (limb1 : t.regValue .r12 = BitVec.ofNat 64 (d / 2^64))
    (limb2 : t.regValue .r13 = BitVec.ofNat 64 (d / 2^128))
    (limb3 : t.regValue .rbp = BitVec.ofNat 64 (d / 2^192)) :
    ∃ u, Advances (returnBoundary s) 12 t u ∧ PreparedState s u d := by
  obtain ⟨slices,call⟩ := hc
  have hc : ValidCall secretKeyFromBytes s [input] := ⟨slices,call⟩
  have hout := outer_boundary call hm hb
  have hp : Prepare.StoresPre t := by
    refine ⟨rip, ?_, ?_⟩
    · intro off hoff
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hoff
      rcases hoff with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals exact inline_stack_writable hc state.toInlineState (by decide) (by decide)
    · intro off hoff offset len hlen
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hoff
      rcases hoff with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals exact inline_stack_code hc state.toInlineState (by decide) hlen
  obtain ⟨a, ha, ra, _, ea, _⟩ := Prepare.stores_correct_checked (returnBoundary s) hout _
    (_root_.Crypto.BlockRow.ignore Prepare.storeRows).checked t
    (readyToStep state.machine state.bindingsSupported)
    (programText_slice (programLoaded_codeIn state.loaded) 0x1ba9 Prepare.storesBytes
      (by decide) (by decide +kernel)) hp
  have wa : WritesWithin (Prepare.storesEffect t).components
      #v[inlineWorkRegion s] := by
    intro c hc a hv
    simp only [Prepare.storesEffect, Effect.components, List.map_cons, List.map_nil,
      List.append_nil, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
      or_false, Write.component] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals try exact hv.elim
    all_goals exact ⟨inlineWorkRegion s,by simp,
      entry_component_within hc state.toInlineState (by decide) hv⟩
  have spa : stackPtr a = stackPtr t := ea.agrees.read (n := 64) (r := 4) (by simp [Prepare.storesEffect, Effect.components])
  have ast := state.after hc ha ra ea.agrees wa (spa.trans state.rsp)
    (by simp [Prepare.storesEffect, Effect.components])
    (by simp [Prepare.storesEffect, Effect.components])
  have words := ea.writes
  change memLoad a.external (stackPtr t + 104) 64 = t.regValue .r15 ∧
    memLoad a.external (stackPtr t + 112) 64 = t.regValue .r12 ∧
    memLoad a.external (stackPtr t + 120) 64 = t.regValue .r13 ∧
    memLoad a.external (stackPtr t + 128) 64 = t.regValue .rbp ∧
    memLoad a.external (stackPtr t + 24) 64 = 0 ∧
    memLoad a.external (stackPtr t + 16) 64 = 0 ∧
    memLoad a.external (stackPtr t + 8) 64 = 0 ∧
    memLoad a.external (stackPtr t + 0) 64 = 0 at words
  have scalar : Nat256At a (stackPtr a + 104) d := by
    apply nat256At_of_memLoad_limbs bound
    · exact (inline_stack_readable hc ast.toInlineState (off := 104) (len := 32) (by decide)).mem
    · intro j hj
      have cases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
      rcases cases with rfl | rfl | rfl | rfl
      all_goals simp only [spa, BitVec.add_assoc]
      · simpa only [Nat.mul_zero, Nat.pow_zero, Nat.div_one, BitVec.add_zero] using words.1.trans limb0
      · exact words.2.1.trans limb1
      · exact words.2.2.1.trans limb2
      · exact words.2.2.2.1.trans limb3
  have zero : Nat256At a (stackPtr a) 0 := by
    apply nat256At_of_memLoad_limbs (by decide)
    · simpa only [BitVec.ofNat_eq_ofNat, BitVec.add_zero] using
        (inline_stack_readable hc ast.toInlineState (off := 0) (len := 32) (by decide)).mem
    · intro j hj
      have cases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
      rcases cases with rfl | rfl | rfl | rfl
      all_goals simp only [spa, Nat.zero_div]
      · exact words.2.2.2.2.2.2.2
      · exact words.2.2.2.2.2.2.1
      · exact words.2.2.2.2.2.1
      · exact words.2.2.2.2.1
  obtain ⟨u, hu, ru, _, eu, _⟩ := Prepare.argument_correct_checked (returnBoundary s) hout _
    (_root_.Crypto.BlockRow.ignore Prepare.argumentRows).checked a ra
    (programText_slice (programLoaded_codeIn ast.loaded) 0x1be3 Prepare.argumentBytes
      (by decide) (by decide +kernel)) ea.rip
  have ust := ast.after_registers hc hu ru eu.agrees
    (by simp [Prepare.argumentEffect, Effect.components, Component.Covers])
    (by simp [Prepare.argumentEffect, Effect.components])
    (by simp [Prepare.argumentEffect, Effect.components])
    (by simp [Prepare.argumentEffect, Effect.components])
  have memory := eu.agrees.external (by simp [Prepare.argumentEffect, Effect.components, Component.Covers])
  have spu : stackPtr u = stackPtr a := eu.agrees.read (n := 64) (r := 4)
    (by simp [Prepare.argumentEffect, Effect.components])
  refine ⟨u,ha.trans hu,ust,eu.rip,?_,?_,eu.writes.2.2.1,eu.writes.2.2.2,?_,?_,?_,?_,?_,?_⟩
  · rw [spu]
    exact eu.writes.1
  · rw [spu]
    exact eu.writes.2.1
  · simpa only [Nat256At,memory,spu] using scalar
  · simpa only [Nat256At,memory,spu] using zero
  · exact (eu.agrees.read (n:=64) (r:=15) (by simp [Prepare.argumentEffect,Effect.components])).trans
      ((ea.agrees.read (n:=64) (r:=15) (by simp [Prepare.storesEffect,Effect.components])).trans limb0)
  · exact (eu.agrees.read (n:=64) (r:=12) (by simp [Prepare.argumentEffect,Effect.components])).trans
      ((ea.agrees.read (n:=64) (r:=12) (by simp [Prepare.storesEffect,Effect.components])).trans limb1)
  · exact (eu.agrees.read (n:=64) (r:=13) (by simp [Prepare.argumentEffect,Effect.components])).trans
      ((ea.agrees.read (n:=64) (r:=13) (by simp [Prepare.storesEffect,Effect.components])).trans limb2)
  · exact (eu.agrees.read (n:=64) (r:=5) (by simp [Prepare.argumentEffect,Effect.components])).trans
      ((ea.agrees.read (n:=64) (r:=5) (by simp [Prepare.storesEffect,Effect.components])).trans limb3)

theorem prepare [bindings : Bindings] {s t : RamState} {input : ByteArray} {d : Nat}
    (hc : ValidCall secretKeyFromBytes s [input])
    (hb : MachineRamUnitStrideDecodable bindings s)
    (hm : SupportedIntegerMachineState bindings.processor s)
    (state : Stage s t) (rip : t.RIP = 0x101ba9) (bound : d < 2^256)
    (limb0 : t.regValue .r15 = BitVec.ofNat 64 d)
    (limb1 : t.regValue .r12 = BitVec.ofNat 64 (d / 2^64))
    (limb2 : t.regValue .r13 = BitVec.ofNat 64 (d / 2^128))
    (limb3 : t.regValue .rbp = BitVec.ofNat 64 (d / 2^192)) :
    ∃ u, PreparedState s u d := by
  obtain ⟨u,_,post⟩ := prepare_exact hc hb hm state rip bound limb0 limb1 limb2 limb3
  exact ⟨u,post⟩

end P256.Proofs.SecretKeyFromBytes.Scalar.Finish
