import P256.Proofs.PublicKeyWrapper.Compute.Tag.Support
import P256.Proofs.PublicKeyWrapper.Compute.Tag.Stores
import P256.Proofs.PublicKeyWrapper.Compute.Tag.EqualArguments
import P256.Proofs.SecretKeyFromBytes.Scalar.Representation

set_option autoImplicit false

open P256.Proofs.Program (CalleePre programLoaded_codeIn programText_slice readyToStep)

namespace P256.Proofs.PublicKeyWrapper.Compute.Tag

open P256.Proofs.Program
open P256.Proofs.SecretKeyFromBytes.Scalar (Nat256At nat256At_of_memLoad_limbs)

open P256.Spec P256.Spec.Program P256.Spec.Program.Routines Prelude X86 X86.Machine X86.UserProcess X86Proofs

structure PreparedState [Bindings] (initial t : RamState) (d : Nat) : Prop extends State initial t 344 where
  rip : t.RIP = 0x101f49
  rdi : t.regValue .rdi = stackPtr t+72
  rdx : t.regValue .rdx = stackPtr t
  rsi : t.regValue .rsi = 4
  rcx : t.regValue .rcx = 4
  scalar : Nat256At t (stackPtr t+72) d
  zero : Nat256At t (stackPtr t) 0

theorem prepare_exact [bindings : Bindings] {s t : RamState} {input : ByteArray} {d : Nat} {slices : Array Input}
    (call : ValidCallWithSlices secretKeyPublicKey s [input] slices)
    (state : State s t 344) (hout : ¬ InProgram (returnBoundary s).rip) (rip : t.RIP = 0x101f00) (bound : d < 2^256)
    (limb0 : t.regValue .r15 = BitVec.ofNat 64 d)
    (limb1 : t.regValue .r12 = BitVec.ofNat 64 (d / 2^64))
    (limb2 : t.regValue .r13 = BitVec.ofNat 64 (d / 2^128))
    (limb3 : t.regValue .rbp = BitVec.ofNat 64 (d / 2^192)) :
    ∃ u, Advances (returnBoundary s) 12 t u ∧ PreparedState s u d := by
  have hp : Prepare.StoresPre t := by
    refine ⟨rip, ?_, ?_⟩
    · intro off hoff
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hoff
      rcases hoff with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals exact state.stack_writable call (by decide) (by decide)
    · intro off hoff offset len hlen
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hoff
      rcases hoff with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals exact state.stack_code call (by decide) hlen
  obtain ⟨a, ha, ra, _, ea, _⟩ := Prepare.stores_correct_checked (returnBoundary s) hout _
    (_root_.Crypto.BlockRow.ignore Prepare.publicStoreRows).checked t
    (readyToStep state.machine state.bindingsSupported)
    (programText_slice (programLoaded_codeIn state.loaded) 0x1f00 Prepare.storesBytes
      (by decide) (by decide +kernel)) hp
  have wa : WritesWithin (Prepare.storesEffect t).components
      #v[workRegion s] := by
    intro c hc a hv
    simp only [Prepare.storesEffect, Effect.components, List.map_cons, List.map_nil,
      List.append_nil, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
      or_false, Write.component] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals try exact hv.elim
    all_goals exact ⟨workRegion s,by simp,
      stack_within call.stackAvailable.1 state (by decide) hv⟩
  have spa : stackPtr a = stackPtr t := ea.agrees.read (n := 64) (r := 4) (by simp [Prepare.storesEffect, Effect.components])
  have ast := state.after_effect call ha ra ea.agrees wa (spa.trans state.rsp)
    (by simp [Prepare.storesEffect, Effect.components])
    (by simp [Prepare.storesEffect, Effect.components])
  have words := ea.writes
  change memLoad a.external (stackPtr t + 72) 64 = t.regValue .r15 ∧
    memLoad a.external (stackPtr t + 80) 64 = t.regValue .r12 ∧
    memLoad a.external (stackPtr t + 88) 64 = t.regValue .r13 ∧
    memLoad a.external (stackPtr t + 96) 64 = t.regValue .rbp ∧
    memLoad a.external (stackPtr t + 24) 64 = 0 ∧
    memLoad a.external (stackPtr t + 16) 64 = 0 ∧
    memLoad a.external (stackPtr t + 8) 64 = 0 ∧
    memLoad a.external (stackPtr t + 0) 64 = 0 at words
  have scalar : Nat256At a (stackPtr a + 72) d := by
    apply nat256At_of_memLoad_limbs bound
    · exact (ast.stack_readable call (off := 72) (len := 32) (by decide)).mem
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
        (ast.stack_readable call (off := 0) (len := 32) (by decide)).mem
    · intro j hj
      have cases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
      rcases cases with rfl | rfl | rfl | rfl
      all_goals simp only [spa, Nat.zero_div]
      · exact words.2.2.2.2.2.2.2
      · exact words.2.2.2.2.2.2.1
      · exact words.2.2.2.2.2.1
      · exact words.2.2.2.2.1
  obtain ⟨u, hu, ru, _, eu, _⟩ := Prepare.argument_correct_checked (returnBoundary s) hout _
    (_root_.Crypto.BlockRow.ignore Prepare.publicEqualArgumentRows).checked a ra
    (programText_slice (programLoaded_codeIn ast.loaded) 0x1f37 Prepare.argumentBytes
      (by decide) (by decide +kernel)) ea.rip
  have ust := ast.after_effect call hu ru eu.agrees
    (by simp [Prepare.argumentEffect,Effect.components,WritesWithin,Component.Covers])
    ((eu.agrees.read (n:=64) (r:=4) (by simp [Prepare.argumentEffect,Effect.components])).trans ast.rsp)
    (by simp [Prepare.argumentEffect,Effect.components]) (by simp [Prepare.argumentEffect,Effect.components])
  have memory := eu.agrees.external (by simp [Prepare.argumentEffect, Effect.components, Component.Covers])
  have spu : stackPtr u = stackPtr a := eu.agrees.read (n := 64) (r := 4)
    (by simp [Prepare.argumentEffect, Effect.components])
  refine ⟨u,ha.trans hu,ust,eu.rip,?_,?_,eu.writes.2.2.1,eu.writes.2.2.2,?_,?_⟩
  · rw [spu]
    exact eu.writes.1
  · rw [spu]
    exact eu.writes.2.1
  · simpa only [Nat256At,memory,spu] using scalar
  · simpa only [Nat256At,memory,spu] using zero

theorem prepare [bindings : Bindings] {s t : RamState} {input : ByteArray} {d : Nat} {slices : Array Input}
    (call : ValidCallWithSlices secretKeyPublicKey s [input] slices)
    (state : State s t 344) (hout : ¬ InProgram (returnBoundary s).rip) (rip : t.RIP = 0x101f00) (bound : d < 2^256)
    (limb0 : t.regValue .r15 = BitVec.ofNat 64 d)
    (limb1 : t.regValue .r12 = BitVec.ofNat 64 (d / 2^64))
    (limb2 : t.regValue .r13 = BitVec.ofNat 64 (d / 2^128))
    (limb3 : t.regValue .rbp = BitVec.ofNat 64 (d / 2^192)) :
    ∃ u, PreparedState s u d := by
  obtain ⟨u,_,post⟩ := prepare_exact call state hout rip bound limb0 limb1 limb2 limb3
  exact ⟨u,post⟩

end P256.Proofs.PublicKeyWrapper.Compute.Tag
