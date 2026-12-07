import P256.Proofs.PublicKeyWrapper.Compute.Tag.ReadResult
import P256.Proofs.ReadBe.Correct
import P256.Proofs.SecretKeyFromBytes.Encoding

set_option autoImplicit false

namespace P256.Proofs.PublicKeyWrapper.Compute.Tag

open P256.Spec P256.Spec.Program P256.Spec.Program.Routines Prelude
open X86 X86.Machine X86.UserProcess X86Proofs Program
open P256.Proofs.SecretKeyFromBytes.Scalar (Nat256At nat256At_of_memLoad_limbs)

structure DecodedState [Bindings] (initial s : RamState) (input : ByteArray) : Prop extends
    State initial s 344 where
  rip : s.RIP = 0x101e2c
  status : (Operand.reg 0 : Operand 8).read s = 255
  value : Nat256At s (stackPtr initial-176) (Arith.uint input)

/-- The measured interior CALL pushes its return word and supplies the exact
scalar-decoder input and output addresses at the next owned instruction. -/
theorem readBe_entry [Bindings] {initial a : RamState} {input : ByteArray} {slices : Array Input}
    (call : ValidCallWithSlices secretKeyPublicKey initial [input] slices)
    (outside : ¬ InProgram (returnBoundary initial).rip) (state : ReadEntry initial a input) :
    ∃ b, Advances (returnBoundary initial) 1 a b ∧ State initial b 352 ∧ ReadBe.Pre b (returnBoundary initial) ∧
      (registerRegion b .rdi 32).HasBytes b.external input ∧ b.regValue .rdi = stackPtr initial-208 ∧
      b.regValue .rdx = stackPtr initial-176 ∧ (returnBoundary b).rip = 0x101e2c := by
  obtain ⟨b,one,stateB,effect,_⟩ := state.toState.call_rel32_exact call outside 0x1e27 0x17264 state.rip
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
    (inProgram_of_textOffset 0x19090 (by decide))
  have cp := readBe_pre call outside state
    (readyToStep stateB.machine stateB.bindingsSupported) stateB.loaded effect
  have src : b.regValue .rdi = stackPtr initial-208 :=
    (effect.agrees.read (n:=64) (r:=7) (by simp)).trans state.source
  have dst : b.regValue .rdx = stackPtr initial-176 :=
    (effect.agrees.read (n:=64) (r:=2) (by simp)).trans state.destination
  have bytes : (registerRegion b .rdi 32).HasBytes b.external input := by
    change (MemoryRegion.mk (b.regValue .rdi).toNat 32).HasBytes b.external input
    rw [src]
    apply hasBytes_agrees_apart effect.agrees _ state.inputBytes
    intro address len h
    simp only [pushEffect_components,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with h | h | h
    · cases h
    · cases h
      have push : pushAddr a = stackPtr initial-352 := by
        rw [pushAddr,state.rsp,BitVec.sub_sub]
        rfl
      rw [push]
      exact stack_sub_apart call.stackAvailable.1 (by decide) (by decide) (by decide) (by decide) (by decide)
    · cases h
  exact ⟨b,one,stateB,cp,bytes,src,dst,(callEffect_stack effect).1⟩

/-- Recover the scalar value and caller state from the selected decoder
return at the public-key wrapper's measured call site. -/
theorem decoded_of_readBe [Bindings] {initial b t : RamState} {input : ByteArray} {slices : Array Input}
    (call : ValidCallWithSlices secretKeyPublicKey initial [input] slices)
    (stateB : State initial b 352) (result : ReadBe.Result b t (returnBoundary initial) input)
    (dst : b.regValue .rdx = stackPtr initial-176) (ret : (returnBoundary b).rip = 0x101e2c)
    (hsize : input.size = 32) : DecodedState initial t input := by
  have st := readBe_result_state call stateB result dst
  refine ⟨st,result.rip.trans ret,result.status,?_⟩
  apply nat256At_of_memLoad_limbs
  · simpa only [Arith.uint,Arith.decodeBigEndian,hsize,
      show (256:Nat)^32=2^256 by decide +kernel] using SecretKeyFromBytes.Encoding.octetsToNat_lt input
  · intro i hi
    apply st.allocated
    exact (stack_sub_readable call.stackAvailable.1 (offset:=176) (len:=32)
      (by decide) (by decide)).mem i hi
  · exact dst ▸ result.value

theorem scalar_decode [Bindings] {initial s : RamState} {input : ByteArray} {slices : Array Input}
    (call : ValidCallWithSlices secretKeyPublicKey initial [input] slices)
    (entry : DecoderEntry initial s input) (outside : ¬ InProgram (returnBoundary initial).rip) :
    ∃ t, DecodedState initial t input := by
  obtain ⟨a,state⟩ := decoder_entry call entry outside
  obtain ⟨b,_,stateB,cp,bytes,_,dst,ret⟩ := readBe_entry call outside state
  obtain ⟨t,result⟩ := ReadBe.read_be_correct cp bytes
  exact ⟨t,decoded_of_readBe call stateB result dst ret entry.inputBytes.1⟩

end P256.Proofs.PublicKeyWrapper.Compute.Tag
