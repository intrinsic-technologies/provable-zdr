import P256.Proofs.SecretKeyFromBytes.Scalar.Representation
import P256.Proofs.SecretKeyFromBytes.Scalar.ReadBeCall
import P256.Proofs.SecretKeyFromBytes.Encoding
import P256.Proofs.ReadBe.Interface

set_option autoImplicit false

namespace P256.Proofs.SecretKeyFromBytes.Scalar

open P256.Spec P256.Spec.Program P256.Spec.Program.Routines P256.Proofs.Program
open P256.Proofs.SecretKeyWrapper
open Prelude X86 X86.Machine X86.UserProcess X86Proofs

structure DecodedState [Bindings] (initial t : RamState) (input : ByteArray) : Prop extends
    InlineState initial t where
  execution : ∃ fuel, Advances (returnBoundary initial) fuel initial t
  rip : t.RIP = 0x101ae5
  status : (Operand.reg 0 : Operand 8).read t = 255
  value : Nat256At t (stackPtr initial-176) (Arith.uint input)
  inputSize : input.size = 32

/-- The measured ReadBe CALL pushes its real continuation and passes the two
stack slots established by scalar_entry. -/
theorem readBe_entry [bindings : Bindings] {initial a : RamState} {input : ByteArray}
    (hc : ValidCall secretKeyFromBytes initial [input])
    (hb : MachineRamUnitStrideDecodable bindings initial)
    (hm : SupportedIntegerMachineState bindings.processor initial)
    (state : EntryState initial a input) :
    ∃ b, Advances (returnBoundary initial) 1 a b ∧
      (callEffect (fun _ => 0x119090) 0x101ae5 a).Holds a b ∧ ReadBe.Pre b (returnBoundary initial) ∧
      (registerRegion b .rdi 32).HasBytes b.external input ∧
      b.regValue .rdi = stackPtr initial - 144 ∧ b.regValue .rdx = stackPtr initial - 176 := by
  obtain ⟨slices,call⟩ := hc
  have hc : ValidCall secretKeyFromBytes initial [input] := ⟨slices,call⟩
  have target : branchTarget (Extracted.textAddress+BitVec.ofNat 64 0x1ae0) 5
      ((0x175ab : BitVec 32).signExtend 64) = 0x119090 := by decide +kernel
  obtain ⟨b,runB,readyB,loadedB,ef,_⟩ := call_rel32_exists call.stackAvailable.1
    (call_stack_avoids call) (outer_boundary call hm hb)
    (readyToStep state.machine state.bindingsSupported) state.loaded state.allocated
    216 0x1ae0 0x175ab state.rsp state.rip (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)
    (by rw [target]; exact inProgram_of_textOffset 0x19090 (by decide))
  have effect : (callEffect (fun _ => 0x119090) 0x101ae5 a).Holds a b := by
    change (callEffect (fun _ => branchTarget (Extracted.textAddress+BitVec.ofNat 64 0x1ae0)
      5 ((0x175ab : BitVec 32).signExtend 64)) 0x101ae5 a).Holds a b at ef
    rwa [target] at ef
  have cp := readBe_pre hc hb hm state readyB loadedB effect
  have src : b.regValue .rdi = stackPtr initial-144 :=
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
      have push : pushAddr a = stackPtr initial-224 := by
        rw [pushAddr,state.rsp,BitVec.sub_sub]
        rfl
      rw [push]
      exact stack_sub_apart call.stackAvailable.1 (by decide) (by decide) (by decide) (by decide) (by decide)
    · cases h
  exact ⟨b,runB,effect,cp,bytes,src,dst⟩

/-- Recover the scalar value and caller frame on the same raw return used
by a physical decoder trace. -/
theorem decoded_after_return [bindings : Bindings] {initial a b u : RamState} {input : ByteArray}
    (hc : ValidCall secretKeyFromBytes initial [input]) (state : EntryState initial a input)
    (effect : (callEffect (fun _ => 0x119090) 0x101ae5 a).Holds a b)
    (result : ReadBe.Result b u (returnBoundary initial) input)
    (run : ∃ fuel, Advances (returnBoundary initial) fuel initial u) (size : input.size = 32) :
    DecodedState initial u input := by
  have st := readBe_result_state hc state effect result
  have ret : (returnBoundary b).rip = 0x101ae5 := (callEffect_stack effect).1
  have dst : b.regValue .rdx = stackPtr initial - 176 :=
    (effect.agrees.read (n := 64) (r := 2) (by simp)).trans state.destination
  obtain ⟨_,call⟩ := hc
  refine ⟨st,run,result.rip.trans ret,result.status,?_,size⟩
  apply nat256At_of_memLoad_limbs
  · have hsize : input.size=32 := size
    simpa only [Arith.uint,Arith.decodeBigEndian,hsize,
      show (256:Nat)^32=2^256 by decide +kernel] using Encoding.octetsToNat_lt input
  · intro i hi
    apply st.allocated
    exact (stack_sub_readable call.stackAvailable.1 (offset:=176) (len:=32)
      (by decide) (by decide)).mem i hi
  · exact dst ▸ result.value

theorem scalar_decode_of_readbe [bindings : Bindings] {initial s : RamState} {input : ByteArray}
    (hc : ValidCall secretKeyFromBytes initial [input])
    (hb : MachineRamUnitStrideDecodable bindings initial)
    (hm : SupportedIntegerMachineState bindings.processor initial)
    (entry : InlineEntry initial s input)
    (readBe : ∀ (r : RamState) (boundary : ReturnBoundary) (bytes : ByteArray),
      ReadBe.Pre r boundary → (registerRegion r .rdi 32).HasBytes r.external bytes →
      ∃ u, ReadBe.Result r u boundary bytes) : ∃ t, DecodedState initial t input := by
  obtain ⟨a,state⟩ := scalar_entry hc hb hm entry
  obtain ⟨slices,call⟩ := hc
  have hc : ValidCall secretKeyFromBytes initial [input] := ⟨slices,call⟩
  obtain ⟨b,runB,effect,cp,bytes,_,dst⟩ := readBe_entry hc hb hm state
  obtain ⟨t,result⟩ := readBe b (returnBoundary initial) input cp bytes
  obtain ⟨n,runA⟩ := state.execution
  obtain ⟨m,runT⟩ := result.execution
  exact ⟨t,decoded_after_return hc state effect result ⟨n+1+m,(runA.trans runB).trans runT⟩ entry.inputBytes.1⟩

end P256.Proofs.SecretKeyFromBytes.Scalar
