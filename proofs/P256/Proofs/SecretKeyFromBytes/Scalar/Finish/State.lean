import P256.Proofs.SecretKeyWrapper.DecoderPre
import P256.Proofs.SecretKeyFromBytes.Scalar.Representation
import P256.Proofs.SecretKeyFromBytes.Model

set_option autoImplicit false

namespace P256.Proofs.SecretKeyFromBytes.Scalar

open P256.Spec P256.Spec.Program P256.Spec.Program.Routines P256.Proofs.Program
open P256.Proofs.SecretKeyWrapper
open Prelude X86 X86.Machine X86.UserProcess X86Proofs

namespace Finish

structure Stage [Bindings] (initial t : RamState) : Prop extends InlineState initial t where
  execution : ∃ fuel, Advances (returnBoundary initial) fuel initial t

theorem Stage.after [Bindings] {initial s t : RamState} {input : ByteArray}
    {cs : List Component} {fuel : Nat}
    (hcall : ValidCall secretKeyFromBytes initial [input]) (state : Stage initial s)
    (run : Advances (returnBoundary initial) fuel s t) (ready : ReadyToStep t)
    (agrees : AgreesExcept cs s t) (writes : WritesWithin cs #v[inlineWorkRegion initial])
    (rsp : stackPtr t = stackPtr initial-216)
    (rbx : .reg 3 ∉ cs) (r14 : .reg 14 ∉ cs)
    (df : Component.df ∉ cs := by component_not_mem) : Stage initial t := by
  obtain ⟨slices,call⟩ := hcall
  have hs : Stack.Valid initial 560 := call.stackAvailable.1
  have memory := agrees.memoryWriteFrame writes
  have total := memoryWriteFrame_trans state.frame (inline_work_frame hs memory)
  obtain ⟨n,hn⟩ := state.execution
  refine ⟨⟨bindingsSupported_of_ready_agrees state.bindingsSupported ready agrees,
    supportedMachine_of_ready_agrees state.machine ready agrees,
    wrapper_frame_loaded call call.programLoaded total,
    agrees.directionFlagClear df state.directionFlag,rsp,
    (agrees.read (n:=64) rbx).trans state.output,
    (agrees.read (n:=64) r14).trans state.capacity,?_,?_,
    fun a ha => agrees.grow a (state.allocated a ha),total⟩,⟨n+fuel,hn.trans run⟩⟩
  · intro e he
    have bound : e.2 ≤ 48 := by
      simp only [savedRegisters,List.mem_cons,List.not_mem_nil,or_false] at he
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    exact (inline_work_read hs memory bound).trans (state.saved e he)
  · have h := inline_work_read hs memory (off:=0) (by decide)
    simp only [BitVec.sub_zero] at h
    exact h.trans state.returnAddress

theorem Stage.after_registers [Bindings] {initial s t : RamState} {input : ByteArray}
    {cs : List Component} {fuel : Nat}
    (hcall : ValidCall secretKeyFromBytes initial [input]) (state : Stage initial s)
    (run : Advances (returnBoundary initial) fuel s t) (ready : ReadyToStep t)
    (agrees : AgreesExcept cs s t) (memory : ∀ c ∈ cs, ∀ a, ¬c.Covers a)
    (rsp : .reg 4 ∉ cs) (rbx : .reg 3 ∉ cs) (r14 : .reg 14 ∉ cs)
    (df : Component.df ∉ cs := by component_not_mem) : Stage initial t :=
  state.after hcall run ready agrees (by intro c hc a ha; exact (memory c hc a ha).elim)
    ((agrees.read (n:=64) rsp).trans state.rsp) rbx r14 df

structure PreparedState [Bindings] (initial t : RamState) (d : Nat) : Prop extends Stage initial t where
  rip : t.RIP = 0x101bf5
  rdi : t.regValue .rdi = stackPtr t+104
  rdx : t.regValue .rdx = stackPtr t
  rsi : t.regValue .rsi = 4
  rcx : t.regValue .rcx = 4
  scalar : Nat256At t (stackPtr t+104) d
  zero : Nat256At t (stackPtr t) 0
  limb0 : t.regValue .r15 = BitVec.ofNat 64 d
  limb1 : t.regValue .r12 = BitVec.ofNat 64 (d/2^64)
  limb2 : t.regValue .r13 = BitVec.ofNat 64 (d/2^128)
  limb3 : t.regValue .rbp = BitVec.ofNat 64 (d/2^192)

structure CheckedState [Bindings] (initial t : RamState) (d : Nat) : Prop extends Stage initial t where
  rip : t.RIP = 0x101c04
  zero : t.regValue .rax = if d=0 then 1 else 0
  limb0 : t.regValue .r15 = BitVec.ofNat 64 d
  limb1 : t.regValue .r12 = BitVec.ofNat 64 (d/2^64)
  limb2 : t.regValue .r13 = BitVec.ofNat 64 (d/2^128)
  limb3 : t.regValue .rbp = BitVec.ofNat 64 (d/2^192)

end Finish

structure ComparedState [Bindings] (initial t : RamState) (input : ByteArray) : Prop extends
    Finish.Stage initial t where
  rip : t.RIP = 0x101ba0
  valid : t.regValue .rdi = if Arith.uint input < Operations.domain.n then 1 else 0
  limb0 : t.regValue .r15 = BitVec.ofNat 64 (Arith.uint input)
  limb1 : t.regValue .r12 = BitVec.ofNat 64 (Arith.uint input/2^64)
  limb2 : t.regValue .r13 = BitVec.ofNat 64 (Arith.uint input/2^128)
  limb3 : t.regValue .rbp = BitVec.ofNat 64 (Arith.uint input/2^192)

end P256.Proofs.SecretKeyFromBytes.Scalar
