import P256.Proofs.EcdhWrapper.Peer.Padded

set_option autoImplicit false

namespace P256.Proofs.EcdhWrapper.Peer.Pad
open P256.Spec P256.Spec.Program P256.Spec.Program.Routines P256.Proofs.Program
open Prelude X86 X86.Machine X86.UserProcess X86Proofs

/-- Both padding calls preserve the peer descriptor, scalar, output arguments, and return frame.
The argument setup executes from `s` to `a`, its CALL pushes the return word in `c`,
and the callee returns in `u`. -/
theorem returned [bindings : Bindings] {initial s a c u : RamState} {secret peer : ByteArray}
    {slices : Array Input} {addr pc target ret : BitVec 64} {offset count : Nat}
    (call : ValidCallWithSlices ecdhDiffieHellman initial [secret,peer] slices)
    (entry : InputFrame initial s secret peer addr pc)
    (setup : AgreesExcept [.reg 0,.reg 2,.reg 7,.reg 6,.flags,.rip] s a)
    (effect : (callEffect (fun _ => target) ret a).Holds a c)
    (dst : c.regValue .rdi = stackPtr initial-BitVec.ofNat 64 offset)
    (fits : count+264 ≤ offset) (slots : offset+8 ≤ 464)
    (result : CalleeResult c u (returnBoundary initial) count 0) :
    InputFrame initial u secret peer addr ret := by
  obtain ⟨_,_,_,_,grow,_,sp,src,len,ptr,scalar,frame,saved,ra,out,cap,mx,fp⟩ := entry
  have stack : Stack.Valid initial 4104 := call.stackAvailable.1
  have stackA : stackPtr a = stackPtr initial-504 := (setup.read (n := 64) (r := 4) (by simp)).trans sp
  have mem := setup.external (by simp [Component.Covers])
  have workFrame : MemoryWriteFrame s u #v[work initial] := memoryWriteFrame_trans
    (by intro x _; rw [mem]) (result_memory stack stackA effect dst (by omega) fits result)
  have upper (j : Nat) (hj : j ≤ 264) := upper_read (n := 64) stack workFrame hj (by omega)
  have arg (j : Nat) (hj : j = 464 ∨ j = 472) :
      memLoad u.external (stackPtr initial-BitVec.ofNat 64 j) 64 =
        memLoad s.external (stackPtr initial-BitVec.ofNat 64 j) 64 := by
    simpa only [mem] using result_word (offset := j) stack stackA effect dst result (by omega) (by omega)
  have regs := Sec1.Decode.Prepare.memory_callee_saved effect result
  refine ⟨result.bindingsSupported,result.machine,result.directionFlag,result.loaded,
    fun x hx => result.allocated x (effect.agrees.grow x (setup.grow x (grow x hx))),
    result.rip.trans (callEffect_stack effect).1,?_,
    (regs .r12 (by simp)).trans ((setup.read (n := 64) (r := 12) (by simp)).trans src),
    (regs .rbp (by simp)).trans ((setup.read (n := 64) (r := 5) (by simp)).trans len),ptr,
    scalar_after_padding stack workFrame scalar,memoryWriteFrame_trans frame (wrapper_memory call workFrame),
    ?_,?_,(arg 472 (.inr rfl)).trans out,(arg 464 (.inl rfl)).trans cap,
    result.mxcsr.trans ((effect.agrees.mxcsr (by simp)).trans ((setup.mxcsr (by simp)).trans mx)),
    result.fp87.trans ((effect.agrees.fcw (by simp)).trans ((setup.fcw (by simp)).trans fp))⟩
  · have rs : stackPtr u = stackPtr c + 8 := result.rsp
    have pushed : stackPtr c = pushAddr a := effect.writes.1
    rw [rs,pushed,pushAddr,BitVec.sub_add_cancel,stackA]
  · intro reg member
    have limit : reg.2 ≤ 264 := by
      simp only [savedRegisters,List.mem_cons,List.not_mem_nil,or_false] at member
      rcases member with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    exact (upper reg.2 limit).trans (saved reg member)
  · have same := upper 0 (by decide)
    simp only [BitVec.sub_zero] at same
    exact same.trans ra

end P256.Proofs.EcdhWrapper.Peer.Pad
