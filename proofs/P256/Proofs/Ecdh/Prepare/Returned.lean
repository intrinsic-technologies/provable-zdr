import P256.Proofs.Ecdh.Prepare.Radix
import P256.Proofs.Ecdh.Prepare.Copy

set_option autoImplicit false
namespace P256.Proofs.Ecdh.Prepare
open P256.Spec P256.Spec.Program P256.Spec.Program.Routines Prelude
open X86 X86.Machine X86.UserProcess X86Proofs Program ScalarFrame FieldCall
open SecretKeyFromBytes.Scalar (Nat256At)
open P256.Proofs.Projective.Multiply

def RadixReturned [Bindings] (s t u : RamState) (d : Nat) : Prop :=
    FrameState s u 32 3464 2056 ∧
      u.RIP = 0x100304 ∧
      Bytes u.external (stackPtr s - 1976) 65
        (fun i => UInt8.ofBitVec (ProjectiveRadix.digitByte d i)) ∧
      (∀ r ∈ [Syntax.Reg.rbx, .rbp, .r12, .r13, .r14, .r15], u.regValue r = t.regValue r) ∧
      (∀ i < 768, u.external[stackPtr s-1040+BitVec.ofNat 64 i]? =
        t.external[stackPtr s-1040+BitVec.ofNat 64 i]?)

theorem radix_returned [Bindings] {s t v u : RamState} {boundary : ReturnBoundary} {d : Nat}
    (pre : CalleePre s boundary 0x100000 32 32 3464)
    (state : FrameState s t 32 3464 2056)
    (effect : (callEffect (fun _ => 0x10b720) 0x100304 t).Holds t v)
    (frame : FrameState s v 32 3464 2064) (vout : v.regValue .rdi = stackPtr s-1976)
    (result : CalleeResult v u boundary 65 136)
    (digits : Bytes u.external (v.regValue .rdi) 65 (fun i => UInt8.ofBitVec (ProjectiveRadix.digitByte d i))) :
    RadixReturned s t u d := by
  have ret : (returnBoundary v).rip = 0x100304 := (callEffect_stack effect).1
  refine ⟨after_result pre (frameOffset := 2056) frame result (by decide)
      (stack_result_work_frame pre (frameOffset := 2056) frame result vout
        (by decide) (by decide) (by decide) (by decide)),
    result.rip.trans ret,vout ▸ digits,?_,?_⟩
  · intro r hr
    apply (result.calleeSaved r hr).trans
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    · exact effect.agrees.read (n := 64) (r := 3) (by simp)
    · exact effect.agrees.read (n := 64) (r := 5) (by simp)
    · exact effect.agrees.read (n := 64) (r := 12) (by simp)
    · exact effect.agrees.read (n := 64) (r := 13) (by simp)
    · exact effect.agrees.read (n := 64) (r := 14) (by simp)
    · exact effect.agrees.read (n := 64) (r := 15) (by simp)
  · intro i hi
    exact (stack_result_byte pre (frameOffset := 2056) frame result vout
      (by decide) (by decide) (offset := 1040) (len := 768)
      (by decide) (by decide) (by decide) hi).trans
      (scalar_call_byte (frameOffset := 2056) (by decide) state effect
        (offset := 1040) (len := 768) (by decide) (by decide) hi)

def CopyReturned [Bindings] (s t u : RamState)  : Prop :=
    FrameState s u 32 3464 2056 ∧
      u.RIP = 0x100322 ∧
      (∀ i < 768, u.external[stackPtr s-1808+BitVec.ofNat 64 i]? =
        t.external[stackPtr s-1040+BitVec.ofNat 64 i]?) ∧
      (∀ r ∈ [Syntax.Reg.rbx, .rbp, .r12, .r13, .r14, .r15],
        u.regValue r = t.regValue r) ∧
      (∀ i < 65, u.external[stackPtr s-1976+BitVec.ofNat 64 i]? =
        t.external[stackPtr s-1976+BitVec.ofNat 64 i]?)

theorem copy_returned [Bindings] {s t v u : RamState} {boundary : ReturnBoundary}
    (pre : CalleePre s boundary 0x100000 32 32 3464)
    (state : FrameState s t 32 3464 2056)
    (effect' : (callEffect (fun _ => 0x11c930) 0x100322 t).Holds t v)
    (frame : FrameState s v 32 3464 2064)
    (sourceE : v.regValue .rsi = stackPtr s-1040) (destinationE : v.regValue .rdi = stackPtr s-1808)
    (result : CalleeResult v u boundary 768 8)
    (copied : ∀ i < 768, u.external[v.regValue .rdi+BitVec.ofNat 64 i]? = v.external[v.regValue .rsi+BitVec.ofNat 64 i]?) :
    CopyReturned s t u := by
  have ret : (returnBoundary v).rip = 0x100322 := (callEffect_stack effect').1
  have memory := stack_result_work_frame (frameOffset := 2056) pre frame result
    destinationE (by decide) (by decide) (by decide) (by decide)
  refine ⟨after_result (frameOffset := 2056) pre frame result (by decide) memory,
    result.rip.trans ret,?_,?_,?_⟩
  · intro i hi
    have h := copied i hi
    rw [sourceE,destinationE] at h
    exact h.trans (scalar_call_byte (by decide) state effect' (by decide) (by decide) hi)
  · intro r hr
    apply (result.calleeSaved r hr).trans
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    · exact effect'.agrees.read (n := 64) (r := 3) (by simp)
    · exact effect'.agrees.read (n := 64) (r := 5) (by simp)
    · exact effect'.agrees.read (n := 64) (r := 12) (by simp)
    · exact effect'.agrees.read (n := 64) (r := 13) (by simp)
    · exact effect'.agrees.read (n := 64) (r := 14) (by simp)
    · exact effect'.agrees.read (n := 64) (r := 15) (by simp)
  · intro i hi
    exact (stack_result_byte (frameOffset := 2056) pre frame result destinationE
      (by decide) (by decide) (by decide) (by decide) (.inr (by decide)) hi).trans
      (scalar_call_byte (by decide) state effect' (by decide) (by decide) hi)

end P256.Proofs.Ecdh.Prepare
