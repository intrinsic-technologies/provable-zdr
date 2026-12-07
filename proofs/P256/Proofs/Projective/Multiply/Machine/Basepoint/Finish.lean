import P256.Proofs.Projective.Multiply.Machine.Basepoint.Prepared
import P256.Proofs.Projective.Multiply.Machine.Basepoint.Registers
import P256.Proofs.Projective.Multiply.Machine.Basepoint.Finish.RadixArgs
import P256.Proofs.Projective.Multiply.Machine.Basepoint.Finish.Radix
import P256.Proofs.Projective.Multiply.Machine.Basepoint.Finish.CopyArgs
import P256.Proofs.Projective.Multiply.Machine.Basepoint.Finish.Copy
import P256.Proofs.Projective.Multiply.Machine.Basepoint.Finish.MultiplyArgs
import P256.Proofs.Projective.Preserve

set_option autoImplicit false

namespace P256.Proofs.Projective.Multiply.Machine.Basepoint

open P256.Spec P256.Spec.Program P256.Spec.Program.Routines Prelude
open X86 X86.Machine X86.UserProcess X86Proofs Program ScalarFrame Finish

inductive FinishRegisterBlock where
  | radixArgs | copyArgs | multiplyArgs

def FinishRegisterBlock.span : FinishRegisterBlock → BitVec 64 × BitVec 64 × Nat
  | .radixArgs => (0x10e907,0x10e915,3)
  | .copyArgs => (0x10e91a,0x10e932,4)
  | .multiplyArgs => (0x10e938,0x10e94e,5)

/-- Execution through the two helper calls following construction of the basepoint table. -/
structure FinishTracking [Bindings] (s : RamState) (boundary : ReturnBoundary) (d : Nat)
    (atState : Nat → RamState → Prop) : Prop where
  registers : ∀ (block : FinishRegisterBlock) {tick t u}, atState tick t →
    t.RIP = block.span.1 → Advances boundary block.span.2.2 t u → u.RIP = block.span.2.1 →
    atState (tick+block.span.2.2) u
  radix {tick t} (atCall : atState tick t)
    (pre : CalleePre s boundary 0x10e6f0 32 65 3352)
    (state : FrameState s t 65 3352 1944) (rip : t.RIP = 0x10e915)
    (source : t.regValue .rsi = s.regValue .rsi)
    (destination : t.regValue .rdi = stackPtr s - 1784)
    (scalar : SecretKeyFromBytes.Scalar.Nat256At t (s.regValue .rsi) d) :
    ∃ fuel u, Advances boundary fuel t u ∧ atState (tick+fuel) u ∧ FrameState s u 65 3352 1944 ∧
      u.RIP = 0x10e91a ∧
      Bytes u.external (stackPtr s - 1784) 65
        (fun i => UInt8.ofBitVec (ProjectiveRadix.digitByte d i)) ∧
      (∀ r ∈ [Syntax.Reg.rbx, .rbp, .r12, .r13, .r14, .r15], u.regValue r = t.regValue r) ∧
      (∀ i < 768, u.external[stackPtr s-1680+BitVec.ofNat 64 i]? =
        t.external[stackPtr s-1680+BitVec.ofNat 64 i]?)
  copy {tick t} (atCall : atState tick t)
    (pre : CalleePre s boundary 0x10e6f0 32 65 3352)
    (state : FrameState s t 65 3352 1944) (rip : t.RIP = 0x10e932)
    (source : t.regValue .rsi = stackPtr s-1680)
    (destination : t.regValue .rdi = stackPtr s-912) (count : t.regValue .rdx = 768) :
    ∃ fuel u, Advances boundary fuel t u ∧ atState (tick+fuel) u ∧ FrameState s u 65 3352 1944 ∧
      u.RIP = 0x10e938 ∧
      (∀ i < 768, u.external[stackPtr s-912+BitVec.ofNat 64 i]? =
        t.external[stackPtr s-1680+BitVec.ofNat 64 i]?) ∧
      (∀ r ∈ [Syntax.Reg.rbx, .rbp, .r12, .r13, .r14, .r15],
        u.regValue r = t.regValue r) ∧
      (∀ i < 65, u.external[stackPtr s-1784+BitVec.ofNat 64 i]? =
        t.external[stackPtr s-1784+BitVec.ofNat 64 i]?)

theorem FinishTracking.raw [Bindings] {s : RamState} {boundary : ReturnBoundary} {d : Nat} :
    FinishTracking s boundary d (fun _ _ => True) where
  registers := by intros; trivial
  radix := by
    intro tick t _ pre state rip si di scalar
    obtain ⟨n,u,run,post⟩ := radix_call pre state rip si di scalar
    exact ⟨n,u,run,trivial,post⟩
  copy := by
    intro tick t _ pre state rip si di count
    obtain ⟨n,u,run,post⟩ := copy_call pre state rip si di count
    exact ⟨n,u,run,trivial,post⟩

theorem finish_tracked [Bindings] {s t : RamState} {boundary : ReturnBoundary} {d : Nat}
    {atState : Nat → RamState → Prop} {tick : Nat} (tracks : FinishTracking s boundary d atState)
    (atEntry : atState tick t) (pre : CalleePre s boundary 0x10e6f0 32 65 3352)
    (prepared : Prepared s t boundary)
    (scalar : SecretKeyFromBytes.Scalar.Nat256At s (s.regValue .rsi) d) :
    ∃ fuel u, Advances boundary fuel t u ∧ atState (tick+fuel) u ∧ Ready s u boundary d := by
  obtain ⟨a,runA,stA,effA⟩ := radixArgs_correct_counted pre prepared.toFrameState prepared.rip
  have atA := tracks.registers .radixArgs atEntry prepared.rip runA effA.rip
  have memoryA : a.external = t.external := effA.agrees.external (by
    simp [radixArgsEffect,Effect.components,Component.Covers])
  have r14A : a.regValue .r14 = stackPtr s-1784 := by
    have h : a.regValue .r14 = stackPtr t+160 := effA.writes.1
    exact h.trans (scalar_stack_address prepared.rsp (by decide) (by decide))
  have dstA : a.regValue .rdi = stackPtr s-1784 := by
    have h : a.regValue .rdi = stackPtr t+160 := effA.writes.2.1
    exact h.trans (scalar_stack_address prepared.rsp (by decide) (by decide))
  have srcA : a.regValue .rsi = s.regValue .rsi := effA.writes.2.2.trans prepared.scalar
  obtain ⟨m,b,runB,atB,stB,ripB,digitsB,savedB,tableB⟩ := tracks.radix atA pre stA effA.rip
    srcA dstA (scalar_of_frame pre stA.frame scalar)
  have r14B : b.regValue .r14 = stackPtr s-1784 :=
    (savedB .r14 (by simp)).trans r14A
  obtain ⟨c,runC,stC,effC⟩ := copyArgs_correct_counted pre stB ripB
  have atC := tracks.registers .copyArgs atB ripB runC effC.rip
  have memoryC : c.external = b.external := effC.agrees.external (by
    simp [copyArgsEffect,Effect.components,Component.Covers])
  have r15C : c.regValue .r15 = stackPtr s-912 := by
    have h : c.regValue .r15 = stackPtr b+1032 := effC.writes.1
    exact h.trans (scalar_stack_address stB.rsp (by decide) (by decide))
  have dstC : c.regValue .rdi = stackPtr s-912 := by
    have h : c.regValue .rdi = stackPtr b+1032 := effC.writes.2.2.1
    exact h.trans (scalar_stack_address stB.rsp (by decide) (by decide))
  have srcC : c.regValue .rsi = stackPtr s-1680 := by
    have h : c.regValue .rsi = stackPtr b+264 := effC.writes.2.2.2
    exact h.trans (scalar_stack_address stB.rsp (by decide) (by decide))
  obtain ⟨l,e,runE,atE,stE,ripE,tableE,savedE,digitsE⟩ :=
    tracks.copy atC pre stC effC.rip srcC dstC effC.writes.2.1
  obtain ⟨u,runU,stU,effU⟩ := multiplyArgs_correct_counted pre stE ripE
  have atU := tracks.registers .multiplyArgs atE ripE runU effU.rip
  have memoryU : u.external = e.external := effU.agrees.external (by
    simp [multiplyArgsEffect,Effect.components,Component.Covers])
  let count := 3+m+4+l+5
  have executed : Advances boundary count t u := (((runA.trans runB).trans runC).trans runE).trans runU
  refine ⟨count,u,executed,by simpa only [FinishRegisterBlock.span,count,Nat.add_assoc] using atU,stU,?_,effU.rip,?_,?_,effU.writes.2.2.2.1.trans
    ((savedE .r15 (by simp)).trans r15C),effU.writes.2.1,?_,effU.writes.2.2.1,?_,?_⟩
  · obtain ⟨fuel,run⟩ := prepared.execution
    exact ⟨fuel+count,run.trans executed⟩
  · exact ((effU.agrees.read (n := 64) (r := 3)
      (by simp [multiplyArgsEffect,Effect.components])).trans
      ((savedE .rbx (by simp)).trans
        ((effC.agrees.read (n := 64) (r := 3)
          (by simp [copyArgsEffect,Effect.components])).trans
          ((savedB .rbx (by simp)).trans
            ((effA.agrees.read (n := 64) (r := 3)
              (by simp [radixArgsEffect,Effect.components])).trans prepared.output)))))
  · have h : u.regValue .rdi = stackPtr e+64 := effU.writes.1
    exact h.trans (scalar_stack_address stE.rsp (by decide) (by decide))
  · exact effU.writes.2.2.2.2.trans ((savedE .r14 (by simp)).trans
      ((effC.agrees.read (n := 64) (r := 14)
        (by simp [copyArgsEffect,Effect.components])).trans r14B))
  · intro index
    apply (prepared.table index).of_bytes_eq
    intro i hi
    rw [memoryU,BitVec.add_assoc,← BitVec.ofNat_add,
      tableE _ (by have := index.isLt; omega),memoryC,
      tableB _ (by have := index.isLt; omega),memoryA]
    rw [BitVec.add_assoc,← BitVec.ofNat_add]
  · intro i hi
    rw [memoryU,digitsE i hi,memoryC]
    exact digitsB i hi

theorem finish [Bindings] {s t : RamState} {boundary : ReturnBoundary} {d : Nat}
    (pre : CalleePre s boundary 0x10e6f0 32 65 3352)
    (prepared : Prepared s t boundary)
    (scalar : SecretKeyFromBytes.Scalar.Nat256At s (s.regValue .rsi) d) :
    ∃ u, Ready s u boundary d := by
  obtain ⟨_,u,_,_,ready⟩ := finish_tracked (tick := 0) FinishTracking.raw trivial pre prepared scalar
  exact ⟨u,ready⟩

end P256.Proofs.Projective.Multiply.Machine.Basepoint
