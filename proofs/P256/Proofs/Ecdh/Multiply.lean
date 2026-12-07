import P256.Proofs.Ecdh.Interface
import P256.Proofs.Projective.Multiply.Machine.Loop.Correct
import P256.Proofs.Program.CalleeStack
import P256.Proofs.Program.FieldCall.Memory
import P256.Proofs.Projective.Preserve

set_option autoImplicit false

namespace P256.Proofs.Ecdh

open P256.Spec P256.Spec.Program P256.Spec.Program.Routines Prelude
open X86 X86.Machine X86.UserProcess X86Proofs Program ScalarFrame FieldCall
open Projective.Multiply

private theorem table_address (s : RamState) : frameBase s + 248 = stackPtr s - 1808 := by
  simp only [frameBase, BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl

private theorem output_address (s : RamState) : frameBase s + 152 = stackPtr s - 1904 := by
  simp only [frameBase, BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl

private theorem digits_address (s : RamState) : frameBase s + 80 = stackPtr s - 1976 := by
  simp only [frameBase, BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl

structure AtMultiplyLoop [Bindings] (s v : RamState) (b : ReturnBoundary) (d : Nat)
    (point : Standards.SECG.ECC.Curve.Point) : Prop where
  frame : FrameState s v 32 3464 2064
  outReg : v.regValue .rbx = s.regValue .rdi
  src : v.regValue .rsi = stackPtr s-1808
  dst : v.regValue .rdi = stackPtr s-1904
  digitPtr : v.regValue .rcx = stackPtr s-1976
  ret : (returnBoundary v).rip = 0x100340
  pre : Projective.Multiply.Machine.Loop.Pre v b
  table : Projective.Multiply.Machine.Lookup.TableAt v (v.regValue .rsi)
      (Projective.table (ProjectiveWrapper.Decode.projective point))
  digits : Bytes v.external (v.regValue .rcx) 65 (fun i => UInt8.ofBitVec (ProjectiveRadix.digitByte d i))

theorem enter_multiply_loop [bindings : Bindings] {s t : RamState} {boundary : ReturnBoundary}
    {d : Nat} {point : Standards.SECG.ECC.Curve.Point}
    (pre : Pre s boundary) (state : Ready s t d point) :
    ∃ v, Advances boundary 1 t v ∧ AtMultiplyLoop s v boundary d point := by
  obtain ⟨v,run,ready,effect⟩ := scalar_call pre.toCalleePre (by decide) (by decide) state.toFrameState
    0x33b 0x2f10 (by decide) (by decide +kernel) (by decide)
    (inProgram_of_textOffset 0x3250 (by decide)) state.rip
  have frame : FrameState s v 32 3464 2064 :=
    state.toFrameState.after_call pre.toCalleePre (by decide) (by decide) ready effect
  have srcV : v.regValue .rsi = stackPtr s - 1808 :=
    ((effect.agrees.read (n := 64) (r := 6) (by simp)).trans state.source).trans (table_address s)
  have dstV : v.regValue .rdi = stackPtr s - 1904 :=
    ((effect.agrees.read (n := 64) (r := 7) (by simp)).trans state.destination).trans (output_address s)
  have digV : v.regValue .rcx = stackPtr s - 1976 :=
    ((effect.agrees.read (n := 64) (r := 1) (by simp)).trans state.digits).trans (digits_address s)
  have ret : (returnBoundary v).rip = 0x100340 := (callEffect_stack effect).1
  have retIn : InProgram (returnBoundary v).rip :=
    ret ▸ inProgram_of_textOffset 0x340 (by decide)
  have cp : CalleePre v boundary 0x103250 768 96 1400 :=
    CalleePre.of_stack pre.toCalleePre
      (⟨2064,1808,1904,by decide,by decide,by decide,by decide,by decide,by decide,
        .inr (by decide)⟩ : StackCallLayout 3464 768 96 1400)
      frame.bindingsSupported frame.machine frame.directionFlag frame.loaded frame.allocated
      effect.rip frame.rsp srcV dstV retIn
  have dp : CalleePre v boundary 0x103250 65 96 1400 .rcx :=
    CalleePre.of_stack pre.toCalleePre
      (⟨2064,1976,1904,by decide,by decide,by decide,by decide,by decide,by decide,
        .inl (by decide)⟩ : StackCallLayout 3464 65 96 1400)
      frame.bindingsSupported frame.machine frame.directionFlag frame.loaded frame.allocated
      effect.rip frame.rsp digV dstV retIn
  have loopPre : Projective.Multiply.Machine.Loop.Pre v boundary :=
    { cp with
      tableCount := (effect.agrees.read (n := 64) (r := 2) (by simp)).trans state.tableCount
      digitCount := (effect.agrees.read (n := 64) (r := 8) (by simp)).trans state.digitCount
      digitsBounded := dp.inputBounded
      digitsAllocated := dp.inputAllocated
      digitsOutput := dp.separation 0 1 (by decide)
      digitsStack := dp.separation 0 2 (by decide) }
  have tableV : Projective.Multiply.Machine.Lookup.TableAt v (v.regValue .rsi)
      (Projective.table (ProjectiveWrapper.Decode.projective point)) := by
    rw [srcV, ← table_address]
    intro index
    apply (state.table index).of_bytes_eq
    intro i hi
    rw [table_address, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact scalar_call_byte (offset := 1808) (len := 768) (by decide) state.toFrameState effect
      (by decide) (by decide) (by have := index.isLt; omega)
  have digitsV : Bytes v.external (v.regValue .rcx) 65
      (fun i => UInt8.ofBitVec (ProjectiveRadix.digitByte d i)) := by
    rw [digV]
    intro i hi
    apply (scalar_call_byte (offset := 1976) (len := 65) (by decide) state.toFrameState effect
      (by decide) (by decide) hi).trans
    change t.external[stackPtr s - 1976 + BitVec.ofNat 64 i]? = _
    rw [← digits_address]
    exact state.digitBytes i hi
  exact ⟨v,run,frame,(effect.agrees.read (n := 64) (r := 3) (by simp)).trans state.output,
    srcV,dstV,digV,ret,loopPre,tableV,digitsV⟩

theorem finish_multiply_loop [Bindings] {s v u : RamState} {boundary : ReturnBoundary}
    {d : Nat} {point : Standards.SECG.ECC.Curve.Point} (pre : Pre s boundary)
    (entered : AtMultiplyLoop s v boundary d point) (result : CalleeResult v u boundary 96 1400)
    (value : ProjectiveAt u (v.regValue .rdi) (ProjectiveLoop.linearCombination
        (Projective.table (ProjectiveWrapper.Decode.projective point)) (Projective.Multiply.Machine.Loop.Round.digits v))) :
    Multiplied s u (model (ProjectiveWrapper.Decode.projective point) d) := by
  rw [Projective.Multiply.Machine.Loop.linearCombination_eq_model entered.digits] at value
  refine ⟨after_result pre.toCalleePre (frameOffset := 2056) entered.frame result (by decide)
      (stack_result_work_frame pre.toCalleePre (frameOffset := 2056) entered.frame result entered.dst
        (by decide) (by decide) (by decide) (by decide)), result.rip.trans entered.ret,
    (result.calleeSaved .rbx (by simp)).trans entered.outReg, ?_⟩
  rw [entered.dst, ← output_address] at value
  exact value

theorem multiply_correct [bindings : Bindings] {s t : RamState} {boundary : ReturnBoundary}
    {d : Nat} {point : Standards.SECG.ECC.Curve.Point}
    (pre : Pre s boundary) (state : Ready s t d point) :
    ∃ fuel u, Advances boundary fuel t u ∧
      Multiplied s u (model (ProjectiveWrapper.Decode.projective point) d) := by
  obtain ⟨v,one,entered⟩ := enter_multiply_loop pre state
  obtain ⟨u,result,value⟩ := Projective.Multiply.Machine.Loop.loop_correct entered.pre entered.table
  obtain ⟨fuel,run⟩ := result.execution
  exact ⟨1+fuel,u,one.trans run,finish_multiply_loop pre entered result value⟩

end P256.Proofs.Ecdh
