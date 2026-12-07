import ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc.CallerSlice

namespace ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc.AttestationKey
open Spec Spec.Gate LinuxUser X86 X86Proofs CallSetup CryptoBridge Sub.Kept Caller

def pcs : List (BitVec 64) := [0x402f89, 0x402f91, 0x402f94, 0x402f9a, 0x402fa3, 0x402fa9, 0x402fac, 0x402fb6, 0x402fba, 0x402fbd, 0x402fc3, 0x402fcb]

private theorem regular : Regular pcs := by
  intro h s w i u es inv sel hit st
  simp only [pcs, List.mem_cons, List.not_mem_nil, or_false] at hit
  rcases hit with ip | ip | ip | ip | ip | ip | ip | ip | ip | ip | ip | ip
  · exact regularFast Census.F4011a0P07.row402f89 inv sel ip st
  · exact regularFast Census.F4011a0P07.row402f91 inv sel ip st
  · exact regularJump (.jcc32 4 0x2843) (by decide +kernel) (by decide) (by decide) inv sel ip st
  · exact regularFast Census.F4011a0P07.row402f9a inv sel ip st
  · exact regularJump (.jcc32 5 0x2834) (by decide +kernel) (by decide) (by decide) inv sel ip st
  · exact regularFast Census.F4011a0P07.row402fa9 inv sel ip st
  · exact regularFast Census.F4011a0P07.row402fac inv sel ip st
  · exact regularFast Census.F4011a0P07.row402fb6 inv sel ip st
  · exact regularFast Census.F4011a0P07.row402fba inv sel ip st
  · exact regularJump (.jcc32 5 0x281a) (by decide +kernel) (by decide) (by decide) inv sel ip st
  · exact regularFast Census.F4011a0P07.row402fc3 inv sel ip st
  · exact regularFast Census.F4011a0P07.row402fcb inv sel ip st

theorem reached : StraightHistory pcs 0x402f89 0x402fd3 := by
  intro h s w iv sel ip
  apply Caller.history (rest := [0x402f91, 0x402f94, 0x402f9a, 0x402fa3, 0x402fa9, 0x402fac, 0x402fb6, 0x402fba, 0x402fbd, 0x402fc3, 0x402fcb]) _ _ _ _ _ _ (@regular) _ iv sel ip
  · unfold ProtectedInterior
    decide +kernel
  · decide +kernel
  · decide +kernel
  · rfl
  · rfl
  · decide
  · exact List.all_eq_true.mp (show pcs.all (fun a => gateKeepsFrames a.toNat) = true by decide +kernel)


/-- The successful fall-through path reads its length, pointer and comparison
operands from the same memory image seen at the start of the caller block. -/
theorem values {start finish} (tr : Trace pcs start finish) :
    let ptr := memLoad start.external 0x447b10 64
    let len := memLoad start.external 0x447b18 64
    KeptMem start finish ∧
      finish.regValue .rbx = start.regValue .rbx ∧
      finish.regValue .rdi = 0x447b10 ∧ finish.regValue .rsi = 0x447a50 ∧
      ptr ≠ 0 ∧ len = 11 ∧
      (start.regValue .r14 = 0x7461747365747441 →
        memLoad start.external ptr 64 = 0x7461747365747441 ∧
        memLoad start.external (ptr + 3) 64 = 0x6e6f697461747365) := by
  dsimp only
  obtain ⟨s1, op0, tr⟩ := tr.split
  obtain ⟨s2, op1, tr⟩ := tr.split
  obtain ⟨s3, op2, tr⟩ := tr.split
  obtain ⟨s4, op3, tr⟩ := tr.split
  obtain ⟨s5, op4, tr⟩ := tr.split
  obtain ⟨s6, op5, tr⟩ := tr.split
  obtain ⟨s7, op6, tr⟩ := tr.split
  obtain ⟨s8, op7, tr⟩ := tr.split
  obtain ⟨s9, op8, tr⟩ := tr.split
  obtain ⟨s10, op9, tr⟩ := tr.split
  obtain ⟨s11, op10, tr⟩ := tr.split
  obtain ⟨s12, op11, tr⟩ := tr.split
  obtain rfl := tr.done
  have sp := op0.stack (by decide)
  obtain ⟨i0, wr0, fl0, k0, frame0⟩ := op0.fast Census.F4011a0P07.row402f89 [.rax] (fun _ => rfl) (fun _ => rfl)
  have value0 : s1.regValue .rax = memLoad start.external ((0x4479d0) + 0x140) 64 := by
    change s1.regValue .rax = memLoad start.external (start.regValue .rsp + 0x140) 64 at wr0
    simpa only [sp] using wr0
  have mem1 := frame0
  obtain ⟨i1, wr1, fl1, k1, frame1⟩ := op1.fast Census.F4011a0P07.row402f91 [] (fun _ => rfl) (fun _ => rfl)
  have flag1 : (StatusFlags.ofRFLAGS s2.RFLAGS).ZF = (((memLoad start.external ((0x4479d0) + 0x140) 64)) == (0)) := by
    have f : (StatusFlags.ofRFLAGS s2.RFLAGS).ZF = ((s1.regValue .rax &&& s1.regValue .rax) == 0) := fl1.2.2.2.1
    simpa only [value0, BitVec.and_self] using f
  have mem2 := mem1.trans frame1
  obtain ⟨fall2, k2, frame2⟩ := op2.fell 4 0x2843 (by decide +kernel) (by decide) (by decide) op3.pc
  rw [SegC.cond4, flag1] at fall2
  have guard2 : (memLoad start.external ((0x4479d0) + 0x140) 64) ≠ 0 := by simpa using fall2
  have mem3 := mem2.trans frame2
  obtain ⟨i3, wr3, fl3, k3, frame3⟩ := op3.fast Census.F4011a0P07.row402f9a [] (fun _ => rfl) (fun _ => rfl)
  have rsp1 : s1.regValue .rsp = 0x4479d0 := (k0 .rsp (by decide)).trans sp
  have rsp2 : s2.regValue .rsp = 0x4479d0 := (k1 .rsp (by decide)).trans rsp1
  have rsp3 : s3.regValue .rsp = 0x4479d0 := (k2 .rsp).trans rsp2
  have flag3 : (StatusFlags.ofRFLAGS s4.RFLAGS).ZF = ((memLoad start.external ((0x4479d0) + 0x148) 64) == (0xb)) := by
    have f : (StatusFlags.ofRFLAGS s4.RFLAGS).ZF = (cmpSpec (memLoad s3.external (s3.regValue .rsp + 0x148) 64) (0xb)).ZF := fl3.2.2.2.1
    simpa only [rsp3, mem3.load, SegC.cmp_zf] using f
  have mem4 := mem3.trans frame3
  obtain ⟨fall4, k4, frame4⟩ := op4.fell 5 0x2834 (by decide +kernel) (by decide) (by decide) op5.pc
  rw [SegC.cond5, flag3] at fall4
  have guard4 : memLoad start.external ((0x4479d0) + 0x148) 64 = 0xb := by simpa using fall4
  have mem5 := mem4.trans frame4
  obtain ⟨i5, wr5, fl5, k5, frame5⟩ := op5.fast Census.F4011a0P07.row402fa9 [.r14] (fun _ => rfl) (fun _ => rfl)
  have r141 : s1.regValue .r14 = start.regValue .r14 := (k0 .r14 (by decide)).trans (rfl : start.regValue .r14 = _)
  have r142 : s2.regValue .r14 = start.regValue .r14 := (k1 .r14 (by decide)).trans r141
  have r143 : s3.regValue .r14 = start.regValue .r14 := (k2 .r14).trans r142
  have r144 : s4.regValue .r14 = start.regValue .r14 := (k3 .r14 (by decide)).trans r143
  have r145 : s5.regValue .r14 = start.regValue .r14 := (k4 .r14).trans r144
  have rax2 : s2.regValue .rax = memLoad start.external ((0x4479d0) + 0x140) 64 := (k1 .rax (by decide)).trans value0
  have rax3 : s3.regValue .rax = memLoad start.external ((0x4479d0) + 0x140) 64 := (k2 .rax).trans rax2
  have rax4 : s4.regValue .rax = memLoad start.external ((0x4479d0) + 0x140) 64 := (k3 .rax (by decide)).trans rax3
  have rax5 : s5.regValue .rax = memLoad start.external ((0x4479d0) + 0x140) 64 := (k4 .rax).trans rax4
  have value5 : s6.regValue .r14 = ((start.regValue .r14) ^^^ memLoad start.external ((memLoad start.external ((0x4479d0) + 0x140) 64) + 0) 64) := by
    change s6.regValue .r14 = (s5.regValue .r14 ^^^ memLoad s5.external (s5.regValue .rax + 0) 64) at wr5
    simpa only [r145, rax5, mem5.load] using wr5
  have mem6 := mem5.trans frame5
  obtain ⟨i6, wr6, fl6, k6, frame6⟩ := op6.fast Census.F4011a0P07.row402fac [.rcx] (fun _ => rfl) (fun _ => rfl)
  have value6 : s7.regValue .rcx = 0x6e6f697461747365 := by
    change s7.regValue .rcx = 0x6e6f697461747365 at wr6
    exact wr6
  have mem7 := mem6.trans frame6
  obtain ⟨i7, wr7, fl7, k7, frame7⟩ := op7.fast Census.F4011a0P07.row402fb6 [.rcx] (fun _ => rfl) (fun _ => rfl)
  have rax6 : s6.regValue .rax = memLoad start.external ((0x4479d0) + 0x140) 64 := (k5 .rax (by decide)).trans rax5
  have rax7 : s7.regValue .rax = memLoad start.external ((0x4479d0) + 0x140) 64 := (k6 .rax (by decide)).trans rax6
  have value7 : s8.regValue .rcx = ((0x6e6f697461747365) ^^^ memLoad start.external ((memLoad start.external ((0x4479d0) + 0x140) 64) + 0x3) 64) := by
    change s8.regValue .rcx = (s7.regValue .rcx ^^^ memLoad s7.external (s7.regValue .rax + 0x3) 64) at wr7
    simpa only [value6, rax7, mem7.load] using wr7
  have mem8 := mem7.trans frame7
  obtain ⟨i8, wr8, fl8, k8, frame8⟩ := op8.fast Census.F4011a0P07.row402fba [.rcx] (fun _ => rfl) (fun _ => rfl)
  have r147 : s7.regValue .r14 = ((start.regValue .r14) ^^^ memLoad start.external ((memLoad start.external ((0x4479d0) + 0x140) 64) + 0) 64) := (k6 .r14 (by decide)).trans value5
  have r148 : s8.regValue .r14 = ((start.regValue .r14) ^^^ memLoad start.external ((memLoad start.external ((0x4479d0) + 0x140) 64) + 0) 64) := (k7 .r14 (by decide)).trans r147
  have value8 : s9.regValue .rcx = ((((0x6e6f697461747365) ^^^ memLoad start.external ((memLoad start.external ((0x4479d0) + 0x140) 64) + 0x3) 64)) ||| (((start.regValue .r14) ^^^ memLoad start.external ((memLoad start.external ((0x4479d0) + 0x140) 64) + 0) 64))) := by
    change s9.regValue .rcx = (s8.regValue .rcx ||| s8.regValue .r14) at wr8
    simpa only [value7, r148] using wr8
  have flag8 : (StatusFlags.ofRFLAGS s9.RFLAGS).ZF = ((((((0x6e6f697461747365) ^^^ memLoad start.external ((memLoad start.external ((0x4479d0) + 0x140) 64) + 0x3) 64)) ||| (((start.regValue .r14) ^^^ memLoad start.external ((memLoad start.external ((0x4479d0) + 0x140) 64) + 0) 64)))) == (0)) := by
    have f : (StatusFlags.ofRFLAGS s9.RFLAGS).ZF = ((s8.regValue .rcx ||| s8.regValue .r14) == 0) := fl8.2.2.2.1
    simpa only [value7, r148] using f
  have mem9 := mem8.trans frame8
  obtain ⟨fall9, k9, frame9⟩ := op9.fell 5 0x281a (by decide +kernel) (by decide) (by decide) op10.pc
  rw [SegC.cond5, flag8] at fall9
  have guard9 : ((((0x6e6f697461747365) ^^^ memLoad start.external ((memLoad start.external ((0x4479d0) + 0x140) 64) + 0x3) 64)) ||| (((start.regValue .r14) ^^^ memLoad start.external ((memLoad start.external ((0x4479d0) + 0x140) 64) + 0) 64))) = 0 := by simpa using fall9
  have mem10 := mem9.trans frame9
  obtain ⟨i10, wr10, fl10, k10, frame10⟩ := op10.fast Census.F4011a0P07.row402fc3 [.rdi] (fun _ => rfl) (fun _ => rfl)
  have rsp4 : s4.regValue .rsp = 0x4479d0 := (k3 .rsp (by decide)).trans rsp3
  have rsp5 : s5.regValue .rsp = 0x4479d0 := (k4 .rsp).trans rsp4
  have rsp6 : s6.regValue .rsp = 0x4479d0 := (k5 .rsp (by decide)).trans rsp5
  have rsp7 : s7.regValue .rsp = 0x4479d0 := (k6 .rsp (by decide)).trans rsp6
  have rsp8 : s8.regValue .rsp = 0x4479d0 := (k7 .rsp (by decide)).trans rsp7
  have rsp9 : s9.regValue .rsp = 0x4479d0 := (k8 .rsp (by decide)).trans rsp8
  have rsp10 : s10.regValue .rsp = 0x4479d0 := (k9 .rsp).trans rsp9
  have value10 : s11.regValue .rdi = ((0x4479d0) + 0x140) := by
    change s11.regValue .rdi = (s10.regValue .rsp + 0x140) at wr10
    simpa only [rsp10] using wr10
  have mem11 := mem10.trans frame10
  obtain ⟨i11, wr11, fl11, k11, frame11⟩ := op11.fast Census.F4011a0P07.row402fcb [.rsi] (fun _ => rfl) (fun _ => rfl)
  have rsp11 : s11.regValue .rsp = 0x4479d0 := (k10 .rsp (by decide)).trans rsp10
  have value11 : s12.regValue .rsi = ((0x4479d0) + 0x80) := by
    change s12.regValue .rsi = (s11.regValue .rsp + 0x80) at wr11
    simpa only [rsp11] using wr11
  have mem12 := mem11.trans frame11
  have rbx1 : s1.regValue .rbx = start.regValue .rbx := (k0 .rbx (by decide)).trans (rfl : start.regValue .rbx = _)
  have rbx2 : s2.regValue .rbx = start.regValue .rbx := (k1 .rbx (by decide)).trans rbx1
  have rbx3 : s3.regValue .rbx = start.regValue .rbx := (k2 .rbx).trans rbx2
  have rbx4 : s4.regValue .rbx = start.regValue .rbx := (k3 .rbx (by decide)).trans rbx3
  have rbx5 : s5.regValue .rbx = start.regValue .rbx := (k4 .rbx).trans rbx4
  have rbx6 : s6.regValue .rbx = start.regValue .rbx := (k5 .rbx (by decide)).trans rbx5
  have rbx7 : s7.regValue .rbx = start.regValue .rbx := (k6 .rbx (by decide)).trans rbx6
  have rbx8 : s8.regValue .rbx = start.regValue .rbx := (k7 .rbx (by decide)).trans rbx7
  have rbx9 : s9.regValue .rbx = start.regValue .rbx := (k8 .rbx (by decide)).trans rbx8
  have rbx10 : s10.regValue .rbx = start.regValue .rbx := (k9 .rbx).trans rbx9
  have rbx11 : s11.regValue .rbx = start.regValue .rbx := (k10 .rbx (by decide)).trans rbx10
  have rbx12 : s12.regValue .rbx = start.regValue .rbx := (k11 .rbx (by decide)).trans rbx11
  have rdi12 : s12.regValue .rdi = ((0x4479d0) + 0x140) := (k11 .rdi (by decide)).trans value10
  refine ⟨mem12, rbx12, rdi12, value11, guard2, guard4, ?_⟩
  intro head
  rw [head] at guard9
  rw [show ∀ x : BitVec 64, x + 0 = x from BitVec.add_zero] at guard9
  let ptr := memLoad start.external 0x447b10 64
  change ((0x6e6f697461747365 ^^^ memLoad start.external (ptr + 3) 64) |||
    (0x7461747365747441 ^^^ memLoad start.external ptr 64)) = 0 at guard9
  change memLoad start.external ptr 64 = _ ∧ memLoad start.external (ptr + 3) 64 = _
  obtain ⟨tail,front⟩ := BitVec.or_eq_zero_iff.mp guard9
  exact ⟨(BitVec.xor_eq_zero_iff.mp front).symm, (BitVec.xor_eq_zero_iff.mp tail).symm⟩

end ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc.AttestationKey
