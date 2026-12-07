import ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc.CallerSlice

namespace ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc.DocumentSlice
open Spec Spec.Gate LinuxUser X86 X86Proofs CallSetup CryptoBridge Sub.Kept Caller

def pcs : List (BitVec 64) := [0x403052, 0x40305a, 0x40305d, 0x403063, 0x40306b, 0x403073, 0x403079, 0x403081, 0x403084, 0x40308a, 0x403090, 0x403097]

private theorem regular : Regular pcs := by
  intro h s w i u es inv sel hit st
  simp only [pcs, List.mem_cons, List.not_mem_nil, or_false] at hit
  rcases hit with ip | ip | ip | ip | ip | ip | ip | ip | ip | ip | ip | ip
  · exact regularFast Census.F4011a0P07.row403052 inv sel ip st
  · exact regularFast Census.F4011a0P07.row40305a inv sel ip st
  · exact regularJump (.jcc32 4 0x277a) (by decide +kernel) (by decide) (by decide) inv sel ip st
  · exact regularFast Census.F4011a0P07.row403063 inv sel ip st
  · exact regularFast Census.F4011a0P07.row40306b inv sel ip st
  · exact regularJump (.jcc32 5 0x2764) (by decide +kernel) (by decide) (by decide) inv sel ip st
  · exact regularFast Census.F4011a0P07.row403079 inv sel ip st
  · exact regularFast Census.F4011a0P07.row403081 inv sel ip st
  · exact regularFast Census.F4011a0P07.row403084 inv sel ip st
  · exact regularJump (.jcc32 3 0x2d79) (by decide +kernel) (by decide) (by decide) inv sel ip st
  · exact regularFast Census.F4011a0P07.row403090 inv sel ip st
  · exact regularFast Census.F4011a0P07.row403097 inv sel ip st

theorem reached : StraightHistory pcs 0x403052 0x40309a := by
  intro h s w iv sel ip
  apply Caller.history (rest := [0x40305a, 0x40305d, 0x403063, 0x40306b, 0x403073, 0x403079, 0x403081, 0x403084, 0x40308a, 0x403090, 0x403097]) _ _ _ _ _ _ (@regular) _ iv sel ip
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
      finish.regValue .rdi = start.regValue .rbx + 0x1030a9 ∧
      ptr ≠ 0 ∧ finish.regValue .rsi = ptr ∧
      memLoad start.external 0x447a60 64 = memLoad start.external 0x447a58 64 ∧
      len.toNat < 0x363a ∧ finish.regValue .r14 = len ∧ finish.regValue .rdx = len := by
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
  obtain ⟨i0, wr0, fl0, k0, frame0⟩ := op0.fast Census.F4011a0P07.row403052 [.rsi] (fun _ => rfl) (fun _ => rfl)
  have value0 : s1.regValue .rsi = memLoad start.external ((0x4479d0) + 0x140) 64 := by
    change s1.regValue .rsi = memLoad start.external (start.regValue .rsp + 0x140) 64 at wr0
    simpa only [sp] using wr0
  have mem1 := frame0
  obtain ⟨i1, wr1, fl1, k1, frame1⟩ := op1.fast Census.F4011a0P07.row40305a [] (fun _ => rfl) (fun _ => rfl)
  have flag1 : (StatusFlags.ofRFLAGS s2.RFLAGS).ZF = (((memLoad start.external ((0x4479d0) + 0x140) 64)) == (0)) := by
    have f : (StatusFlags.ofRFLAGS s2.RFLAGS).ZF = ((s1.regValue .rsi &&& s1.regValue .rsi) == 0) := fl1.2.2.2.1
    simpa only [value0, BitVec.and_self] using f
  have mem2 := mem1.trans frame1
  obtain ⟨fall2, k2, frame2⟩ := op2.fell 4 0x277a (by decide +kernel) (by decide) (by decide) op3.pc
  rw [SegC.cond4, flag1] at fall2
  have guard2 : (memLoad start.external ((0x4479d0) + 0x140) 64) ≠ 0 := by simpa using fall2
  have mem3 := mem2.trans frame2
  obtain ⟨i3, wr3, fl3, k3, frame3⟩ := op3.fast Census.F4011a0P07.row403063 [.rax] (fun _ => rfl) (fun _ => rfl)
  have rsp1 : s1.regValue .rsp = 0x4479d0 := (k0 .rsp (by decide)).trans sp
  have rsp2 : s2.regValue .rsp = 0x4479d0 := (k1 .rsp (by decide)).trans rsp1
  have rsp3 : s3.regValue .rsp = 0x4479d0 := (k2 .rsp).trans rsp2
  have value3 : s4.regValue .rax = memLoad start.external ((0x4479d0) + 0x90) 64 := by
    change s4.regValue .rax = memLoad s3.external (s3.regValue .rsp + 0x90) 64 at wr3
    simpa only [rsp3, mem3.load] using wr3
  have mem4 := mem3.trans frame3
  obtain ⟨i4, wr4, fl4, k4, frame4⟩ := op4.fast Census.F4011a0P07.row40306b [] (fun _ => rfl) (fun _ => rfl)
  have rsp4 : s4.regValue .rsp = 0x4479d0 := (k3 .rsp (by decide)).trans rsp3
  have flag4 : (StatusFlags.ofRFLAGS s5.RFLAGS).ZF = (((memLoad start.external ((0x4479d0) + 0x90) 64)) == (memLoad start.external ((0x4479d0) + 0x88) 64)) := by
    have f : (StatusFlags.ofRFLAGS s5.RFLAGS).ZF = (cmpSpec (s4.regValue .rax) (memLoad s4.external (s4.regValue .rsp + 0x88) 64)).ZF := fl4.2.2.2.1
    simpa only [value3, rsp4, mem4.load, SegC.cmp_zf] using f
  have mem5 := mem4.trans frame4
  obtain ⟨fall5, k5, frame5⟩ := op5.fell 5 0x2764 (by decide +kernel) (by decide) (by decide) op6.pc
  rw [SegC.cond5, flag4] at fall5
  have guard5 : (memLoad start.external ((0x4479d0) + 0x90) 64) = memLoad start.external ((0x4479d0) + 0x88) 64 := by simpa using fall5
  have mem6 := mem5.trans frame5
  obtain ⟨i6, wr6, fl6, k6, frame6⟩ := op6.fast Census.F4011a0P07.row403079 [.rax] (fun _ => rfl) (fun _ => rfl)
  have rsp5 : s5.regValue .rsp = 0x4479d0 := (k4 .rsp (by decide)).trans rsp4
  have rsp6 : s6.regValue .rsp = 0x4479d0 := (k5 .rsp).trans rsp5
  have value6 : s7.regValue .rax = memLoad start.external ((0x4479d0) + 0x148) 64 := by
    change s7.regValue .rax = memLoad s6.external (s6.regValue .rsp + 0x148) 64 at wr6
    simpa only [rsp6, mem6.load] using wr6
  have mem7 := mem6.trans frame6
  obtain ⟨i7, wr7, fl7, k7, frame7⟩ := op7.fast Census.F4011a0P07.row403081 [.r14] (fun _ => rfl) (fun _ => rfl)
  have value7 : s8.regValue .r14 = (memLoad start.external ((0x4479d0) + 0x148) 64) := by
    change s8.regValue .r14 = s7.regValue .rax at wr7
    simpa only [value6] using wr7
  have mem8 := mem7.trans frame7
  obtain ⟨i8, wr8, fl8, k8, frame8⟩ := op8.fast Census.F4011a0P07.row403084 [] (fun _ => rfl) (fun _ => rfl)
  have rax8 : s8.regValue .rax = memLoad start.external ((0x4479d0) + 0x148) 64 := (k7 .rax (by decide)).trans value6
  have flag8 : (StatusFlags.ofRFLAGS s9.RFLAGS).CF = decide (((memLoad start.external ((0x4479d0) + 0x148) 64)).toNat < (0x363a : BitVec 64).toNat) := by
    have f : (StatusFlags.ofRFLAGS s9.RFLAGS).CF = (cmpSpec (s8.regValue .rax) (0x363a)).CF := fl8.1
    simpa only [rax8, SegC.cmp_cf] using f
  have mem9 := mem8.trans frame8
  obtain ⟨fall9, k9, frame9⟩ := op9.fell 3 0x2d79 (by decide +kernel) (by decide) (by decide) op10.pc
  rw [SegC.cond3, flag8] at fall9
  have guard9 : ((memLoad start.external ((0x4479d0) + 0x148) 64)).toNat < (0x363a : BitVec 64).toNat := by simpa using fall9
  have mem10 := mem9.trans frame9
  obtain ⟨i10, wr10, fl10, k10, frame10⟩ := op10.fast Census.F4011a0P07.row403090 [.rdi] (fun _ => rfl) (fun _ => rfl)
  have rbx1 : s1.regValue .rbx = start.regValue .rbx := (k0 .rbx (by decide)).trans (rfl : start.regValue .rbx = _)
  have rbx2 : s2.regValue .rbx = start.regValue .rbx := (k1 .rbx (by decide)).trans rbx1
  have rbx3 : s3.regValue .rbx = start.regValue .rbx := (k2 .rbx).trans rbx2
  have rbx4 : s4.regValue .rbx = start.regValue .rbx := (k3 .rbx (by decide)).trans rbx3
  have rbx5 : s5.regValue .rbx = start.regValue .rbx := (k4 .rbx (by decide)).trans rbx4
  have rbx6 : s6.regValue .rbx = start.regValue .rbx := (k5 .rbx).trans rbx5
  have rbx7 : s7.regValue .rbx = start.regValue .rbx := (k6 .rbx (by decide)).trans rbx6
  have rbx8 : s8.regValue .rbx = start.regValue .rbx := (k7 .rbx (by decide)).trans rbx7
  have rbx9 : s9.regValue .rbx = start.regValue .rbx := (k8 .rbx (by decide)).trans rbx8
  have rbx10 : s10.regValue .rbx = start.regValue .rbx := (k9 .rbx).trans rbx9
  have value10 : s11.regValue .rdi = ((start.regValue .rbx) + 0x1030a9) := by
    change s11.regValue .rdi = (s10.regValue .rbx + 0x1030a9) at wr10
    simpa only [rbx10] using wr10
  have mem11 := mem10.trans frame10
  obtain ⟨i11, wr11, fl11, k11, frame11⟩ := op11.fast Census.F4011a0P07.row403097 [.rdx] (fun _ => rfl) (fun _ => rfl)
  have r149 : s9.regValue .r14 = (memLoad start.external ((0x4479d0) + 0x148) 64) := (k8 .r14 (by decide)).trans value7
  have r1410 : s10.regValue .r14 = (memLoad start.external ((0x4479d0) + 0x148) 64) := (k9 .r14).trans r149
  have r1411 : s11.regValue .r14 = (memLoad start.external ((0x4479d0) + 0x148) 64) := (k10 .r14 (by decide)).trans r1410
  have value11 : s12.regValue .rdx = ((memLoad start.external ((0x4479d0) + 0x148) 64)) := by
    change s12.regValue .rdx = s11.regValue .r14 at wr11
    simpa only [r1411] using wr11
  have mem12 := mem11.trans frame11
  have rbx11 : s11.regValue .rbx = start.regValue .rbx := (k10 .rbx (by decide)).trans rbx10
  have rbx12 : s12.regValue .rbx = start.regValue .rbx := (k11 .rbx (by decide)).trans rbx11
  have rdi12 : s12.regValue .rdi = ((start.regValue .rbx) + 0x1030a9) := (k11 .rdi (by decide)).trans value10
  have rsi2 : s2.regValue .rsi = memLoad start.external ((0x4479d0) + 0x140) 64 := (k1 .rsi (by decide)).trans value0
  have rsi3 : s3.regValue .rsi = memLoad start.external ((0x4479d0) + 0x140) 64 := (k2 .rsi).trans rsi2
  have rsi4 : s4.regValue .rsi = memLoad start.external ((0x4479d0) + 0x140) 64 := (k3 .rsi (by decide)).trans rsi3
  have rsi5 : s5.regValue .rsi = memLoad start.external ((0x4479d0) + 0x140) 64 := (k4 .rsi (by decide)).trans rsi4
  have rsi6 : s6.regValue .rsi = memLoad start.external ((0x4479d0) + 0x140) 64 := (k5 .rsi).trans rsi5
  have rsi7 : s7.regValue .rsi = memLoad start.external ((0x4479d0) + 0x140) 64 := (k6 .rsi (by decide)).trans rsi6
  have rsi8 : s8.regValue .rsi = memLoad start.external ((0x4479d0) + 0x140) 64 := (k7 .rsi (by decide)).trans rsi7
  have rsi9 : s9.regValue .rsi = memLoad start.external ((0x4479d0) + 0x140) 64 := (k8 .rsi (by decide)).trans rsi8
  have rsi10 : s10.regValue .rsi = memLoad start.external ((0x4479d0) + 0x140) 64 := (k9 .rsi).trans rsi9
  have rsi11 : s11.regValue .rsi = memLoad start.external ((0x4479d0) + 0x140) 64 := (k10 .rsi (by decide)).trans rsi10
  have rsi12 : s12.regValue .rsi = memLoad start.external ((0x4479d0) + 0x140) 64 := (k11 .rsi (by decide)).trans rsi11
  have r1412 : s12.regValue .r14 = (memLoad start.external ((0x4479d0) + 0x148) 64) := (k11 .r14 (by decide)).trans r1411
  exact ⟨mem12, rbx12, rdi12, guard2, rsi12, guard5, guard9, r1412, value11⟩

end ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc.DocumentSlice
