import ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc.CallerSlice

namespace ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc.DocumentKey
open Spec Spec.Gate LinuxUser X86 X86Proofs CallSetup CryptoBridge Sub.Kept Caller

def pcs : List (BitVec 64) := [0x40300a, 0x403012, 0x403015, 0x40301b, 0x403024, 0x40302a, 0x403034, 0x403037, 0x40303d, 0x403045]

private theorem regular : Regular pcs := by
  intro h s w i u es inv sel hit st
  simp only [pcs, List.mem_cons, List.not_mem_nil, or_false] at hit
  rcases hit with ip | ip | ip | ip | ip | ip | ip | ip | ip | ip
  · exact regularFast Census.F4011a0P07.row40300a inv sel ip st
  · exact regularFast Census.F4011a0P07.row403012 inv sel ip st
  · exact regularJump (.jcc32 4 0x27c2) (by decide +kernel) (by decide) (by decide) inv sel ip st
  · exact regularFast Census.F4011a0P07.row40301b inv sel ip st
  · exact regularJump (.jcc32 5 0x27b3) (by decide +kernel) (by decide) (by decide) inv sel ip st
  · exact regularFast Census.F4011a0P07.row40302a inv sel ip st
  · exact regularFast Census.F4011a0P07.row403034 inv sel ip st
  · exact regularJump (.jcc32 5 0x27a0) (by decide +kernel) (by decide) (by decide) inv sel ip st
  · exact regularFast Census.F4011a0P07.row40303d inv sel ip st
  · exact regularFast Census.F4011a0P07.row403045 inv sel ip st

theorem reached : StraightHistory pcs 0x40300a 0x40304d := by
  intro h s w iv sel ip
  apply Caller.history (rest := [0x403012, 0x403015, 0x40301b, 0x403024, 0x40302a, 0x403034, 0x403037, 0x40303d, 0x403045]) _ _ _ _ _ _ (@regular) _ iv sel ip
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
      ptr ≠ 0 ∧ len = 8 ∧
      memLoad start.external ptr 64 = 0x746e656d75636f64 := by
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
  obtain rfl := tr.done
  have sp := op0.stack (by decide)
  obtain ⟨i0, wr0, fl0, k0, frame0⟩ := op0.fast Census.F4011a0P07.row40300a [.rax] (fun _ => rfl) (fun _ => rfl)
  have value0 : s1.regValue .rax = memLoad start.external ((0x4479d0) + 0x140) 64 := by
    change s1.regValue .rax = memLoad start.external (start.regValue .rsp + 0x140) 64 at wr0
    simpa only [sp] using wr0
  have mem1 := frame0
  obtain ⟨i1, wr1, fl1, k1, frame1⟩ := op1.fast Census.F4011a0P07.row403012 [] (fun _ => rfl) (fun _ => rfl)
  have flag1 : (StatusFlags.ofRFLAGS s2.RFLAGS).ZF = (((memLoad start.external ((0x4479d0) + 0x140) 64)) == (0)) := by
    have f : (StatusFlags.ofRFLAGS s2.RFLAGS).ZF = ((s1.regValue .rax &&& s1.regValue .rax) == 0) := fl1.2.2.2.1
    simpa only [value0, BitVec.and_self] using f
  have mem2 := mem1.trans frame1
  obtain ⟨fall2, k2, frame2⟩ := op2.fell 4 0x27c2 (by decide +kernel) (by decide) (by decide) op3.pc
  rw [SegC.cond4, flag1] at fall2
  have guard2 : (memLoad start.external ((0x4479d0) + 0x140) 64) ≠ 0 := by simpa using fall2
  have mem3 := mem2.trans frame2
  obtain ⟨i3, wr3, fl3, k3, frame3⟩ := op3.fast Census.F4011a0P07.row40301b [] (fun _ => rfl) (fun _ => rfl)
  have rsp1 : s1.regValue .rsp = 0x4479d0 := (k0 .rsp (by decide)).trans sp
  have rsp2 : s2.regValue .rsp = 0x4479d0 := (k1 .rsp (by decide)).trans rsp1
  have rsp3 : s3.regValue .rsp = 0x4479d0 := (k2 .rsp).trans rsp2
  have flag3 : (StatusFlags.ofRFLAGS s4.RFLAGS).ZF = ((memLoad start.external ((0x4479d0) + 0x148) 64) == (0x8)) := by
    have f : (StatusFlags.ofRFLAGS s4.RFLAGS).ZF = (cmpSpec (memLoad s3.external (s3.regValue .rsp + 0x148) 64) (0x8)).ZF := fl3.2.2.2.1
    simpa only [rsp3, mem3.load, SegC.cmp_zf] using f
  have mem4 := mem3.trans frame3
  obtain ⟨fall4, k4, frame4⟩ := op4.fell 5 0x27b3 (by decide +kernel) (by decide) (by decide) op5.pc
  rw [SegC.cond5, flag3] at fall4
  have guard4 : memLoad start.external ((0x4479d0) + 0x148) 64 = 0x8 := by simpa using fall4
  have mem5 := mem4.trans frame4
  obtain ⟨i5, wr5, fl5, k5, frame5⟩ := op5.fast Census.F4011a0P07.row40302a [.rcx] (fun _ => rfl) (fun _ => rfl)
  have value5 : s6.regValue .rcx = 0x746e656d75636f64 := by
    change s6.regValue .rcx = 0x746e656d75636f64 at wr5
    exact wr5
  have mem6 := mem5.trans frame5
  obtain ⟨i6, wr6, fl6, k6, frame6⟩ := op6.fast Census.F4011a0P07.row403034 [] (fun _ => rfl) (fun _ => rfl)
  have rax2 : s2.regValue .rax = memLoad start.external ((0x4479d0) + 0x140) 64 := (k1 .rax (by decide)).trans value0
  have rax3 : s3.regValue .rax = memLoad start.external ((0x4479d0) + 0x140) 64 := (k2 .rax).trans rax2
  have rax4 : s4.regValue .rax = memLoad start.external ((0x4479d0) + 0x140) 64 := (k3 .rax (by decide)).trans rax3
  have rax5 : s5.regValue .rax = memLoad start.external ((0x4479d0) + 0x140) 64 := (k4 .rax).trans rax4
  have rax6 : s6.regValue .rax = memLoad start.external ((0x4479d0) + 0x140) 64 := (k5 .rax (by decide)).trans rax5
  have flag6 : (StatusFlags.ofRFLAGS s7.RFLAGS).ZF = ((memLoad start.external ((memLoad start.external ((0x4479d0) + 0x140) 64) + 0) 64) == ((0x746e656d75636f64))) := by
    have f : (StatusFlags.ofRFLAGS s7.RFLAGS).ZF = (cmpSpec (memLoad s6.external (s6.regValue .rax + 0) 64) (s6.regValue .rcx)).ZF := fl6.2.2.2.1
    simpa only [rax6, mem6.load, value5, SegC.cmp_zf] using f
  have mem7 := mem6.trans frame6
  obtain ⟨fall7, k7, frame7⟩ := op7.fell 5 0x27a0 (by decide +kernel) (by decide) (by decide) op8.pc
  rw [SegC.cond5, flag6] at fall7
  have guard7 : memLoad start.external ((memLoad start.external ((0x4479d0) + 0x140) 64) + 0) 64 = (0x746e656d75636f64) := by simpa using fall7
  have mem8 := mem7.trans frame7
  obtain ⟨i8, wr8, fl8, k8, frame8⟩ := op8.fast Census.F4011a0P07.row40303d [.rdi] (fun _ => rfl) (fun _ => rfl)
  have rsp4 : s4.regValue .rsp = 0x4479d0 := (k3 .rsp (by decide)).trans rsp3
  have rsp5 : s5.regValue .rsp = 0x4479d0 := (k4 .rsp).trans rsp4
  have rsp6 : s6.regValue .rsp = 0x4479d0 := (k5 .rsp (by decide)).trans rsp5
  have rsp7 : s7.regValue .rsp = 0x4479d0 := (k6 .rsp (by decide)).trans rsp6
  have rsp8 : s8.regValue .rsp = 0x4479d0 := (k7 .rsp).trans rsp7
  have value8 : s9.regValue .rdi = ((0x4479d0) + 0x140) := by
    change s9.regValue .rdi = (s8.regValue .rsp + 0x140) at wr8
    simpa only [rsp8] using wr8
  have mem9 := mem8.trans frame8
  obtain ⟨i9, wr9, fl9, k9, frame9⟩ := op9.fast Census.F4011a0P07.row403045 [.rsi] (fun _ => rfl) (fun _ => rfl)
  have rsp9 : s9.regValue .rsp = 0x4479d0 := (k8 .rsp (by decide)).trans rsp8
  have value9 : s10.regValue .rsi = ((0x4479d0) + 0x80) := by
    change s10.regValue .rsi = (s9.regValue .rsp + 0x80) at wr9
    simpa only [rsp9] using wr9
  have mem10 := mem9.trans frame9
  have rbx1 : s1.regValue .rbx = start.regValue .rbx := (k0 .rbx (by decide)).trans (rfl : start.regValue .rbx = _)
  have rbx2 : s2.regValue .rbx = start.regValue .rbx := (k1 .rbx (by decide)).trans rbx1
  have rbx3 : s3.regValue .rbx = start.regValue .rbx := (k2 .rbx).trans rbx2
  have rbx4 : s4.regValue .rbx = start.regValue .rbx := (k3 .rbx (by decide)).trans rbx3
  have rbx5 : s5.regValue .rbx = start.regValue .rbx := (k4 .rbx).trans rbx4
  have rbx6 : s6.regValue .rbx = start.regValue .rbx := (k5 .rbx (by decide)).trans rbx5
  have rbx7 : s7.regValue .rbx = start.regValue .rbx := (k6 .rbx (by decide)).trans rbx6
  have rbx8 : s8.regValue .rbx = start.regValue .rbx := (k7 .rbx).trans rbx7
  have rbx9 : s9.regValue .rbx = start.regValue .rbx := (k8 .rbx (by decide)).trans rbx8
  have rbx10 : s10.regValue .rbx = start.regValue .rbx := (k9 .rbx (by decide)).trans rbx9
  have rdi10 : s10.regValue .rdi = ((0x4479d0) + 0x140) := (k9 .rdi (by decide)).trans value8
  rw [show ∀ x : BitVec 64, x + 0 = x from BitVec.add_zero] at guard7
  exact ⟨mem10, rbx10, rdi10, value9, guard2, guard4, guard7⟩

end ProvableZdr.Gate.Proof.Sub.AttestIoctl.Doc.DocumentKey
