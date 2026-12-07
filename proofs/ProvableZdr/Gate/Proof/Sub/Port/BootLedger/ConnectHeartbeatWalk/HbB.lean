import ProvableZdr.Gate.Proof.Sub.Port.BootLedger.ConnectHeartbeatWalk.Base

/-! # `boot::heartbeat` after `write`, and the `read` setup (0x400584..0x4005ab) -/

namespace ProvableZdr.Gate.Proof.Boot.W2
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUser.Machine CallSetup X86 X86Proofs Census

variable {h : List Edge} {s : KernelState} {w : Cursor} {i : StepInputs} {u : KernelState}
  {es : List Event}

theorem cmp_branch4 {u : KernelState} {x y : BitVec 64}
    (zf : (StatusFlags.ofRFLAGS u.RFLAGS).ZF = (cmpSpec x y).ZF) :
    Branch (ThreadContext.capture u) 4 (x = y) := by
  unfold Branch
  change (StatusFlags.ofRFLAGS u.RFLAGS).ZF = true ↔ _
  rw [zf, cmpSpec_ZF]; simp

theorem cmp_branch5 {u : KernelState} {x y : BitVec 64}
    (zf : (StatusFlags.ofRFLAGS u.RFLAGS).ZF = (cmpSpec x y).ZF) :
    Branch (ThreadContext.capture u) 5 (x ≠ y) := by
  unfold Branch
  change (!(StatusFlags.ofRFLAGS u.RFLAGS).ZF) = true ↔ _
  rw [zf, cmpSpec_ZF]; simp

theorem hb_584 (R : Run h s w i u es) (cs : callers h = [0x400ab7, 0x40000a])
    (atPC : s.RIP.toNat = 0x400584) (row : heartbeatRow h s (ThreadContext.capture s)) :
    bootRow (h ++ [edge s i u es]) u .running (ThreadContext.capture u) := by
  have ip := pc_eq atPC
  obtain ⟨selU, rip, cs'⟩ := fall_keep R.inv R.active ip R.step F400560.step400584
  have mv := R.moved selU
  have holds := (F400560.row400584.step R.m R.active ip R.step).1
  have zf : (StatusFlags.ofRFLAGS u.RFLAGS).ZF = (cmpSpec (s.regValue .rax) eintr).ZF :=
    holds.flags.2.2.2.1
  have keep := fun r hr => Sub.Kept.RegRows.R400560.reg400584 R.inv R.active atPC R.step r hr
  refine bootRow_heartbeat (cs'.trans cs) ?_
  unfold heartbeatRow at row ⊢
  simp only [capture_rip, capture_get, reg_capture, atPC, rip, keep .rbx (by decide),
    keep .rax (by decide)] at row ⊢
  simp at row ⊢
  obtain ⟨a, b⟩ := row
  exact ⟨fun e => mv.heartbeat rfl (a e), fun e => mv.heartbeat rfl (b e), cmp_branch4 zf⟩

theorem hb_588 (R : Run h s w i u es) (cs : callers h = [0x400ab7, 0x40000a])
    (atPC : s.RIP.toNat = 0x400588) (row : heartbeatRow h s (ThreadContext.capture s)) :
    bootRow (h ++ [edge s i u es]) u .running (ThreadContext.capture u) := by
  have ip := pc_eq atPC
  obtain ⟨selU, cs', regs, _, rip⟩ := jcc_step 4 0xe6 R ip F400560.step400588
  have mv := R.moved selU
  have same := reg_of_gpr regs
  refine bootRow_heartbeat (cs'.trans cs) ?_
  unfold heartbeatRow at row
  simp only [capture_rip, capture_get, reg_capture, atPC] at row
  simp at row
  obtain ⟨a, b, br⟩ := row
  unfold Branch at br
  by_cases take : condHolds 4 (StatusFlags.ofRFLAGS s.RFLAGS) = true
  · rw [if_pos take] at rip
    replace rip : u.RIP = 0x400570 := rip.trans (by decide)
    unfold heartbeatRow
    simp only [capture_rip, capture_get, reg_capture, rip, same]
    simp
    exact mv.heartbeat rfl (a (br.mp take))
  · rw [if_neg take] at rip
    replace rip : u.RIP = 0x40058a := rip.trans (by decide)
    unfold heartbeatRow
    simp only [capture_rip, capture_get, reg_capture, rip, same]
    simp
    exact ⟨fun e => mv.heartbeat rfl (a e), fun e => mv.heartbeat rfl (b e)⟩

theorem hb_58a (R : Run h s w i u es) (cs : callers h = [0x400ab7, 0x40000a])
    (atPC : s.RIP.toNat = 0x40058a) (row : heartbeatRow h s (ThreadContext.capture s)) :
    bootRow (h ++ [edge s i u es]) u .running (ThreadContext.capture u) := by
  have ip := pc_eq atPC
  obtain ⟨selU, rip, cs'⟩ := fall_keep R.inv R.active ip R.step F400560.step40058a
  have mv := R.moved selU
  have holds := (F400560.row40058a.step R.m R.active ip R.step).1
  have zf : (StatusFlags.ofRFLAGS u.RFLAGS).ZF = (cmpSpec (s.regValue .rax) 1).ZF :=
    holds.flags.2.2.2.1
  have keep := fun r hr => Sub.Kept.RegRows.R400560.reg40058a R.inv R.active atPC R.step r hr
  refine bootRow_heartbeat (cs'.trans cs) ?_
  unfold heartbeatRow at row ⊢
  simp only [capture_rip, capture_get, reg_capture, atPC, rip, keep .rbx (by decide),
    keep .rax (by decide)] at row ⊢
  simp at row ⊢
  obtain ⟨a, b⟩ := row
  exact ⟨fun e => mv.heartbeat rfl (a e), fun e => mv.heartbeat rfl (b e), cmp_branch5 zf⟩

theorem hb_58e (R : Run h s w i u es) (cs : callers h = [0x400ab7, 0x40000a])
    (atPC : s.RIP.toNat = 0x40058e) (row : heartbeatRow h s (ThreadContext.capture s)) :
    bootRow (h ++ [edge s i u es]) u .running (ThreadContext.capture u) := by
  have ip := pc_eq atPC
  obtain ⟨selU, cs', regs, _, rip⟩ := jcc_step 5 0x4c R ip F400560.step40058e
  have mv := R.moved selU
  have same := reg_of_gpr regs
  refine bootRow_heartbeat (cs'.trans cs) ?_
  unfold heartbeatRow at row
  simp only [capture_rip, capture_get, reg_capture, atPC] at row
  simp at row
  obtain ⟨a, b, br⟩ := row
  unfold Branch at br
  by_cases take : condHolds 5 (StatusFlags.ofRFLAGS s.RFLAGS) = true
  · rw [if_pos take] at rip
    replace rip : u.RIP = 0x4005dc := rip.trans (by decide)
    unfold heartbeatRow
    simp only [capture_rip, rip]
    simp
  · rw [if_neg take] at rip
    replace rip : u.RIP = 0x400590 := rip.trans (by decide)
    have one : s.regValue .rax = 1 := Classical.byContradiction fun ne => take (br.mpr ne)
    unfold heartbeatRow
    simp only [capture_rip, capture_get, reg_capture, rip, same]
    simp
    exact mv.heartbeat rfl (b one)

/-- The read buffer frame: the stack pointer between 0x400564 and 0x4005db. -/
theorem hb_590 (R : Run h s w i u es) (cs : callers h = [0x400ab7, 0x40000a])
    (atPC : s.RIP.toNat = 0x400590) (row : heartbeatRow h s (ThreadContext.capture s)) :
    bootRow (h ++ [edge s i u es]) u .running (ThreadContext.capture u) := by
  have ip := pc_eq atPC
  obtain ⟨selU, rip, cs'⟩ := fall_keep R.inv R.active ip R.step F400560.step400590
  have mv := R.moved selU
  have keep := fun r hr => Sub.Kept.RegRows.R400560.reg400590 R.inv R.active atPC R.step r hr
  refine bootRow_heartbeat (cs'.trans cs) ?_
  unfold heartbeatRow at row ⊢
  simp only [capture_rip, capture_get, reg_capture, atPC, rip, keep .rbx (by decide)] at row ⊢
  simp at row ⊢
  exact mv.heartbeat rfl row

theorem hb_595 (R : Run h s w i u es) (cs : callers h = [0x400ab7, 0x40000a])
    (atPC : s.RIP.toNat = 0x400595) (row : heartbeatRow h s (ThreadContext.capture s)) :
    bootRow (h ++ [edge s i u es]) u .running (ThreadContext.capture u) := by
  have ip := pc_eq atPC
  obtain ⟨selU, rip, cs'⟩ := fall_keep R.inv R.active ip R.step F400560.step400595
  have mv := R.moved selU
  have rsp : (s.regValue .rsp).toNat = 0x44bf80 := rsp_at R.parts R.active atPC (by decide)
  have holds := (F400560.row400595.step R.m R.active ip R.step).1
  have wr : u.regValue .r14 = s.regValue .rsp + 7 := holds.writes
  have keep := fun r hr => Sub.Kept.RegRows.R400560.reg400595 R.inv R.active atPC R.step r hr
  have addr : (s.regValue .rsp + 7).toNat = 0x44bf80 + 7 := by rw [BitVec.toNat_add, rsp]; rfl
  refine bootRow_heartbeat (cs'.trans cs) ?_
  unfold heartbeatRow at row ⊢
  simp only [capture_rip, capture_get, reg_capture, atPC, rip, keep .rbx (by decide)] at row ⊢
  simp at row ⊢
  refine ⟨mv.heartbeat rfl (by first | exact row.1 | exact row), ?_⟩
  rw [wr, keep .rsp (by decide), addr, rsp]

/-- `nop` (0x40059a) and the three argument moves (0x4005a0, 0x4005a5, 0x4005a8). -/
theorem hb_args (R : Run h s w i u es) (cs : callers h = [0x400ab7, 0x40000a])
    (atPC : s.RIP.toNat = 0x40059a ∨ s.RIP.toNat = 0x4005a0 ∨ s.RIP.toNat = 0x4005a5 ∨
      s.RIP.toNat = 0x4005a8)
    (row : heartbeatRow h s (ThreadContext.capture s)) :
    bootRow (h ++ [edge s i u es]) u .running (ThreadContext.capture u) := by
  rcases atPC with atPC | atPC | atPC | atPC
  · have ip := pc_eq atPC
    obtain ⟨selU, rip, cs'⟩ := fall_keep R.inv R.active ip R.step F400560.step40059a
    have mv := R.moved selU
    have keep := fun r hr => Sub.Kept.RegRows.R400560.reg40059a R.inv R.active atPC R.step r hr
    refine bootRow_heartbeat (cs'.trans cs) ?_
    unfold heartbeatRow at row ⊢
    simp only [capture_rip, capture_get, reg_capture, atPC, rip, keep .rbx (by decide),
      keep .rsp (by decide), keep .r14 (by decide)] at row ⊢
    simp at row ⊢
    exact ⟨mv.heartbeat rfl row.1, row.2⟩
  · have ip := pc_eq atPC
    obtain ⟨selU, rip, cs'⟩ := fall_keep R.inv R.active ip R.step F400560.step4005a0
    have mv := R.moved selU
    have holds := (F400560.row4005a0.step R.m R.active ip R.step).1
    have wd : u.regValue .rdx = (0x1 : BitVec 32).setWidth 64 := holds.writes
    have keep := fun r hr => Sub.Kept.RegRows.R400560.reg4005a0 R.inv R.active atPC R.step r hr
    refine bootRow_heartbeat (cs'.trans cs) ?_
    unfold heartbeatRow at row ⊢
    simp only [capture_rip, capture_get, reg_capture, atPC, rip, wd, keep .rbx (by decide),
      keep .rsp (by decide), keep .r14 (by decide)] at row ⊢
    simp at row ⊢
    exact ⟨mv.heartbeat rfl row.1, row.2⟩
  · have ip := pc_eq atPC
    obtain ⟨selU, rip, cs'⟩ := fall_keep R.inv R.active ip R.step F400560.step4005a5
    have mv := R.moved selU
    have holds := (F400560.row4005a5.step R.m R.active ip R.step).1
    have wd : u.regValue .rdi = s.regValue .rbx := holds.writes
    have keep := fun r hr => Sub.Kept.RegRows.R400560.reg4005a5 R.inv R.active atPC R.step r hr
    refine bootRow_heartbeat (cs'.trans cs) ?_
    unfold heartbeatRow at row ⊢
    simp only [capture_rip, capture_get, reg_capture, atPC, rip, wd, keep .rbx (by decide),
      keep .rsp (by decide), keep .r14 (by decide), keep .rdx (by decide)] at row ⊢
    simp at row ⊢
    exact ⟨mv.heartbeat rfl row.1, row.2⟩
  · have ip := pc_eq atPC
    obtain ⟨selU, rip, cs'⟩ := fall_keep R.inv R.active ip R.step F400560.step4005a8
    have mv := R.moved selU
    have holds := (F400560.row4005a8.step R.m R.active ip R.step).1
    have ws : u.regValue .rsi = s.regValue .r14 := holds.writes
    have keep := fun r hr => Sub.Kept.RegRows.R400560.reg4005a8 R.inv R.active atPC R.step r hr
    refine bootRow_heartbeat (cs'.trans cs) ?_
    unfold heartbeatRow at row ⊢
    simp only [capture_rip, capture_get, reg_capture, atPC, rip, ws, keep .rbx (by decide),
      keep .rsp (by decide), keep .r14 (by decide), keep .rdx (by decide),
      keep .rdi (by decide)] at row ⊢
    simp at row ⊢
    exact ⟨mv.heartbeat rfl row.1, row.2⟩

theorem hb_5ab (R : Run h s w i u es) (cs : callers h = [0x400ab7, 0x40000a])
    (atPC : s.RIP.toNat = 0x4005ab) (row : heartbeatRow h s (ThreadContext.capture s)) :
    bootRow (h ++ [edge s i u es]) u .running (ThreadContext.capture u) := by
  have ip := pc_eq atPC
  obtain ⟨selU, rip, sp, cs'⟩ := call_to R.inv R.active ip F400560.step4005ab R.step
  have mv := R.moved selU
  have rsp : (s.regValue .rsp).toNat = 0x44bf80 := rsp_at R.parts R.active atPC (by decide)
  have rspU : (u.regValue .rsp).toNat = 0x44bf78 := by
    change (stackPtr u).toNat = _
    rw [sp]; change (s.regValue .rsp - 8).toNat = _
    rw [BitVec.toNat_sub, rsp]; rfl
  have keep := fun r hr => Sub.Kept.RegRows.R400560.reg4005ab R.inv R.active atPC R.step r hr
  rw [cs] at cs'
  refine bootRow_wrapper cs' ?_
  unfold heartbeatRow at row
  simp only [capture_rip, capture_get, reg_capture, atPC, rsp] at row
  simp at row
  obtain ⟨hb, r14, rdx, rdi, rsi⟩ := row
  unfold wrapperRow
  simp only [capture_rip, capture_get, reg_capture, rip, rspU, keep .rbx (by decide),
    keep .rdx (by decide), keep .rdi (by decide), keep .rsi (by decide), keep .r14 (by decide)]
  simp
  exact ⟨by omega, rdi, by omega, rdx, mv.heartbeat rfl hb⟩

end ProvableZdr.Gate.Proof.Boot.W2
