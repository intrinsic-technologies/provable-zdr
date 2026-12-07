import ProvableZdr.Gate.Proof.Sub.Port.BootLedger.ConnectHeartbeatWalk.Base

/-! # `boot::heartbeat` prologue, the `write` call and its result checks (0x400560..0x40058e) -/

namespace ProvableZdr.Gate.Proof.Boot.W2
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUser.Machine CallSetup X86 X86Proofs Census

variable {h : List Edge} {s : KernelState} {w : Cursor} {i : StepInputs} {u : KernelState}
  {es : List Event}

/-- The prologue pushes keep `rdi`. -/
theorem hb_pro (R : Run h s w i u es) (cs : callers h = [0x400ab7, 0x40000a])
    (atPC : s.RIP.toNat = 0x400560 ∨ s.RIP.toNat = 0x400562 ∨ s.RIP.toNat = 0x400563)
    (row : heartbeatRow h s (ThreadContext.capture s)) :
    bootRow (h ++ [edge s i u es]) u .running (ThreadContext.capture u) := by
  have step := fun (pc nx d : BitVec 64) (ip : s.RIP = pc)
      (spec : StepSpec pc (.ord (.add d) (.fall nx))) => fall_add R.inv R.active ip R.step spec
  obtain ⟨⟨selU, rip, cs'⟩, rdi⟩ : (Control.selected u ∧ (u.RIP.toNat = 0x400562 ∨
      u.RIP.toNat = 0x400563 ∨ u.RIP.toNat = 0x400564) ∧ callers (h ++ [edge s i u es]) = callers h) ∧
      u.regValue .rdi = s.regValue .rdi := by
    rcases atPC with pc | pc | pc
    · obtain ⟨a, b, c⟩ := step _ _ _ (pc_eq pc) F400560.step400560
      exact ⟨⟨a, .inl (by rw [b]; rfl), c⟩, Sub.Kept.RegRows.R400560.reg400560 R.inv R.active pc R.step _ (by decide)⟩
    · obtain ⟨a, b, c⟩ := step _ _ _ (pc_eq pc) F400560.step400562
      exact ⟨⟨a, .inr (.inl (by rw [b]; rfl)), c⟩, Sub.Kept.RegRows.R400560.reg400562 R.inv R.active pc R.step _ (by decide)⟩
    · obtain ⟨a, b, c⟩ := step _ _ _ (pc_eq pc) F400560.step400563
      exact ⟨⟨a, .inr (.inr (by rw [b]; rfl)), c⟩, Sub.Kept.RegRows.R400560.reg400563 R.inv R.active pc R.step _ (by decide)⟩
  have mv := R.moved selU
  have srow : HeartbeatAt .connected h s (s.regValue .rdi).toNat := by
    unfold heartbeatRow at row
    simp only [capture_rip, reg_capture] at row
    rcases atPC with pc | pc | pc <;> (simp only [pc] at row; simpa using row)
  have goal := mv.heartbeat rfl srow
  refine bootRow_heartbeat (cs'.trans cs) ?_
  unfold heartbeatRow
  simp only [capture_rip, reg_capture, rdi]
  rcases rip with pc | pc | pc <;> (simp only [pc]; simpa using goal)

theorem hb_564 (R : Run h s w i u es) (cs : callers h = [0x400ab7, 0x40000a])
    (atPC : s.RIP.toNat = 0x400564) (row : heartbeatRow h s (ThreadContext.capture s)) :
    bootRow (h ++ [edge s i u es]) u .running (ThreadContext.capture u) := by
  have ip := pc_eq atPC
  obtain ⟨selU, rip, cs'⟩ := fall_keep R.inv R.active ip R.step F400560.step400564
  have mv := R.moved selU
  have holds := (F400560.row400564.step R.m R.active ip R.step).1
  have wb : u.regValue .rbx = s.regValue .rdi := holds.writes
  refine bootRow_heartbeat (cs'.trans cs) ?_
  unfold heartbeatRow at row ⊢
  simp only [capture_rip, capture_get, reg_capture, atPC, rip, wb] at row ⊢
  simp at row ⊢
  exact mv.heartbeat rfl row

theorem hb_567 (R : Run h s w i u es) (cs : callers h = [0x400ab7, 0x40000a])
    (atPC : s.RIP.toNat = 0x400567) (row : heartbeatRow h s (ThreadContext.capture s)) :
    bootRow (h ++ [edge s i u es]) u .running (ThreadContext.capture u) := by
  have ip := pc_eq atPC
  obtain ⟨selU, rip, cs'⟩ := fall_keep R.inv R.active ip R.step F400560.step400567
  have mv := R.moved selU
  have keep := fun r hr => Sub.Kept.RegRows.R400560.reg400567 R.inv R.active atPC R.step r hr
  refine bootRow_heartbeat (cs'.trans cs) ?_
  unfold heartbeatRow at row ⊢
  simp only [capture_rip, capture_get, reg_capture, atPC, rip, keep .rbx (by decide)] at row ⊢
  simp at row ⊢
  exact mv.heartbeat rfl row

theorem hb_570 (R : Run h s w i u es) (cs : callers h = [0x400ab7, 0x40000a])
    (atPC : s.RIP.toNat = 0x400570) (row : heartbeatRow h s (ThreadContext.capture s)) :
    bootRow (h ++ [edge s i u es]) u .running (ThreadContext.capture u) := by
  have ip := pc_eq atPC
  obtain ⟨selU, rip, cs'⟩ := fall_keep R.inv R.active ip R.step F400560.step400570
  have mv := R.moved selU
  have holds := (F400560.row400570.step R.m R.active ip R.step).1
  have wd : u.regValue .rdx = (0x1 : BitVec 32).setWidth 64 := holds.writes
  have keep := fun r hr => Sub.Kept.RegRows.R400560.reg400570 R.inv R.active atPC R.step r hr
  refine bootRow_heartbeat (cs'.trans cs) ?_
  unfold heartbeatRow at row ⊢
  simp only [capture_rip, capture_get, reg_capture, atPC, rip, wd, keep .rbx (by decide)] at row ⊢
  simp at row ⊢
  exact mv.heartbeat rfl row

theorem hb_575 (R : Run h s w i u es) (cs : callers h = [0x400ab7, 0x40000a])
    (atPC : s.RIP.toNat = 0x400575) (row : heartbeatRow h s (ThreadContext.capture s)) :
    bootRow (h ++ [edge s i u es]) u .running (ThreadContext.capture u) := by
  have ip := pc_eq atPC
  obtain ⟨selU, rip, cs'⟩ := fall_keep R.inv R.active ip R.step F400560.step400575
  have mv := R.moved selU
  have holds := (F400560.row400575.step R.m R.active ip R.step).1
  have wd : u.regValue .rdi = s.regValue .rbx := holds.writes
  have keep := fun r hr => Sub.Kept.RegRows.R400560.reg400575 R.inv R.active atPC R.step r hr
  refine bootRow_heartbeat (cs'.trans cs) ?_
  unfold heartbeatRow at row ⊢
  simp only [capture_rip, capture_get, reg_capture, atPC, rip, wd, keep .rbx (by decide),
    keep .rdx (by decide)] at row ⊢
  simp at row ⊢
  exact ⟨mv.heartbeat rfl row.1, row.2⟩

theorem hb_578 (R : Run h s w i u es) (cs : callers h = [0x400ab7, 0x40000a])
    (atPC : s.RIP.toNat = 0x400578) (row : heartbeatRow h s (ThreadContext.capture s)) :
    bootRow (h ++ [edge s i u es]) u .running (ThreadContext.capture u) := by
  have ip := pc_eq atPC
  obtain ⟨selU, rip, cs'⟩ := fall_keep R.inv R.active ip R.step F400560.step400578
  have mv := R.moved selU
  have holds := (F400560.row400578.step R.m R.active ip R.step).1
  have ws : u.regValue .rsi = (0x40714e : BitVec 32).signExtend 64 := holds.writes
  have keep := fun r hr => Sub.Kept.RegRows.R400560.reg400578 R.inv R.active atPC R.step r hr
  refine bootRow_heartbeat (cs'.trans cs) ?_
  unfold heartbeatRow at row ⊢
  simp only [capture_rip, capture_get, reg_capture, atPC, rip, ws, keep .rbx (by decide),
    keep .rdx (by decide), keep .rdi (by decide)] at row ⊢
  simp at row ⊢
  exact ⟨mv.heartbeat rfl row.1, row.2⟩

theorem hb_57f (R : Run h s w i u es) (cs : callers h = [0x400ab7, 0x40000a])
    (atPC : s.RIP.toNat = 0x40057f) (row : heartbeatRow h s (ThreadContext.capture s)) :
    bootRow (h ++ [edge s i u es]) u .running (ThreadContext.capture u) := by
  have ip := pc_eq atPC
  obtain ⟨selU, rip, _, cs'⟩ := call_to R.inv R.active ip F400560.step40057f R.step
  have mv := R.moved selU
  have keep := fun r hr => Sub.Kept.RegRows.R400560.reg40057f R.inv R.active atPC R.step r hr
  rw [cs] at cs'
  refine bootRow_wrapper cs' ?_
  unfold heartbeatRow at row
  simp only [capture_rip, capture_get, reg_capture, atPC] at row
  simp at row
  obtain ⟨hb, rdx, rdi, rsi⟩ := row
  unfold wrapperRow
  simp only [capture_rip, capture_get, reg_capture, rip, keep .rbx (by decide), keep .rdx (by decide),
    keep .rdi (by decide), keep .rsi (by decide)]
  simp
  exact ⟨rdi, rsi, rdx, mv.heartbeat rfl hb⟩

end ProvableZdr.Gate.Proof.Boot.W2
