import ProvableZdr.Gate.Proof.Sub.Port.BootLedger.ConnectHeartbeatWalk.HbC

/-! # `boot::heartbeat` `close`, its result, the epilogues and the returns (0x4005c8..0x4005e5) -/

namespace ProvableZdr.Gate.Proof.Boot.W2
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUser.Machine CallSetup X86 X86Proofs Census

variable {h : List Edge} {s : KernelState} {w : Cursor} {i : StepInputs} {u : KernelState}
  {es : List Event}

theorem hb_5c8 (R : Run h s w i u es) (cs : callers h = [0x400ab7, 0x40000a])
    (atPC : s.RIP.toNat = 0x4005c8) (row : heartbeatRow h s (ThreadContext.capture s)) :
    bootRow (h ++ [edge s i u es]) u .running (ThreadContext.capture u) := by
  have ip := pc_eq atPC
  obtain ⟨selU, rip, cs'⟩ := fall_keep R.inv R.active ip R.step F400560.step4005c8
  have mv := R.moved selU
  have holds := (F400560.row4005c8.step R.m R.active ip R.step).1
  have wd : u.regValue .rdi = s.regValue .rbx := holds.writes
  have keep := fun r hr => Sub.Kept.RegRows.R400560.reg4005c8 R.inv R.active atPC R.step r hr
  refine bootRow_heartbeat (cs'.trans cs) ?_
  unfold heartbeatRow at row ⊢
  simp only [capture_rip, capture_get, reg_capture, atPC, rip, wd, keep .rbx (by decide)] at row ⊢
  simp at row ⊢
  exact mv.heartbeat rfl row

theorem hb_5cb (R : Run h s w i u es) (cs : callers h = [0x400ab7, 0x40000a])
    (atPC : s.RIP.toNat = 0x4005cb) (row : heartbeatRow h s (ThreadContext.capture s)) :
    bootRow (h ++ [edge s i u es]) u .running (ThreadContext.capture u) := by
  have ip := pc_eq atPC
  obtain ⟨selU, rip, _, cs'⟩ := call_to R.inv R.active ip F400560.step4005cb R.step
  have mv := R.moved selU
  have keep := fun r hr => Sub.Kept.RegRows.R400560.reg4005cb R.inv R.active atPC R.step r hr
  rw [cs] at cs'
  refine bootRow_wrapper cs' ?_
  unfold heartbeatRow at row
  simp only [capture_rip, capture_get, reg_capture, atPC] at row
  simp at row
  obtain ⟨hb, rdi⟩ := row
  unfold wrapperRow
  simp only [capture_rip, capture_get, reg_capture, rip, keep .rbx (by decide), keep .rdi (by decide)]
  simp
  exact ⟨rdi, mv.heartbeat rfl hb⟩

theorem hb_5d0 (R : Run h s w i u es) (cs : callers h = [0x400ab7, 0x40000a])
    (atPC : s.RIP.toNat = 0x4005d0) (row : heartbeatRow h s (ThreadContext.capture s)) :
    bootRow (h ++ [edge s i u es]) u .running (ThreadContext.capture u) := by
  have ip := pc_eq atPC
  obtain ⟨selU, rip, cs'⟩ := fall_keep R.inv R.active ip R.step F400560.step4005d0
  have mv := R.moved selU
  have holds := (F400560.row4005d0.step R.m R.active ip R.step).1
  have wa : u.regValue .rax = s.regValue .rax >>> 63 := holds.writes
  refine bootRow_heartbeat (cs'.trans cs) ?_
  unfold heartbeatRow at row ⊢
  simp only [capture_rip, capture_get, reg_capture, atPC, rip, wa] at row ⊢
  simp at row ⊢
  intro z
  apply mv.stage _ (row _)
  have lt : (s.regValue .rax).toNat < 2 ^ 64 := (s.regValue .rax).isLt
  rw [Nat.shiftRight_eq_div_pow] at z
  rw [BitVec.msb_eq_decide]
  simp only [decide_eq_false_iff_not, Nat.not_le]
  omega

/-- The heartbeat epilogues (both arms) keep `rax`. -/
theorem hb_epi (R : Run h s w i u es) (cs : callers h = [0x400ab7, 0x40000a])
    (atPC : s.RIP.toNat = 0x4005d4 ∨ s.RIP.toNat = 0x4005d8 ∨ s.RIP.toNat = 0x4005d9 ∨
      s.RIP.toNat = 0x4005de ∨ s.RIP.toNat = 0x4005e2 ∨ s.RIP.toNat = 0x4005e3)
    (row : heartbeatRow h s (ThreadContext.capture s)) :
    bootRow (h ++ [edge s i u es]) u .running (ThreadContext.capture u) := by
  have step := fun (pc nx d : BitVec 64) (ip : s.RIP = pc)
      (spec : StepSpec pc (.ord (.add d) (.fall nx))) => fall_add R.inv R.active ip R.step spec
  obtain ⟨⟨selU, rip, cs'⟩, rax⟩ : (Control.selected u ∧ (u.RIP.toNat = 0x4005d8 ∨
      u.RIP.toNat = 0x4005d9 ∨ u.RIP.toNat = 0x4005db ∨ u.RIP.toNat = 0x4005e2 ∨
      u.RIP.toNat = 0x4005e3 ∨ u.RIP.toNat = 0x4005e5) ∧
      callers (h ++ [edge s i u es]) = callers h) ∧ u.regValue .rax = s.regValue .rax := by
    rcases atPC with pc | pc | pc | pc | pc | pc
    · obtain ⟨a, b, c⟩ := step _ _ _ (pc_eq pc) F400560.step4005d4
      exact ⟨⟨a, .inl (by rw [b]; rfl), c⟩, Sub.Kept.RegRows.R400560.reg4005d4 R.inv R.active pc R.step _ (by decide)⟩
    · obtain ⟨a, b, c⟩ := step _ _ _ (pc_eq pc) F400560.step4005d8
      exact ⟨⟨a, .inr (.inl (by rw [b]; rfl)), c⟩, Sub.Kept.RegRows.R400560.reg4005d8 R.inv R.active pc R.step _ (by decide)⟩
    · obtain ⟨a, b, c⟩ := step _ _ _ (pc_eq pc) F400560.step4005d9
      exact ⟨⟨a, .inr (.inr (.inl (by rw [b]; rfl))), c⟩, Sub.Kept.RegRows.R400560.reg4005d9 R.inv R.active pc R.step _ (by decide)⟩
    · obtain ⟨a, b, c⟩ := step _ _ _ (pc_eq pc) F400560.step4005de
      exact ⟨⟨a, .inr (.inr (.inr (.inl (by rw [b]; rfl)))), c⟩, Sub.Kept.RegRows.R400560.reg4005de R.inv R.active pc R.step _ (by decide)⟩
    · obtain ⟨a, b, c⟩ := step _ _ _ (pc_eq pc) F400560.step4005e2
      exact ⟨⟨a, .inr (.inr (.inr (.inr (.inl (by rw [b]; rfl))))), c⟩, Sub.Kept.RegRows.R400560.reg4005e2 R.inv R.active pc R.step _ (by decide)⟩
    · obtain ⟨a, b, c⟩ := step _ _ _ (pc_eq pc) F400560.step4005e3
      exact ⟨⟨a, .inr (.inr (.inr (.inr (.inr (by rw [b]; rfl))))), c⟩, Sub.Kept.RegRows.R400560.reg4005e3 R.inv R.active pc R.step _ (by decide)⟩
  have mv := R.moved selU
  have srow : (s.regValue .rax).toNat % 256 = 0 → Stage.closed.Holds h := by
    unfold heartbeatRow at row
    simp only [capture_rip, capture_get] at row
    rcases atPC with pc | pc | pc | pc | pc | pc <;> (simp only [pc] at row; simpa using row)
  have goal : (s.regValue .rax).toNat % 256 = 0 → Stage.closed.Holds (h ++ [edge s i u es]) :=
    fun z => mv.stage _ (srow z)
  refine bootRow_heartbeat (cs'.trans cs) ?_
  unfold heartbeatRow
  simp only [capture_rip, capture_get, rax]
  rcases rip with pc | pc | pc | pc | pc | pc <;> (simp only [pc]; simpa using goal)

theorem hb_5dc (R : Run h s w i u es) (cs : callers h = [0x400ab7, 0x40000a])
    (atPC : s.RIP.toNat = 0x4005dc) :
    bootRow (h ++ [edge s i u es]) u .running (ThreadContext.capture u) := by
  have ip := pc_eq atPC
  obtain ⟨_, rip, cs'⟩ := fall_keep R.inv R.active ip R.step F400560.step4005dc
  have holds := (F400560.row4005dc.step R.m R.active ip R.step).1
  have wa : u.regValue .rax = mergeGPR 8 1 (s.regValue .rax) := holds.writes
  refine bootRow_heartbeat (cs'.trans cs) ?_
  unfold heartbeatRow
  simp only [capture_rip, capture_get, rip, low_byte_one wa]
  simp

/-- The heartbeat returns to `gate_main` at 0x400abc. -/
theorem hb_ret (R : Run h s w i u es) (cs : callers h = [0x400ab7, 0x40000a])
    (atPC : s.RIP.toNat = 0x4005db ∨ s.RIP.toNat = 0x4005e5)
    (row : heartbeatRow h s (ThreadContext.capture s)) :
    bootRow (h ++ [edge s i u es]) u .running (ThreadContext.capture u) := by
  obtain ⟨⟨selU, rip, cs'⟩, rax⟩ : (Control.selected u ∧ u.RIP.toNat = 0x400ab7 + 5 ∧
      callers (h ++ [edge s i u es]) = [0x40000a]) ∧ u.regValue .rax = s.regValue .rax := by
    rcases atPC with pc | pc
    · exact ⟨ret_to R.inv R.parts R.active (pc_eq pc) F400560.step4005db R.step cs
        (by decide +kernel) (by decide),
        Sub.Kept.RegRows.R400560.reg4005db R.inv R.active pc R.step _ (by decide)⟩
    · exact ⟨ret_to R.inv R.parts R.active (pc_eq pc) F400560.step4005e5 R.step cs
        (by decide +kernel) (by decide),
        Sub.Kept.RegRows.R400560.reg4005e5 R.inv R.active pc R.step _ (by decide)⟩
  have mv := R.moved selU
  have srow : (s.regValue .rax).toNat % 256 = 0 → Stage.closed.Holds h := by
    unfold heartbeatRow at row
    simp only [capture_rip, capture_get] at row
    rcases atPC with pc | pc <;> (simp only [pc] at row; simpa using row)
  refine bootRow_main cs' ?_
  unfold mainRow
  simp only [capture_rip, capture_get, rip, rax]
  simp
  exact fun z => mv.stage _ (srow z)

end ProvableZdr.Gate.Proof.Boot.W2
