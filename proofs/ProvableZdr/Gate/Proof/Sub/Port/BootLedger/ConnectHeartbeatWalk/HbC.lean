import ProvableZdr.Gate.Proof.Sub.Port.BootLedger.ConnectHeartbeatWalk.HbB

/-! # `boot::heartbeat` after `read`: the result and echo-byte checks (0x4005b0..0x4005c6) -/

namespace ProvableZdr.Gate.Proof.Boot.W2
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUser.Machine CallSetup X86 X86Proofs Census

variable {h : List Edge} {s : KernelState} {w : Cursor} {i : StepInputs} {u : KernelState}
  {es : List Event}

theorem low_byte_one {x old : BitVec 64} (hx : x = mergeGPR 8 1 old) : x.toNat % 256 = 1 := by
  have := congrArg BitVec.toNat (setWidth_mergeGPR8 1 old)
  rw [BitVec.toNat_setWidth] at this
  subst hx
  simpa using this

/-- The echo fact moves to the next state when RAM is unchanged. -/
theorem echo_keep {s u : KernelState} {h : List Edge} {i es} (mv : Moved h s i u es)
    (ext : u.external = s.external) {fd a : Nat}
    (old : ∃ b, HeartbeatAt (fun id => .echoed id b) h s fd ∧ Control.gateByte s a = some b ∧ BssByte a) :
    ∃ b, HeartbeatAt (fun id => .echoed id b) (h ++ [edge s i u es]) u fd ∧
      Control.gateByte u a = some b ∧ BssByte a := by
  obtain ⟨b, hb, byte, bss⟩ := old
  exact ⟨b, mv.heartbeat rfl hb, (gateByte_of_ext ext a).trans byte, bss⟩

theorem hb_5b0 (R : Run h s w i u es) (cs : callers h = [0x400ab7, 0x40000a])
    (atPC : s.RIP.toNat = 0x4005b0) (row : heartbeatRow h s (ThreadContext.capture s)) :
    bootRow (h ++ [edge s i u es]) u .running (ThreadContext.capture u) := by
  have ip := pc_eq atPC
  obtain ⟨selU, rip, cs'⟩ := fall_keep R.inv R.active ip R.step F400560.step4005b0
  have mv := R.moved selU
  have ext := effect_same F400560.row4005b0 R.m R.active ip R.step (fun _ => rfl)
  have holds := (F400560.row4005b0.step R.m R.active ip R.step).1
  have zf : (StatusFlags.ofRFLAGS u.RFLAGS).ZF = (cmpSpec (s.regValue .rax) eintr).ZF :=
    holds.flags.2.2.2.1
  have keep := fun r hr => Sub.Kept.RegRows.R400560.reg4005b0 R.inv R.active atPC R.step r hr
  refine bootRow_heartbeat (cs'.trans cs) ?_
  unfold heartbeatRow at row ⊢
  simp only [capture_rip, capture_get, reg_capture, atPC, rip, keep .rbx (by decide),
    keep .rax (by decide), keep .r14 (by decide), keep .rsp (by decide)] at row ⊢
  simp at row ⊢
  obtain ⟨r14, a, b⟩ := row
  exact ⟨r14, fun e => mv.heartbeat rfl (a e), fun e => echo_keep mv ext (b e),
    by simpa using cmp_branch4 zf⟩

theorem hb_5b4 (R : Run h s w i u es) (cs : callers h = [0x400ab7, 0x40000a])
    (atPC : s.RIP.toNat = 0x4005b4) (row : heartbeatRow h s (ThreadContext.capture s)) :
    bootRow (h ++ [edge s i u es]) u .running (ThreadContext.capture u) := by
  have ip := pc_eq atPC
  obtain ⟨selU, cs', regs, ext, rip⟩ := jcc_step 4 0xea R ip F400560.step4005b4
  have mv := R.moved selU
  have same := reg_of_gpr regs
  refine bootRow_heartbeat (cs'.trans cs) ?_
  unfold heartbeatRow at row
  simp only [capture_rip, capture_get, reg_capture, atPC] at row
  simp at row
  obtain ⟨r14, a, b, br⟩ := row
  unfold Branch at br
  by_cases take : condHolds 4 (StatusFlags.ofRFLAGS s.RFLAGS) = true
  · rw [if_pos take] at rip
    replace rip : u.RIP = 0x4005a0 := rip.trans (by decide)
    unfold heartbeatRow
    simp only [capture_rip, capture_get, reg_capture, rip, same]
    simp
    exact ⟨mv.heartbeat rfl (a (br.mp take)), r14⟩
  · rw [if_neg take] at rip
    replace rip : u.RIP = 0x4005b6 := rip.trans (by decide)
    unfold heartbeatRow
    simp only [capture_rip, capture_get, reg_capture, rip, same]
    simp
    exact ⟨r14, fun e => mv.heartbeat rfl (a e), fun e => echo_keep mv ext (b e)⟩

theorem hb_5b6 (R : Run h s w i u es) (cs : callers h = [0x400ab7, 0x40000a])
    (atPC : s.RIP.toNat = 0x4005b6) (row : heartbeatRow h s (ThreadContext.capture s)) :
    bootRow (h ++ [edge s i u es]) u .running (ThreadContext.capture u) := by
  have ip := pc_eq atPC
  obtain ⟨selU, rip, cs'⟩ := fall_keep R.inv R.active ip R.step F400560.step4005b6
  have mv := R.moved selU
  have ext := effect_same F400560.row4005b6 R.m R.active ip R.step (fun _ => rfl)
  have holds := (F400560.row4005b6.step R.m R.active ip R.step).1
  have wc : u.regValue .rcx = s.regValue .rax := holds.writes
  have keep := fun r hr => Sub.Kept.RegRows.R400560.reg4005b6 R.inv R.active atPC R.step r hr
  refine bootRow_heartbeat (cs'.trans cs) ?_
  unfold heartbeatRow at row ⊢
  simp only [capture_rip, capture_get, reg_capture, atPC, rip, wc, keep .rbx (by decide),
    keep .rax (by decide), keep .r14 (by decide), keep .rsp (by decide)] at row ⊢
  simp at row ⊢
  obtain ⟨r14, a, b⟩ := row
  exact ⟨r14, fun e => mv.heartbeat rfl (a e), fun e => echo_keep mv ext (b e)⟩

theorem hb_5b9 (R : Run h s w i u es) (cs : callers h = [0x400ab7, 0x40000a])
    (atPC : s.RIP.toNat = 0x4005b9) (row : heartbeatRow h s (ThreadContext.capture s)) :
    bootRow (h ++ [edge s i u es]) u .running (ThreadContext.capture u) := by
  have ip := pc_eq atPC
  obtain ⟨selU, rip, cs'⟩ := fall_keep R.inv R.active ip R.step F400560.step4005b9
  have mv := R.moved selU
  have ext := effect_same F400560.row4005b9 R.m R.active ip R.step (fun _ => rfl)
  have holds := (F400560.row4005b9.step R.m R.active ip R.step).1
  have wa : u.regValue .rax = mergeGPR 8 1 (s.regValue .rax) := holds.writes
  have keep := fun r hr => Sub.Kept.RegRows.R400560.reg4005b9 R.inv R.active atPC R.step r hr
  refine bootRow_heartbeat (cs'.trans cs) ?_
  unfold heartbeatRow at row ⊢
  simp only [capture_rip, capture_get, reg_capture, atPC, rip, low_byte_one wa,
    keep .rbx (by decide), keep .rcx (by decide), keep .r14 (by decide), keep .rsp (by decide)] at row ⊢
  simp at row ⊢
  obtain ⟨r14, a, b⟩ := row
  exact ⟨r14, fun e => mv.heartbeat rfl (a e), fun e => echo_keep mv ext (b e)⟩

theorem hb_5bb (R : Run h s w i u es) (cs : callers h = [0x400ab7, 0x40000a])
    (atPC : s.RIP.toNat = 0x4005bb) (row : heartbeatRow h s (ThreadContext.capture s)) :
    bootRow (h ++ [edge s i u es]) u .running (ThreadContext.capture u) := by
  have ip := pc_eq atPC
  obtain ⟨selU, rip, cs'⟩ := fall_keep R.inv R.active ip R.step F400560.step4005bb
  have mv := R.moved selU
  have ext := effect_same F400560.row4005bb R.m R.active ip R.step (fun _ => rfl)
  have holds := (F400560.row4005bb.step R.m R.active ip R.step).1
  have zf : (StatusFlags.ofRFLAGS u.RFLAGS).ZF = (cmpSpec (s.regValue .rcx) 1).ZF :=
    holds.flags.2.2.2.1
  have keep := fun r hr => Sub.Kept.RegRows.R400560.reg4005bb R.inv R.active atPC R.step r hr
  refine bootRow_heartbeat (cs'.trans cs) ?_
  unfold heartbeatRow at row ⊢
  simp only [capture_rip, capture_get, reg_capture, atPC, rip, keep .rbx (by decide),
    keep .rax (by decide), keep .rcx (by decide), keep .r14 (by decide), keep .rsp (by decide)] at row ⊢
  simp at row ⊢
  obtain ⟨r14, a, b, low⟩ := row
  exact ⟨r14, fun e => mv.heartbeat rfl (a e), fun e => echo_keep mv ext (b e),
    by simpa using cmp_branch5 zf, low⟩

theorem hb_5bf (R : Run h s w i u es) (cs : callers h = [0x400ab7, 0x40000a])
    (atPC : s.RIP.toNat = 0x4005bf) (row : heartbeatRow h s (ThreadContext.capture s)) :
    bootRow (h ++ [edge s i u es]) u .running (ThreadContext.capture u) := by
  have ip := pc_eq atPC
  obtain ⟨selU, cs', regs, ext, rip⟩ := jcc_step 5 0x13 R ip F400560.step4005bf
  have mv := R.moved selU
  have same := reg_of_gpr regs
  refine bootRow_heartbeat (cs'.trans cs) ?_
  unfold heartbeatRow at row
  simp only [capture_rip, capture_get, reg_capture, atPC] at row
  simp at row
  obtain ⟨r14, a, b, br, low⟩ := row
  unfold Branch at br
  by_cases take : condHolds 5 (StatusFlags.ofRFLAGS s.RFLAGS) = true
  · rw [if_pos take] at rip
    replace rip : u.RIP = 0x4005d4 := rip.trans (by decide)
    unfold heartbeatRow
    simp only [capture_rip, capture_get, reg_capture, rip, same]
    simp [low]
  · rw [if_neg take] at rip
    replace rip : u.RIP = 0x4005c1 := rip.trans (by decide)
    have one : s.regValue .rcx = 1 := Classical.byContradiction fun ne => take (br.mpr ne)
    obtain ⟨b', hb, byte, bss⟩ := echo_keep mv ext (b one)
    unfold heartbeatRow
    simp only [capture_rip, capture_get, reg_capture, rip, same]
    simp
    rw [r14] at byte bss
    exact ⟨low, b', hb, byte, bss⟩

theorem byte_load {s : KernelState} (active : Control.selected s) {A : BitVec 64} {b : UInt8}
    (byte : Control.gateByte s A.toNat = some b) : (memLoad s.external A 8).toNat = b.toNat := by
  have m := memByte_of_gateByte active byte
  have st := storedByte_memLoad s.external A (n := 8) 0 (by decide)
  rw [show A + BitVec.ofNat 64 0 = A by simp, m] at st
  unfold storedByte at st
  rw [← st]
  simp only [Nat.mul_zero, Nat.shiftRight_zero, UInt8.toNat_ofNat]
  exact (Nat.mod_eq_of_lt (memLoad s.external A 8).isLt).symm

theorem hb_5c1 (R : Run h s w i u es) (cs : callers h = [0x400ab7, 0x40000a])
    (atPC : s.RIP.toNat = 0x4005c1) (row : heartbeatRow h s (ThreadContext.capture s)) :
    bootRow (h ++ [edge s i u es]) u .running (ThreadContext.capture u) := by
  have ip := pc_eq atPC
  obtain ⟨selU, rip, cs'⟩ := fall_keep R.inv R.active ip R.step F400560.step4005c1
  have mv := R.moved selU
  have ext := effect_same F400560.row4005c1 R.m R.active ip R.step (fun _ => rfl)
  have holds := (F400560.row4005c1.step R.m R.active ip R.step).1
  have zf : (StatusFlags.ofRFLAGS u.RFLAGS).ZF =
      (cmpSpec (memLoad s.external (s.regValue .rsp + 7) 8) 0xb7).ZF := holds.flags.2.2.2.1
  have rsp : (s.regValue .rsp).toNat = 0x44bf80 := rsp_at R.parts R.active atPC (by decide)
  have addr : (s.regValue .rsp + 7).toNat = 0x44bf80 + 7 := by rw [BitVec.toNat_add, rsp]; rfl
  have keep := fun r hr => Sub.Kept.RegRows.R400560.reg4005c1 R.inv R.active atPC R.step r hr
  refine bootRow_heartbeat (cs'.trans cs) ?_
  unfold heartbeatRow at row ⊢
  simp only [capture_rip, capture_get, reg_capture, atPC, rip, keep .rbx (by decide),
    keep .rax (by decide), keep .rsp (by decide), rsp] at row ⊢
  simp at row ⊢
  obtain ⟨low, b, hb, byte, bss⟩ := row
  have v := byte_load R.active (A := s.regValue .rsp + 7) (by rw [addr]; exact byte)
  refine ⟨low, b, mv.heartbeat rfl hb, (gateByte_of_ext ext _).trans byte, bss, ?_⟩
  unfold Branch
  change (!(StatusFlags.ofRFLAGS u.RFLAGS).ZF) = true ↔ _
  rw [zf, cmpSpec_ZF]
  simp only [Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq]
  constructor
  · intro hne heq
    apply hne
    apply BitVec.eq_of_toNat_eq
    rw [v, heq]; rfl
  · intro hne heq
    apply hne
    apply UInt8.toNat_inj.mp
    rw [← v, heq]; rfl

theorem hb_5c6 (R : Run h s w i u es) (cs : callers h = [0x400ab7, 0x40000a])
    (atPC : s.RIP.toNat = 0x4005c6) (row : heartbeatRow h s (ThreadContext.capture s)) :
    bootRow (h ++ [edge s i u es]) u .running (ThreadContext.capture u) := by
  have ip := pc_eq atPC
  obtain ⟨selU, cs', regs, ext, rip⟩ := jcc_step 5 0x0c R ip F400560.step4005c6
  have mv := R.moved selU
  have same := reg_of_gpr regs
  refine bootRow_heartbeat (cs'.trans cs) ?_
  unfold heartbeatRow at row
  simp only [capture_rip, capture_get, reg_capture, atPC] at row
  simp at row
  obtain ⟨low, b, hb, byte, bss, br⟩ := row
  unfold Branch at br
  by_cases take : condHolds 5 (StatusFlags.ofRFLAGS s.RFLAGS) = true
  · rw [if_pos take] at rip
    replace rip : u.RIP = 0x4005d4 := rip.trans (by decide)
    unfold heartbeatRow
    simp only [capture_rip, capture_get, reg_capture, rip, same]
    simp [low]
  · rw [if_neg take] at rip
    replace rip : u.RIP = 0x4005c8 := rip.trans (by decide)
    have eq : b = 0xb7 := Classical.byContradiction fun ne => take (br.mpr ne)
    subst eq
    unfold heartbeatRow
    simp only [capture_rip, capture_get, reg_capture, rip, same]
    simp
    exact mv.heartbeat rfl hb

end ProvableZdr.Gate.Proof.Boot.W2
