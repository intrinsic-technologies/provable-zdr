import ProvableZdr.Gate.Proof.Sub.Port.BootLedger.ConnectHeartbeatWalk.Base

/-! # `boot::connect` prologue, the `socket` call and its result check (0x400510..0x400523) -/

namespace ProvableZdr.Gate.Proof.Boot.W2
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUser.Machine CallSetup X86 X86Proofs Census

/-- The caller of a `boot::connect` instance. -/
abbrev connCaller (second : Bool) : Nat := if second then 0x400ac9 else 0x400aa7

variable {h : List Edge} {s : KernelState} {w : Cursor} {i : StepInputs} {u : KernelState}
  {es : List Event}

/-- The prologue keeps the entry facts. -/
theorem conn_pro (second : Bool) (R : Run h s w i u es)
    (cs : callers h = [connCaller second, 0x40000a])
    (atPC : s.RIP.toNat = 0x400510 ∨ s.RIP.toNat = 0x400511 ∨ s.RIP.toNat = 0x400512)
    (row : connectRow second h s (ThreadContext.capture s)) :
    bootRow (h ++ [edge s i u es]) u .running (ThreadContext.capture u) := by
  have step := fun (pc nx d : BitVec 64) (ip : s.RIP = pc)
      (spec : StepSpec pc (.ord (.add d) (.fall nx))) => fall_add R.inv R.active ip R.step spec
  obtain ⟨⟨selU, rip, cs'⟩, rdi⟩ : (Control.selected u ∧ (u.RIP.toNat = 0x400511 ∨
      u.RIP.toNat = 0x400512 ∨ u.RIP.toNat = 0x400516) ∧ callers (h ++ [edge s i u es]) = callers h) ∧
      u.regValue .rdi = s.regValue .rdi := by
    rcases atPC with pc | pc | pc
    · obtain ⟨a, b, c⟩ := step _ _ _ (pc_eq pc) F400510.step400510
      exact ⟨⟨a, .inl (by rw [b]; rfl), c⟩, Sub.Kept.RegRows.R400510.reg400510 R.inv R.active pc R.step _ (by decide)⟩
    · obtain ⟨a, b, c⟩ := step _ _ _ (pc_eq pc) F400510.step400511
      exact ⟨⟨a, .inr (.inl (by rw [b]; rfl)), c⟩, Sub.Kept.RegRows.R400510.reg400511 R.inv R.active pc R.step _ (by decide)⟩
    · obtain ⟨a, b, c⟩ := step _ _ _ (pc_eq pc) F400510.step400512
      exact ⟨⟨a, .inr (.inr (by rw [b]; rfl)), c⟩, Sub.Kept.RegRows.R400510.reg400512 R.inv R.active pc R.step _ (by decide)⟩
  have mv := R.moved selU
  have srow : (if second then Stage.closed else Stage.fresh).Holds h ∧
      (s.regValue .rdi).toNat % 2 ^ 32 = if second then 5000 else 9000 := by
    unfold connectRow at row
    simp only [capture_rip, reg32_capture] at row
    rcases atPC with pc | pc | pc <;> (simp only [pc] at row; simpa using row)
  refine bootRow_connect (cs'.trans cs) ?_
  unfold connectRow
  simp only [capture_rip, reg32_capture, rdi]
  rcases rip with pc | pc | pc <;> (simp only [pc]; simpa using ⟨mv.stage _ srow.1, srow.2⟩)

end ProvableZdr.Gate.Proof.Boot.W2

namespace ProvableZdr.Gate.Proof.Boot.W2
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUser.Machine CallSetup X86 X86Proofs Census

variable {h : List Edge} {s : KernelState} {w : Cursor} {i : StepInputs} {u : KernelState}
  {es : List Event}

theorem conn_516 (second : Bool) (R : Run h s w i u es)
    (cs : callers h = [connCaller second, 0x40000a]) (atPC : s.RIP.toNat = 0x400516)
    (row : connectRow second h s (ThreadContext.capture s)) :
    bootRow (h ++ [edge s i u es]) u .running (ThreadContext.capture u) := by
  have ip := pc_eq atPC
  obtain ⟨selU, rip, cs'⟩ := fall_keep R.inv R.active ip R.step F400510.step400516
  have mv := R.moved selU
  have holds := (F400510.row400516.step R.m R.active ip R.step).1
  have wrote : u.regValue .rbp = ((s.regValue .rdi).setWidth 32).setWidth 64 := holds.writes
  refine bootRow_connect (cs'.trans cs) ?_
  unfold connectRow at row ⊢
  simp only [capture_rip, capture_get, reg_capture, reg32_capture, atPC, rip] at row ⊢
  simp at row ⊢
  obtain ⟨st, rdi⟩ := row
  refine ⟨mv.stage _ st, ?_⟩
  rw [wrote]
  simp [BitVec.toNat_setWidth]
  omega

theorem conn_518 (second : Bool) (R : Run h s w i u es)
    (cs : callers h = [connCaller second, 0x40000a]) (atPC : s.RIP.toNat = 0x400518)
    (row : connectRow second h s (ThreadContext.capture s)) :
    bootRow (h ++ [edge s i u es]) u .running (ThreadContext.capture u) := by
  have ip := pc_eq atPC
  obtain ⟨selU, rip, _, cs'⟩ := call_to R.inv R.active ip F400510.step400518 R.step
  have mv := R.moved selU
  have rbp := Sub.Kept.RegRows.R400510.reg400518 R.inv R.active atPC R.step .rbp (by decide)
  rw [cs] at cs'
  refine bootRow_wrapper cs' ?_
  unfold connectRow at row
  simp only [capture_rip, capture_get, reg_capture, reg32_capture, atPC] at row
  simp at row
  obtain ⟨st, hb⟩ := row
  unfold wrapperRow
  simp only [capture_rip, capture_get, reg_capture, reg32_capture, rip, rbp]
  cases second <;> simp at st hb ⊢ <;> first | exact ⟨hb, mv.stage _ st⟩ | exact ⟨hb, mv.stage _ st, rfl⟩

theorem conn_51d (second : Bool) (R : Run h s w i u es)
    (cs : callers h = [connCaller second, 0x40000a]) (atPC : s.RIP.toNat = 0x40051d)
    (row : connectRow second h s (ThreadContext.capture s)) :
    bootRow (h ++ [edge s i u es]) u .running (ThreadContext.capture u) := by
  have ip := pc_eq atPC
  obtain ⟨selU, rip, cs'⟩ := fall_keep R.inv R.active ip R.step F400510.step40051d
  have mv := R.moved selU
  have holds := (F400510.row40051d.step R.m R.active ip R.step).1
  have wb : u.regValue .rbx = s.regValue .rax := holds.writes
  have keep := fun r hr => Sub.Kept.RegRows.R400510.reg40051d R.inv R.active atPC R.step r hr
  have rax := keep .rax (by decide)
  have rbp := keep .rbp (by decide)
  refine bootRow_connect (cs'.trans cs) ?_
  unfold connectRow at row ⊢
  simp only [capture_rip, capture_get, reg_capture, reg32_capture, atPC, rip] at row ⊢
  simp at row ⊢
  obtain ⟨hb, made⟩ := row
  refine ⟨rbp ▸ hb, by rw [wb, rax], fun msb => ?_⟩
  obtain ⟨id, st, fd, fresh⟩ := made (rax ▸ msb)
  exact ⟨id, mv.stage _ st, rax ▸ mv.sockFd fd, fresh.transport mv.socks⟩

theorem conn_520 (second : Bool) (R : Run h s w i u es)
    (cs : callers h = [connCaller second, 0x40000a]) (atPC : s.RIP.toNat = 0x400520)
    (row : connectRow second h s (ThreadContext.capture s)) :
    bootRow (h ++ [edge s i u es]) u .running (ThreadContext.capture u) := by
  have ip := pc_eq atPC
  obtain ⟨selU, rip, cs'⟩ := fall_keep R.inv R.active ip R.step F400510.step400520
  have mv := R.moved selU
  have holds := (F400510.row400520.step R.m R.active ip R.step).1
  have sf : (StatusFlags.ofRFLAGS u.RFLAGS).SF = (s.regValue .rax &&& s.regValue .rax).msb :=
    holds.flags.2.2.2.2.1
  have keep := fun r hr => Sub.Kept.RegRows.R400510.reg400520 R.inv R.active atPC R.step r hr
  have rax := keep .rax (by decide)
  have rbx := keep .rbx (by decide)
  have rbp := keep .rbp (by decide)
  refine bootRow_connect (cs'.trans cs) ?_
  unfold connectRow at row ⊢
  simp only [capture_rip, capture_get, reg_capture, reg32_capture, capture_rflags, atPC, rip,
    rax, rbx, rbp] at row ⊢
  simp at row ⊢
  obtain ⟨hb, hx, made⟩ := row
  refine ⟨hb, hx, fun msb => ?_, ?_⟩
  · obtain ⟨id, st, fd, fresh⟩ := made msb
    exact ⟨id, mv.stage _ st, mv.sockFd fd, fresh.transport mv.socks⟩
  · unfold Branch
    change (StatusFlags.ofRFLAGS u.RFLAGS).SF = true ↔ _
    rw [sf, BitVec.and_self]

theorem conn_523 (second : Bool) (R : Run h s w i u es)
    (cs : callers h = [connCaller second, 0x40000a]) (atPC : s.RIP.toNat = 0x400523)
    (row : connectRow second h s (ThreadContext.capture s)) :
    bootRow (h ++ [edge s i u es]) u .running (ThreadContext.capture u) := by
  have ip := pc_eq atPC
  obtain ⟨selU, cs', regs, ext, rip⟩ := jcc_step 8 0x28 R ip F400510.step400523
  have mv := R.moved selU
  have same := reg_of_gpr regs
  refine bootRow_connect (cs'.trans cs) ?_
  unfold connectRow at row
  simp only [capture_rip, capture_get, reg_capture, reg32_capture, capture_rflags, atPC] at row
  simp at row
  obtain ⟨hb, hx, made, br⟩ := row
  unfold Branch at br
  by_cases take : condHolds 8 (StatusFlags.ofRFLAGS s.RFLAGS) = true
  · rw [if_pos take] at rip
    replace rip : u.RIP = 0x40054d := rip.trans (by decide)
    unfold connectRow
    simp only [capture_rip, rip]
    simp
  · rw [if_neg take] at rip
    replace rip : u.RIP = 0x400525 := rip.trans (by decide)
    have msb : (s.regValue .rax).msb = false := by
      cases e : (s.regValue .rax).msb
      · rfl
      · exact absurd (br.mpr e) take
    obtain ⟨id, st, fd, fresh⟩ := made msb
    unfold connectRow
    simp only [capture_rip, capture_get, reg_capture, reg32_capture, rip, same]
    simp
    refine ⟨hb, ⟨id, mv.stage _ st, hx ▸ mv.sockFd fd, fresh.transport mv.socks⟩, fun j hj => absurd hj (Nat.not_lt_zero _)⟩

end ProvableZdr.Gate.Proof.Boot.W2
