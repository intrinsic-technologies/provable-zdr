import ProvableZdr.Gate.Proof.Sub.Pid1OpenSites.Launch.OpenSiteStatic

/-! # The LOAD dispatch, row by row (C1)

`mov edx, 4` at `0x400fc6` sets the kind; it survives `0x400fcb`, the CALL `0x400fce`,
`record_phase` up to its CALL `0x400020` and `gate_phase`'s prologue; `lea eax, [rdx-1]` at
`0x4011b4` gives `rax = 3`; `cmp eax, 5` at `0x4011b7` clears `ja` at `0x4011ba`; the indexed JMP at
`0x4011c0` lands on row 3, `0x401dc5`. (As `ReqArm.pro_step`, for the constant kind 4.) -/

namespace ProvableZdr.Gate.Proof
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUserProofs.Bridge X86 X86Proofs X86.UserProcess
open Census CallSetup CryptoBridge

namespace Sub.Pid1OpenSites.Launch.OpenSite

open LinuxUser.Machine (ThreadContext)
open ReqArm (capture_get capture_rip capture_rflags hold_reg hold_step branch pc_eq)

/-! ## The LOAD arm head -/

theorem fc6_rdx {h s w i u es} (inv : Invariant installed h s w) (sel : Control.selected s)
    (pc : s.RIP = 0x400fc6) (step : Engine.step P s (.run i) = .next u es) :
    u.regValue .rdx = 4 := by
  obtain ⟨eff, _⟩ := F400980P2.row400fc6.step inv.endpoint.refined.machine sel pc step
  have w := eff.writes
  first | exact w | (rw [w]; rfl) | (rw [w]; decide) | simpa using w

theorem fcb_rdx {h s w i u es} (inv : Invariant installed h s w) (sel : Control.selected s)
    (pc : s.RIP = 0x400fcb) (step : Engine.step P s (.run i) = .next u es) :
    u.regValue .rdx = s.regValue .rdx :=
  hold_reg F400980P2.row400fcb inv.endpoint.refined.machine sel pc step
    (by first | exact of_decide_eq_true rfl | simp [F400980P2.row400fcb, GateEffectSite.ofModels])

theorem fce_rdx {h s w i u es} (inv : Invariant installed h s w) (sel : Control.selected s)
    (pc : s.RIP = 0x400fce) (step : Engine.step P s (.run i) = .next u es) :
    u.regValue .rdx = s.regValue .rdx := by
  obtain ⟨_, _, _, _, _, regs, _⟩ := Receive.direct_call_exec (dest := 0x400014)
    inv.endpoint.refined.machine sel (by rw [pc]; decide +kernel) (by rw [pc]; decide +kernel) step
  exact regs 2 (by decide)

/-! ## `gate_phase`'s prologue and dispatch for kind 4 -/

/-- The dispatch facts at a prologue PC of `gate_phase` entered from the LOAD arm. -/
def PTag4 (ctx : ThreadContext) : Prop :=
  (ctx.RIP.toNat ∈ ReqArm.proRdxPCs ∧ ctx.get .rdx = 4) ∨
  (ctx.RIP.toNat = 0x4011b7 ∧ ctx.get .rax = 3) ∨
  (ctx.RIP.toNat = 0x4011ba ∧ ctx.get .rax = 3 ∧
    condHolds 7 (StatusFlags.ofRFLAGS ctx.RFLAGS) = false) ∨
  (ctx.RIP.toNat = 0x4011c0 ∧ ctx.get .rax = 3)

theorem PTag4.mem {ctx : ThreadContext} (tag : PTag4 ctx) : ctx.RIP.toNat ∈ ReqArm.proPCs := by
  rcases tag with ⟨m, _⟩ | ⟨e, _⟩ | ⟨e, _⟩ | ⟨e, _⟩
  · exact (by decide : ∀ x ∈ ReqArm.proRdxPCs, x ∈ ReqArm.proPCs) _ m
  all_goals rw [e]; decide

set_option maxRecDepth 8192 in
/-- One step on `gate_phase`'s prologue from the LOAD arm: the next prologue PC with its fact, or
row 3, `0x401dc5`. -/
theorem pro_step4 {h s w i u es} (inv : Invariant installed h s w) (sel : Control.selected s)
    (tag : PTag4 (ThreadContext.capture s)) (step : Engine.step P s (.run i) = .next u es) :
    PTag4 (ThreadContext.capture u) ∨ u.RIP.toNat = 0x401dc5 := by
  have m := inv.endpoint.refined.machine
  simp only [PTag4, capture_get, capture_rip, capture_rflags] at tag ⊢
  rcases tag with ⟨pcm, rdx⟩ | ⟨pc, rax⟩ | ⟨pc, rax, cond⟩ | ⟨pc, rax⟩
  · simp only [ReqArm.proRdxPCs, List.mem_cons, List.not_mem_nil, or_false] at pcm
    rcases pcm with pc | pc | pc | pc | pc | pc | pc | pc | pc
    · obtain ⟨rip, keep⟩ := hold_step inv sel F4011a0P00.row4011a0 0x4011a1 (pc_eq pc)
        (.inl F4011a0P00.step4011a0) step
        (by first | exact of_decide_eq_true rfl | simp [F4011a0P00.row4011a0,
          GateEffectSite.ofModels, pushR64Effect, subR64Imm32Effect])
      exact .inl (.inl ⟨by rw [rip]; decide, keep ▸ rdx⟩)
    · obtain ⟨rip, keep⟩ := hold_step inv sel F4011a0P00.row4011a1 0x4011a3 (pc_eq pc)
        (.inl F4011a0P00.step4011a1) step
        (by first | exact of_decide_eq_true rfl | simp [F4011a0P00.row4011a1,
          GateEffectSite.ofModels, pushR64Effect, subR64Imm32Effect])
      exact .inl (.inl ⟨by rw [rip]; decide, keep ▸ rdx⟩)
    · obtain ⟨rip, keep⟩ := hold_step inv sel F4011a0P00.row4011a3 0x4011a5 (pc_eq pc)
        (.inl F4011a0P00.step4011a3) step
        (by first | exact of_decide_eq_true rfl | simp [F4011a0P00.row4011a3,
          GateEffectSite.ofModels, pushR64Effect, subR64Imm32Effect])
      exact .inl (.inl ⟨by rw [rip]; decide, keep ▸ rdx⟩)
    · obtain ⟨rip, keep⟩ := hold_step inv sel F4011a0P00.row4011a5 0x4011a7 (pc_eq pc)
        (.inl F4011a0P00.step4011a5) step
        (by first | exact of_decide_eq_true rfl | simp [F4011a0P00.row4011a5,
          GateEffectSite.ofModels, pushR64Effect, subR64Imm32Effect])
      exact .inl (.inl ⟨by rw [rip]; decide, keep ▸ rdx⟩)
    · obtain ⟨rip, keep⟩ := hold_step inv sel F4011a0P00.row4011a7 0x4011a9 (pc_eq pc)
        (.inl F4011a0P00.step4011a7) step
        (by first | exact of_decide_eq_true rfl | simp [F4011a0P00.row4011a7,
          GateEffectSite.ofModels, pushR64Effect, subR64Imm32Effect])
      exact .inl (.inl ⟨by rw [rip]; decide, keep ▸ rdx⟩)
    · obtain ⟨rip, keep⟩ := hold_step inv sel F4011a0P00.row4011a9 0x4011aa (pc_eq pc)
        (.inl F4011a0P00.step4011a9) step
        (by first | exact of_decide_eq_true rfl | simp [F4011a0P00.row4011a9,
          GateEffectSite.ofModels, pushR64Effect, subR64Imm32Effect])
      exact .inl (.inl ⟨by rw [rip]; decide, keep ▸ rdx⟩)
    · obtain ⟨rip, keep⟩ := hold_step inv sel F4011a0P00.row4011aa 0x4011b1 (pc_eq pc)
        (.inr (.inl F4011a0P00.step4011aa)) step
        (by first | exact of_decide_eq_true rfl | simp [F4011a0P00.row4011aa,
          GateEffectSite.ofModels, pushR64Effect, subR64Imm32Effect])
      exact .inl (.inl ⟨by rw [rip]; decide, keep ▸ rdx⟩)
    · obtain ⟨rip, keep⟩ := hold_step inv sel F4011a0P00.row4011b1 0x4011b4 (pc_eq pc)
        (.inr (.inr F4011a0P00.step4011b1)) step
        (by first | exact of_decide_eq_true rfl | simp [F4011a0P00.row4011b1,
          GateEffectSite.ofModels, pushR64Effect, subR64Imm32Effect])
      exact .inl (.inl ⟨by rw [rip]; decide, keep ▸ rdx⟩)
    · have atPC : s.RIP = 0x4011b4 := pc_eq pc
      obtain ⟨_, _, flow⟩ := F4011a0P00.step4011b4 inv sel atPC step
      have holds := (F4011a0P00.row4011b4.step m sel atPC step).1
      have wrote : u.regValue .rax =
          ((s.regValue .rdx + 0xffffffffffffffff).setWidth 32).setWidth 64 := holds.writes
      refine .inl (.inr (.inl ⟨by rw [flow.1]; decide, ?_⟩))
      rw [wrote, rdx]
      rfl
  · have atPC : s.RIP = 0x4011b7 := pc_eq pc
    obtain ⟨_, rip, keep, cf, zf⟩ := Census.step_4011b7 m sel atPC step
    refine .inl (.inr (.inr (.inl ⟨by rw [rip]; decide, by rw [keep]; exact rax, ?_⟩)))
    rw [condHolds_7, cf, zf, rax]
    decide
  · have atPC : s.RIP = 0x4011ba := pc_eq pc
    obtain ⟨keep, jump⟩ := branch (cc := 7) (disp := 0xed) inv sel atPC (by decide) (by decide)
      (by decide +kernel) step
    rw [cond] at jump
    refine .inl (.inr (.inr (.inr ⟨by rw [jump]; decide, by rw [keep]; exact rax⟩)))
  · have atPC : s.RIP = 0x4011c0 := pc_eq pc
    obtain ⟨_, _, next⟩ := SpecialRows.step4011c0 inv sel atPC step
    have idx : (GateJumpTable.phase.index s).toNat < GateJumpTable.phase.count := by
      change (s.regValue .rax).toNat < 6
      rw [rax]; decide
    have dest := (next.2 idx).1
    change u.RIP = rodataTarget (0x78 + 8 * (s.regValue .rax).toNat) at dest
    refine .inr ?_
    rw [rax] at dest
    rw [dest]
    exact dispatch.1

end Sub.Pid1OpenSites.Launch.OpenSite
end ProvableZdr.Gate.Proof
