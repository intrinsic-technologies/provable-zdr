import ProvableZdr.Gate.Proof.Sub.Pid1OpenSites.Launch.ReqArmStatic

/-! # The REQ/END dispatch, row by row

`r12d` holds the frame kind (2 or 6) at `0x400e89` and `0x400e90`; `mov edx, r12d` at `0x400e97`
copies it to `rdx`, which survives `0x400e9a`, the CALL `0x400e9d`, `record_phase` up to its CALL
`0x400020` and `gate_phase`'s prologue; `lea eax, [rdx-1]` at `0x4011b4` gives `rax ∈ {1, 5}`;
`cmp eax, 5` at `0x4011b7` clears `ja` at `0x4011ba`; the indexed JMP at `0x4011c0` lands on rows 1
and 5, both the REQ/END handler `0x4011c7`. (Method of `Sub.WeightsArm`'s `pro_step`.) -/

namespace ProvableZdr.Gate.Proof
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUserProofs.Bridge X86 X86Proofs X86.UserProcess
open Census CallSetup CryptoBridge

namespace Sub.Pid1OpenSites.Launch.ReqArm

open LinuxUser.Machine (ThreadContext)

theorem capture_get (s : KernelState) (r : X86.Syntax.Reg) :
    (ThreadContext.capture s).get r = s.regValue r := by
  cases r <;> rfl

theorem capture_rip (s : KernelState) : (ThreadContext.capture s).RIP = s.RIP := rfl

theorem capture_rflags (s : KernelState) : (ThreadContext.capture s).RFLAGS = s.RFLAGS := rfl

/-- The frame kind: REQ or END. -/
def Kind32 (x : BitVec 32) : Prop := x = 2 ∨ x = 6

/-- The frame kind in `rdx`, zero-extended. -/
def Kind64 (x : BitVec 64) : Prop := x = 2 ∨ x = 6

/-- The prologue PCs of `gate_phase` that carry the kind in `rdx`. -/
def proRdxPCs : List Nat :=
  [0x4011a0, 0x4011a1, 0x4011a3, 0x4011a5, 0x4011a7, 0x4011a9, 0x4011aa, 0x4011b1, 0x4011b4]

/-- The dispatch facts at a prologue PC of `gate_phase` entered from the REQ/END arm. -/
def PTag (ctx : ThreadContext) : Prop :=
  (ctx.RIP.toNat ∈ proRdxPCs ∧ Kind64 (ctx.get .rdx)) ∨
  (ctx.RIP.toNat = 0x4011b7 ∧ (ctx.get .rax = 1 ∨ ctx.get .rax = 5)) ∨
  (ctx.RIP.toNat = 0x4011ba ∧ (ctx.get .rax = 1 ∨ ctx.get .rax = 5) ∧
    condHolds 7 (StatusFlags.ofRFLAGS ctx.RFLAGS) = false) ∨
  (ctx.RIP.toNat = 0x4011c0 ∧ (ctx.get .rax = 1 ∨ ctx.get .rax = 5))

theorem PTag.mem {ctx : ThreadContext} (tag : PTag ctx) : ctx.RIP.toNat ∈ proPCs := by
  rcases tag with ⟨m, _⟩ | ⟨e, _⟩ | ⟨e, _⟩ | ⟨e, _⟩
  · exact (by decide : ∀ x ∈ proRdxPCs, x ∈ proPCs) _ m
  all_goals rw [e]; decide

theorem hold_reg {h s i u es} (row : GateEffectSite) (m : Control.MachineControl h s)
    (sel : Control.selected s) (pc : s.RIP = row.pc) (step : Engine.step P s (.run i) = .next u es)
    (free : Component.reg 2 ∉ (row.effect (attemptState s i.bits)).components) :
    u.regValue .rdx = s.regValue .rdx :=
  (row.step m sel pc step).1.agrees.agree (.reg 2) free rfl

theorem hold_r12 {h s i u es} (row : GateEffectSite) (m : Control.MachineControl h s)
    (sel : Control.selected s) (pc : s.RIP = row.pc) (step : Engine.step P s (.run i) = .next u es)
    (free : Component.reg 12 ∉ (row.effect (attemptState s i.bits)).components) :
    u.regValue .r12 = s.regValue .r12 :=
  (row.step m sel pc step).1.agrees.agree (.reg 12) free rfl

theorem branch {h s w i u es} {p : BitVec 64} {cc : BitVec 4} {disp : BitVec 32}
    (inv : Invariant installed h s w) (sel : Control.selected s)
    (pc : s.RIP = p) (lo : 0x400000 ≤ p.toNat) (hi : p.toNat < 0x407000)
    (check : (JumpForm.jcc32 cc disp).check p = true) (step : Engine.step P s (.run i) = .next u es) :
    u.regValue .rax = s.regValue .rax ∧
      u.RIP = if condHolds cc (StatusFlags.ofRFLAGS s.RFLAGS) then (JumpForm.jcc32 cc disp).target p
        else BitVec.add p 6 := by
  obtain ⟨_, _, regs, dest⟩ := Receive.jumpForm_step_exact (.jcc32 cc disp)
    inv.endpoint.refined.machine sel (pc ▸ lo) (pc ▸ hi) (pc ▸ check) step
  exact ⟨congrArg (fun gprs => gprs[gprIndex 0]) regs, pc ▸ dest⟩

theorem pc_eq {s : KernelState} {n : Nat} (pc : s.RIP.toNat = n) (small : n < 2 ^ 64 := by decide) :
    s.RIP = BitVec.ofNat 64 n :=
  BitVec.eq_of_toNat_eq (by rw [pc]; simp [Nat.mod_eq_of_lt small])

/-! ## The arm head and `record_phase` keep the kind -/

theorem e89_r12 {h s w i u es} (inv : Invariant installed h s w) (sel : Control.selected s)
    (pc : s.RIP = 0x400e89) (step : Engine.step P s (.run i) = .next u es) :
    u.regValue .r12 = s.regValue .r12 :=
  hold_r12 F400980P1.row400e89 inv.endpoint.refined.machine sel pc step
    (by first | exact of_decide_eq_true rfl | simp [F400980P1.row400e89, GateEffectSite.ofModels])

theorem e90_r12 {h s w i u es} (inv : Invariant installed h s w) (sel : Control.selected s)
    (pc : s.RIP = 0x400e90) (step : Engine.step P s (.run i) = .next u es) :
    u.regValue .r12 = s.regValue .r12 :=
  hold_r12 F400980P1.row400e90 inv.endpoint.refined.machine sel pc step
    (by first | exact of_decide_eq_true rfl | simp [F400980P1.row400e90, GateEffectSite.ofModels])

theorem e97_rdx {h s w i u es} (inv : Invariant installed h s w) (sel : Control.selected s)
    (pc : s.RIP = 0x400e97) (step : Engine.step P s (.run i) = .next u es)
    (kind : Kind32 ((s.regValue .r12).setWidth 32)) : Kind64 (u.regValue .rdx) := by
  obtain ⟨eff, _⟩ := F400980P1.row400e97.step inv.endpoint.refined.machine sel pc step
  have w : u.regValue .rdx = ((s.regValue .r12).setWidth 32).setWidth 64 := eff.writes
  rw [w]
  rcases kind with k | k <;> rw [k]
  · exact .inl rfl
  · exact .inr rfl

theorem e9a_rdx {h s w i u es} (inv : Invariant installed h s w) (sel : Control.selected s)
    (pc : s.RIP = 0x400e9a) (step : Engine.step P s (.run i) = .next u es) :
    u.regValue .rdx = s.regValue .rdx :=
  hold_reg F400980P1.row400e9a inv.endpoint.refined.machine sel pc step
    (by first | exact of_decide_eq_true rfl | simp [F400980P1.row400e9a, GateEffectSite.ofModels])

theorem e9d_rdx {h s w i u es} (inv : Invariant installed h s w) (sel : Control.selected s)
    (pc : s.RIP = 0x400e9d) (step : Engine.step P s (.run i) = .next u es) :
    u.regValue .rdx = s.regValue .rdx := by
  obtain ⟨_, _, _, _, _, regs, _⟩ := Receive.direct_call_exec (dest := 0x400014)
    inv.endpoint.refined.machine sel (by rw [pc]; decide +kernel) (by rw [pc]; decide +kernel) step
  exact regs 2 (by decide)

theorem rec_rdx {h s w i u es} (inv : Invariant installed h s w) (sel : Control.selected s)
    (pc : s.RIP.toNat ∈ recPCs) (step : Engine.step P s (.run i) = .next u es) :
    u.regValue .rdx = s.regValue .rdx := by
  have m := inv.endpoint.refined.machine
  simp only [recPCs, List.mem_cons, List.not_mem_nil, or_false] at pc
  rcases pc with pc | pc | pc | pc
  · have atPC : s.RIP = 0x400014 := pc_eq pc
    exact hold_reg F400014.row400014 m sel atPC step (by first | exact of_decide_eq_true rfl |
      simp [F400014.row400014, GateEffectSite.ofModels, pushR64Effect, subR64Imm32Effect])
  · have atPC : s.RIP = 0x400016 := pc_eq pc
    exact hold_reg F400014.row400016 m sel atPC step (by first | exact of_decide_eq_true rfl |
      simp [F400014.row400016, GateEffectSite.ofModels, pushR64Effect, subR64Imm32Effect])
  · have atPC : s.RIP = 0x400019 := pc_eq pc
    exact hold_reg F400014.row400019 m sel atPC step (by first | exact of_decide_eq_true rfl |
      simp [F400014.row400019, GateEffectSite.ofModels, pushR64Effect, subR64Imm32Effect])
  · have atPC : s.RIP = 0x400020 := pc_eq pc
    obtain ⟨_, _, _, _, _, regs, _⟩ := Receive.direct_call_exec (dest := 0x4011a0) m sel
      (by rw [atPC]; decide +kernel) (by rw [atPC]; decide +kernel) step
    exact regs 2 (by decide)

/-! ## `gate_phase`'s prologue and dispatch -/

theorem hold_step {h s w i u es} (inv : Invariant installed h s w) (sel : Control.selected s)
    (row : GateEffectSite) (next : BitVec 64) (pc : s.RIP = row.pc)
    (spec : StepSpec row.pc (.ord (.add 0xfffffffffffffff8) (.fall next)) ∨
      StepSpec row.pc (.ord (.add 0xfffffffffffffa08) (.fall next)) ∨
      StepSpec row.pc (.ord .keep (.fall next)))
    (step : Engine.step P s (.run i) = .next u es)
    (free : Component.reg 2 ∉ (row.effect (attemptState s i.bits)).components) :
    u.RIP = next ∧ u.regValue .rdx = s.regValue .rdx := by
  refine ⟨?_, hold_reg row inv.endpoint.refined.machine sel pc step free⟩
  rcases spec with sp | sp | sp
  · exact (sp inv sel pc step).2.2.1
  · exact (sp inv sel pc step).2.2.1
  · exact (sp inv sel pc step).2.2.1

set_option maxRecDepth 8192 in
/-- One step on `gate_phase`'s prologue from the REQ/END arm: the next prologue PC with its fact,
or the REQ/END handler `0x4011c7`. -/
theorem pro_step {h s w i u es} (inv : Invariant installed h s w) (sel : Control.selected s)
    (tag : PTag (ThreadContext.capture s)) (step : Engine.step P s (.run i) = .next u es) :
    PTag (ThreadContext.capture u) ∨ u.RIP.toNat = 0x4011c7 := by
  have m := inv.endpoint.refined.machine
  simp only [PTag, capture_get, capture_rip, capture_rflags] at tag ⊢
  rcases tag with ⟨pcm, rdx⟩ | ⟨pc, rax⟩ | ⟨pc, rax, cond⟩ | ⟨pc, rax⟩
  · simp only [proRdxPCs, List.mem_cons, List.not_mem_nil, or_false] at pcm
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
      rw [wrote]
      rcases rdx with r | r <;> rw [r]
      · exact .inl rfl
      · exact .inr rfl
  · have atPC : s.RIP = 0x4011b7 := pc_eq pc
    obtain ⟨_, rip, keep, cf, zf⟩ := Census.step_4011b7 m sel atPC step
    refine .inl (.inr (.inr (.inl ⟨by rw [rip]; decide, by rw [keep]; exact rax, ?_⟩)))
    rw [condHolds_7, cf, zf]
    rcases rax with r | r <;> rw [r] <;> decide
  · have atPC : s.RIP = 0x4011ba := pc_eq pc
    obtain ⟨keep, jump⟩ := branch (cc := 7) (disp := 0xed) inv sel atPC (by decide) (by decide)
      (by decide +kernel) step
    rw [cond] at jump
    refine .inl (.inr (.inr (.inr ⟨by rw [jump]; decide, by rw [keep]; exact rax⟩)))
  · have atPC : s.RIP = 0x4011c0 := pc_eq pc
    obtain ⟨_, _, next⟩ := SpecialRows.step4011c0 inv sel atPC step
    have idx : (GateJumpTable.phase.index s).toNat < GateJumpTable.phase.count := by
      change (s.regValue .rax).toNat < 6
      rcases rax with r | r <;> rw [r] <;> decide
    have dest := (next.2 idx).1
    change u.RIP = rodataTarget (0x78 + 8 * (s.regValue .rax).toNat) at dest
    refine .inr ?_
    rcases rax with r | r <;> rw [r] at dest <;> rw [dest]
    · exact dispatch.1
    · exact dispatch.2

end Sub.Pid1OpenSites.Launch.ReqArm
end ProvableZdr.Gate.Proof
