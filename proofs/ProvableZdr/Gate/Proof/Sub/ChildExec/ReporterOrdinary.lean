import ProvableZdr.Gate.Proof.Sub.ChildExec.ReporterPosition

namespace ProvableZdr.Gate.Proof.Sub.ChildExec.ReporterExit
open Spec Spec.Gate LinuxUser LinuxUserProofs Extra Extra.ChildTrack X86 X86Proofs
open Census CallSetup

/-- A control transfer that stays before the write, stays in the exit arm, or
lands in the pause arm needs no new syscall observation. -/
def Plain (a b : Nat) : Prop :=
  (place a = .beforeWrite ∧ place b = .beforeWrite) ∨
    (place a = .exitArm ∧ place b = .exitArm) ∨ place b = .pauseArm

instance (a b : Nat) : Decidable (Plain a b) := by unfold Plain; infer_instance

theorem plain_rows {s u : KernelState} {tid status xs a b} (owner : KernelData.UserExecution s.external tid)
    (old : Positions s tid status xs) (new_ : taskResume? u tid = some (live u))
    (src : s.RIP.toNat = a) (dst : u.RIP.toNat = b) (side : Plain a b) : Positions u tid status xs := by
  have before := old _ (resume_live owner)
  change Row tid status xs (live s) (place s.RIP.toNat) at before
  rw [src] at before
  intro r hr
  cases Option.some.inj (new_.symm.trans hr)
  change Row tid status xs (live u) (place u.RIP.toNat)
  rw [dst]
  rcases side with ⟨left,right⟩ | ⟨left,right⟩ | right
  · rw [left] at before; rw [right]; exact before
  · rw [left] at before; rw [right]; exact before
  · rw [right]; trivial

private theorem reg_table {a site} (member : a ∈ failPcs)
    (found : reporterReg? a = some site) (other : a ≠ 0x405dd2) : Plain a site.next.toNat := by
  have check := (by decide +kernel : ∀ n ∈ failPcs, n ≠ 0x405dd2 →
    ((reporterReg? n).map (fun site => decide (Plain n site.next.toNat))).getD true = true) a member other
  simpa [found] using check

theorem register_rows {s u : KernelState} {tid p status xs i es site} (frame : ReporterStep.Frame s tid p)
    (owner : KernelData.UserExecution s.external tid) (old : Positions s tid status xs)
    (member : s.RIP.toNat ∈ failPcs) (table : reporterReg? s.RIP.toNat = some site) (step : Engine.step P s (.run i) = .next u es) :
    Positions u tid status xs := by
  have here := BitVec.toNat_inj.mp site.pc.symm
  obtain ⟨_,run,_,eff,ext⟩ := census_run site.row owner (user_execution_lookup owner)
    (frame.memory _ (TaskAt.lookup owner.toTaskAt)).1 i (frame.cpu.ready owner i) here (site.guard _ here)
  obtain ⟨rfl,rfl⟩ := Step.Result.next.inj (step.symm.trans run)
  have same := ext.trans (site.external _ _)
  by_cases cmp : s.RIP.toNat = 0x405dd2
  · have pc : s.RIP = 0x405dd2 := BitVec.toNat_inj.mp cmp
    obtain ⟨ip,z⟩ := reporterCompare frame owner pc step
    have prior := old _ (resume_live owner)
    change Row tid status xs (live s) (place s.RIP.toNat) at prior
    rw [cmp] at prior
    change s.regValue .rax = 1 → ExitAllowed tid status xs at prior
    intro r hr
    cases Option.some.inj ((live_frame owner same).symm.trans hr)
    change Row tid status xs (live u) (place u.RIP.toNat)
    rw [ip]
    change (StatusFlags.ofRFLAGS u.RFLAGS).ZF = true → _
    exact fun flag => prior (beq_iff_eq.mp (z.symm.trans flag))
  · exact plain_rows owner old (live_frame owner same) rfl
      (congrArg BitVec.toNat (eff.rip.trans (site.fall _))) (reg_table member table cmp)

private theorem jmp_table {addr : BitVec 64} {site} (found : reporterJump? addr = some site)
    (plain : addr.toNat ≠ 0x405dd6) :
    Plain addr.toNat (site.form.target addr).toNat ∧
      (site.form.conditional = true → Plain addr.toNat (addr+BitVec.ofNat 64 site.form.length).toNat) := by
  unfold reporterJump? at found
  split at found <;> cases found <;> first | contradiction | decide +kernel

theorem jump_rows {s u : KernelState} {tid p status xs i es site} (frame : ReporterStep.Frame s tid p)
    (owner : KernelData.UserExecution s.external tid) (old : Positions s tid status xs)
    (table : reporterJump? s.RIP = some site) (step : Engine.step P s (.run i) = .next u es) :
    Positions u tid status xs := by
  obtain ⟨_,run,_,same,_,rip⟩ := region_jump site.form owner (user_execution_lookup owner)
    (frame.memory _ (TaskAt.lookup owner.toTaskAt)).1 i (frame.cpu.ready owner i) rfl site.checked
  obtain ⟨rfl,rfl⟩ := Step.Result.next.inj (step.symm.trans run)
  by_cases branch : s.RIP.toNat = 0x405dd6
  · have pc : s.RIP = 0x405dd6 := BitVec.toNat_inj.mp branch
    have target := reporterBranch frame owner pc step
    have before := old _ (resume_live owner)
    change Row tid status xs (live s) (place s.RIP.toNat) at before
    rw [branch] at before
    change (StatusFlags.ofRFLAGS s.RFLAGS).ZF = true → ExitAllowed tid status xs at before
    intro r hr
    cases Option.some.inj ((live_frame owner same).symm.trans hr)
    change Row tid status xs (live u) (place u.RIP.toNat)
    rw [target]
    cases z : (StatusFlags.ofRFLAGS s.RFLAGS).ZF with
    | false => trivial
    | true => exact before z
  · obtain ⟨take,fall⟩ := jmp_table table branch
    apply plain_rows owner old (live_frame owner same) rfl rfl
    rw [rip]
    cases flag : jumpTaken s site.form with
    | true => exact take
    | false =>
      apply fall
      cases form : site.form <;> simp_all [jumpTaken,JumpForm.conditional]

end ProvableZdr.Gate.Proof.Sub.ChildExec.ReporterExit
