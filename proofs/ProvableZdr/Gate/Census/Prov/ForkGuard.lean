import ProvableZdr.Gate.Census.Prov.ClockForkPath
import ProvableZdr.Gate.Contracts.Launch.DeadlinesPrepPipes

namespace ProvableZdr.Gate.Proof.Census.Prov
open Spec Spec.Gate LinuxUser LinuxUserProofs CryptoBridge CallSetup Receive Census.F4011a0P09
open X86 X86.Machine X86.UserProcess X86.Helpers X86Proofs

private def prepGuard : InstructionPath := ⟨fun j => BitVec.ofNat 64 ([0x40379c,0x40379f,0x4037a5].getD j 0),2⟩

private def prepStatus (j : Nat) (s : KernelState) : Prop :=
  if j = 1 then (StatusFlags.ofRFLAGS s.RFLAGS).ZF = ((s.regValue .r13).extractLsb' 0 8 == 0)
  else (s.regValue .r13).extractLsb' 0 8 = 0

set_option maxRecDepth 4096 in
/-- Taking the fork branch means that the test of the preparation error byte was zero.
Idle interleavings between TEST and JNE keep both that register and the flags. -/
theorem prepByte_at_forkCall {h s w} (inv : Invariant installed h s w)
    (past : PriorTransfers h) (atCall : parentAt s 0x4037a5) :
    (s.regValue .r13).extractLsb' 0 8 = 0 := by
  apply (historyField_of_path_steps_when (b := prepGuard) PriorTransfers
    (fun {h e} old {pre a tail} split => old (pre := pre) (post := tail ++ [e]) (by simp [split]))
    (fun prior reached => prior.noExceptional reached (by unfold ProtectedInterior; decide +kernel) (by decide +kernel))
    0 (fun j _ t => prepStatus j t) (by decide +kernel)
    (fun {j pre} e view held => by
      unfold prepStatus at held ⊢
      rw [view.cpu]; exact held)
    _ past inv (k := 2) (by decide) (by decide) atCall).2
  intro j _ pre t v i u es next _ prior on pc previous step _ dst
  have casesJ : j.val = 0 ∨ j.val = 1 := by have := j.isLt; change j.val < 2 at this; omega
  rcases casesJ with test | branch
  · rw [test] at pc ⊢
    obtain ⟨effect,_,ext⟩ := row40379c.step prior.endpoint.refined.machine on pc step
    have flags := Launch.testFlags8_self_z (u := u) (b := (t.regValue .r13).extractLsb' 0 8) effect.flags
    have reg : u.regValue .r13 = t.regValue .r13 := effect.agrees.agree (.reg 13) (of_decide_eq_true rfl) rfl
    exact ⟨by unfold KernelTables; rw [ext],flags.trans (by rw [reg])⟩
  · rw [branch] at pc previous dst ⊢
    have site : t.RIP = 0x40379f := pc
    let form : JumpForm := .jcc32 5 0x2bc
    obtain ⟨_,ext,registers,ip⟩ := jumpForm_step_exact form prior.endpoint.refined.machine on
      (by rw [site]; decide) (by rw [site]; decide) (by rw [site]; decide +kernel) step
    have sel : Control.selected u := by simpa only [Control.selected,ext] using on
    obtain ⟨ctx,seen,loc⟩ := dst
    cases Option.some.inj ((Control.activeContext sel.1 sel.2).symm.trans seen)
    have dest : u.RIP = 0x4037a5 := loc
    have test := previous (by decide)
    change (StatusFlags.ofRFLAGS t.RFLAGS).ZF = ((t.regValue .r13).extractLsb' 0 8 == 0) at test
    have clear : (StatusFlags.ofRFLAGS t.RFLAGS).ZF = true := by
      cases z : (StatusFlags.ofRFLAGS t.RFLAGS).ZF with
      | true => rfl
      | false =>
        have taken : condHolds 5 (StatusFlags.ofRFLAGS t.RFLAGS) = true := by
          change (!(StatusFlags.ofRFLAGS t.RFLAGS).ZF) = true; rw [z]; rfl
        change u.RIP = if condHolds 5 _ then form.target t.RIP else _ at ip
        simp only [taken,ite_true,site,dest] at ip
        exact ((by decide : (0x4037a5 : BitVec 64) ≠ form.target 0x40379f) ip).elim
    have same : u.regValue .r13 = t.regValue .r13 := congrArg (fun regs => regs[13]) registers
    refine ⟨by unfold KernelTables; rw [ext],?_⟩
    change (u.regValue .r13).extractLsb' 0 8 = 0
    rw [same]; exact beq_iff_eq.mp (test.symm.trans clear)

end ProvableZdr.Gate.Proof.Census.Prov
