import ProvableZdr.Gate.Proof.Sub.ChildSetup.RenderRules

namespace ProvableZdr.Gate.Proof.Sub.ChildSetup.Format
open Spec Spec.Gate LinuxUser LinuxUser.Machine X86 X86Proofs LinuxUserProofs LinuxUserProofs.Bridge Census CallSetup Launch

theorem sameFacts {s u : KernelState} (regs : u.GPR = s.GPR)
    (flags : StatusFlags.ofRFLAGS u.RFLAGS = StatusFlags.ofRFLAGS s.RFLAGS) (facts : List Fact)
    (old : satisfies s facts) : satisfies u facts := by
  induction facts with
  | nil => trivial
  | cons f fs ih =>
    cases f with
    | reg r v => exact ⟨(show u.regValue r = s.regValue r by simp only [State.regValue,regs]).trans old.1,ih old.2⟩
    | zf f => exact ⟨(congrArg StatusFlags.ZF flags).trans old.1,ih old.2⟩
    | cf f => exact ⟨(congrArg StatusFlags.CF flags).trans old.1,ih old.2⟩

private theorem Holds.jump {pc dst req j s u} (old : Holds pc req j s)
    (ext : u.external = s.external) (regs : u.GPR = s.GPR)
    (flags : StatusFlags.ofRFLAGS u.RFLAGS = StatusFlags.ofRFLAGS s.RFLAGS)
    (count : (point dst req j).count ≤ (point pc req j).count)
    (guard : (point dst req j).guard) (cpu : satisfies s (point dst req j).facts) : Holds dst req j u := by
  have same (a : Nat) : Control.gateByte u a = Control.gateByte s a := by simp only [Control.gateByte,ext]
  exact ⟨fun _ lt => (same _).trans (old.input _ lt),fun _ lt => (same _).trans (old.output _ (Nat.lt_of_lt_of_le lt count)),
    guard,sameFacts regs flags _ cpu⟩

set_option hygiene false in
local macro "follow_branch " dst:num : tactic => `(tactic|
  (have dest : u.RIP = word $dst := target.trans (by decide)
   rw [dest]
   change ∃ k, Holds $dst req k u
   refine ⟨j,old.jump ext regs flags ?_ ?_ ?_⟩
   all_goals simp only [point,satisfies]
   all_goals repeat' apply And.intro
   all_goals first | trivial | assumption | omega | (solve | simp_all only [Nat.add_zero])))

theorem branchFirstLength : Advance 0x402c8d := by
  format_start
  obtain ⟨ax,cx,flag,_⟩ := facts
  obtain ⟨ext,regs,flags,_,_,branch⟩ := jcc32_exact_step 4 0x645 inv.endpoint.refined.machine sel pc
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) run
  rcases branch with ⟨cond,target⟩ | ⟨cond,target⟩
  · change zero s = true at cond
    rw [flag] at cond
    have value : lengthAt req 0 = 0 := by simpa using cond
    have r13 := (firstFormatStage inv src sel (by rw [pc]; decide)).hr13Pre (by rw [pc]; decide)
    have cursor : s.regValue .r13 = word (lengthAt req 0) := by rw [value]; exact r13
    follow_branch 0x4032d8
  · change zero s = false at cond
    rw [flag] at cond
    have value : lengthAt req 0 ≠ 0 := by simpa using cond
    follow_branch 0x402c93

theorem checkFirstRoom : Advance 0x402cb7 := by
  format_start
  obtain ⟨ax,dx,si,di,cx,_⟩ := facts
  obtain ⟨ext,regs,flags,_,_,branch⟩ := jcc32_exact_step 4 0x313a inv.endpoint.refined.machine sel pc
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) run
  rcases branch with ⟨cond,target⟩ | ⟨cond,target⟩
  · follow_branch 0x405df7
  · follow_branch 0x402cbd

theorem branchFirstEnd : Advance 0x402ce5 := by
  format_start
  obtain ⟨flag,atByte,ax,dx,si,di,cx,_⟩ := facts
  obtain ⟨ext,regs,flags,_,_,branch⟩ := jcc32_exact_step 4 0x5dc inv.endpoint.refined.machine sel pc
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) run
  rcases branch with ⟨cond,target⟩ | ⟨cond,target⟩
  · change zero s = true at cond
    rw [flag] at cond
    have value : j+1 = lengthAt req 0 := by simpa using cond
    follow_branch 0x4032c7
  · change zero s = false at cond
    rw [flag] at cond
    have value : j+1 ≠ lengthAt req 0 := by simpa using cond
    follow_branch 0x402ceb

theorem branchPairEnd : Advance 0x402d13 := by
  format_start
  obtain ⟨flag,ax,dx,si,di,cx,_⟩ := facts
  obtain ⟨ext,regs,flags,_,_,branch⟩ := jcc8_exact_step 5 0x9b inv.endpoint.refined.machine sel pc
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) run
  rcases branch with ⟨cond,target⟩ | ⟨cond,target⟩
  · change (!zero s) = true at cond
    rw [flag] at cond
    have value : j ≠ lengthAt req 0 := by simpa using cond
    follow_branch 0x402cb0
  · change (!zero s) = false at cond
    rw [flag] at cond
    have value : j = lengthAt req 0 := by simpa using cond
    follow_branch 0x402d15

theorem checkFirstLF : Advance 0x4032d2 := by
  format_start
  obtain ⟨ax,r13,_⟩ := facts
  obtain ⟨ext,regs,flags,_,_,branch⟩ := jcc32_exact_step 3 0x2b29 inv.endpoint.refined.machine sel pc
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) run
  rcases branch with ⟨cond,target⟩ | ⟨cond,target⟩
  · follow_branch 0x405e01
  · follow_branch 0x4032d8

theorem branchSecondLength : Advance 0x403300 := by
  format_start
  obtain ⟨ax,r13,flag,_⟩ := facts
  obtain ⟨ext,regs,flags,_,_,branch⟩ := jcc8_exact_step 4 0x45 inv.endpoint.refined.machine sel pc
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) run
  rcases branch with ⟨cond,target⟩ | ⟨cond,target⟩
  · change zero s = true at cond
    rw [flag] at cond
    have value : lengthAt req 512 = 0 := by simpa using cond
    follow_branch 0x403347
  · change zero s = false at cond
    rw [flag] at cond
    have value : lengthAt req 512 ≠ 0 := by simpa using cond
    follow_branch 0x403302

theorem checkSecondRoom : Advance 0x403317 := by
  format_start
  obtain ⟨ax,dx,cx,r13,_⟩ := facts
  obtain ⟨ext,regs,flags,_,_,branch⟩ := jcc32_exact_step 4 0x2ada inv.endpoint.refined.machine sel pc
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) run
  rcases branch with ⟨cond,target⟩ | ⟨cond,target⟩
  · follow_branch 0x405df7
  · follow_branch 0x40331d

theorem branchSecondEnd : Advance 0x403345 := by
  format_start
  obtain ⟨flag,ax,dx,cx,r13,_⟩ := facts
  obtain ⟨ext,regs,flags,_,_,branch⟩ := jcc8_exact_step 5 0xc9 inv.endpoint.refined.machine sel pc
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) run
  rcases branch with ⟨cond,target⟩ | ⟨cond,target⟩
  · change (!zero s) = true at cond
    rw [flag] at cond
    have value : lengthAt req 512 ≠ j := by simpa using cond
    follow_branch 0x403310
  · change (!zero s) = false at cond
    rw [flag] at cond
    have value : lengthAt req 512 = j := by simpa using cond
    follow_branch 0x403347

theorem checkFinalLF : Advance 0x40334e := by
  format_start
  obtain ⟨r13,_⟩ := facts
  obtain ⟨ext,regs,flags,_,_,branch⟩ := jcc32_exact_step 3 0x2aad inv.endpoint.refined.machine sel pc
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) run
  rcases branch with ⟨cond,target⟩ | ⟨cond,target⟩
  · follow_branch 0x405e01
  · follow_branch 0x403354

theorem jumpFirstEnd : Advance 0x402d1b := by
  format_start
  obtain ⟨ax,r13,_⟩ := facts
  obtain ⟨ext,regs,flags,_,_,target⟩ := jmp32_exact_step 0x5ab inv.endpoint.refined.machine sel pc
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) run
  follow_branch 0x4032cb

end ProvableZdr.Gate.Proof.Sub.ChildSetup.Format
