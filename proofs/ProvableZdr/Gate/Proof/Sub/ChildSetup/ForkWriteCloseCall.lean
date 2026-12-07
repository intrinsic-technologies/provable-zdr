import ProvableZdr.Gate.Proof.Sub.ChildSetup.ForkWriteWipe

namespace ProvableZdr.Gate.Proof.Sub.ChildSetup
open Spec Spec.Gate LinuxUser LinuxUserProofs CallSetup Census Census.Prov Pid1Prov CryptoBridge
open X86 X86Proofs X86.UserProcess X86.Helpers Kept Kept.RegRows.R4011a0P08 Pid1OpenSites.NoChild WriteStatus

/-- Taking the fall-through to the descriptor load certifies that the wipe
tested a zero failure byte. -/
theorem inputWrite_at_closeLoad {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (on : Control.selected s) (pc : s.RIP = 0x4033ef) : InputWriteOrigin h s := by
  apply predecessor inv src on pc (by decide +kernel) (fun _ => True) (by simp) _ trivial
  intro pre t v i u es _ before earlier sel _ mem ran
  have ip : t.RIP = 0x4033e9 := pred1 mem (by decide +kernel)
  obtain ⟨ext,_,_,_,_,dest⟩ := Launch.jcc32_exact_step 5 0x2bc before.endpoint.refined.machine sel ip
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) ran
  refine ⟨by unfold KernelTables; rw [ext],fun actual _ => ?_⟩
  rcases dest with ⟨_,taken⟩ | ⟨z,_⟩
  · rw [actual] at taken
    exact absurd taken (by decide)
  · exact beforeCloseBranch before earlier sel ip (by simpa [condHolds] using z)

private abbrev AtPC (pc : BitVec 64) := FromReg pc .rax (fun _ => True)

private theorem next {p target : BitVec 64} (ok : BackOK target.toNat) (one : preds target.toNat = [p.toNat])
    (k : KeepsReg p .rax) (prev : AtPC p) : AtPC target := by
  intro h s w inv src on pc _
  exact keep (target := target) (F := fun _ => True) .rax ok one k @prev inv src on pc trivial

/-- The queued write has survived the successful branch, descriptor load and
slot clear when PID 1 executes the CALL to close its input writer. -/
theorem inputWrite_at_closeCall {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (on : Control.selected s) (pc : s.RIP = 0x403409) : InputWriteOrigin h s := by
  have start : AtPC 0x4033ef := fun i x sel ip _ => inputWrite_at_closeLoad i x sel ip
  have p1 : AtPC 0x4033f6 := next (target := 0x4033f6) (by decide +kernel) (by decide +kernel)
    (keeps_fast F4011a0P08.row4033ef reg4033ef .rax (by decide)) @start
  have p2 : AtPC 0x403400 := next (target := 0x403400) (by decide +kernel) (by decide +kernel)
    (keeps_fast F4011a0P08.row4033f6 reg4033f6 .rax (by decide)) @p1
  have p3 : AtPC 0x403403 := next (target := 0x403403) (by decide +kernel) (by decide +kernel)
    (keeps_fast F4011a0P08.row403400 reg403400 .rax (by decide)) @p2
  exact next (p := 0x403403) (target := 0x403409) (by decide +kernel) (by decide +kernel)
    (keeps_jump .rax) @p3 inv src on pc trivial

end ProvableZdr.Gate.Proof.Sub.ChildSetup
