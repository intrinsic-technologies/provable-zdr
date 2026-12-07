import ProvableZdr.Gate.Proof.Sub.EmitCuts.TruncateHistory
import ProvableZdr.Gate.Proof.Sub.ChildExec.CredentialOrder

namespace ProvableZdr.Gate.Proof.Sub.EmitCuts.TruncateLoop
open Spec Spec.Gate LinuxUser LinuxUser.Machine Contracts.Attempt Kept Census Census.Prov

private theorem flagsAt {h s task entry} (src : SourceFacts h s)
    (found : s.external.task? pid1 = some task) (saved : Coverage.Carries task.phase entry)
    (nr : (Engine.syscallNumber entry.context).toNat = 2)
    (flags : (Engine.syscallArguments entry.context).arg2 = 0x80201) :
    (Pid1Prov.savedIssueContext entry).RIP.toNat = 0x4003e6 := by
  let ctx := Pid1Prov.savedIssueContext entry
  have row := PhaseSrc.saved_row src.machine found saved
  rw [nr] at row
  have sites : ∀ a ∈ Coverage.syscallRows, a.2 = 2 →
      a.1 = 0x400386 ∨ a.1 = 0x4003a6 ∨ a.1 = 0x4003c6 ∨ a.1 = 0x4003e6 := by decide +kernel
  have range := (syscall_fn row).1
  have shown := ((parts_of_src src).table.2 task found).2 entry saved
    (by simp [gateTable,range])
  obtain ⟨c,mem,holds⟩ := cases_of_table shown
  have literal {pc n : Nat} (pos : ctx.RIP.toNat = pc)
      (checked : (casesAt pc).all (fun c => decide (exactValue .rsi n ∈ c.values)) = true) :
      (Engine.syscallArguments entry.context).arg2.toNat = n := by
    change c ∈ casesAt ctx.RIP.toNat at mem
    rw [pos] at mem
    exact exactValue_iff.mp (holds.1 _ (of_decide_eq_true (List.all_eq_true.mp checked _ mem)))
  rcases sites _ row rfl with at0 | at1 | at2 | at3
  · have value := literal (n := 0x80000) at0 (by decide +kernel)
    rw [flags] at value; contradiction
  · have value := literal (n := 0x80002) at1 (by decide +kernel)
    rw [flags] at value; contradiction
  · have value := literal (n := 0x800c1) at2 (by decide +kernel)
    rw [flags] at value; contradiction
  · exact at3

/-- A completed truncating open identifies its saved instruction among all four
PID-1 open wrappers. The source table supplies each wrapper's immediate flags. -/
theorem truncation_position {g : List Edge} {x : Edge}
    (src : SourceFacts g x.before) (edge : TruncGuard.TruncEdge x) :
    ∃ ctx, Here x.before ctx ∧ ctx.RIP.toNat = 0x4003e6 := by
  obtain ⟨c,_,seen,who,_,nr,flags⟩ := edge
  obtain ⟨task,entry,found,carry,num,args,_⟩ := MTruncate.pid1_record_entry seen who
  exact ⟨_,.inr ⟨_,_,found,carry,rfl⟩,flagsAt src found carry (num.symm.trans nr) (args ▸ flags)⟩

end ProvableZdr.Gate.Proof.Sub.EmitCuts.TruncateLoop
