import ProvableZdr.Gate.Proof.Sub.EmitCuts.TruncatePosition

namespace ProvableZdr.Gate.Proof.Sub.EmitCuts.TruncateLoop
open Spec Spec.Gate LinuxUser LinuxUser.Machine Contracts.Attempt Kept Census Census.Prov Cleanup

/-- The issue table fixes the three immediate operands of the truncating open. -/
private theorem openOperands {h s task entry} (src : SourceFacts h s)
    (found : s.external.task? pid1 = some task) (carry : Coverage.Carries task.phase entry)
    (pc : (Pid1Prov.savedIssueContext entry).RIP.toNat = 0x4003e6) :
    let args := Engine.syscallArguments entry.context
    args.arg1 = 0x4070ef ∧ args.arg2 = 0x80201 ∧ args.arg3 = 0 := by
  let ctx := Pid1Prov.savedIssueContext entry
  have shown := ((parts_of_src src).table.2 task found).2 entry carry
    (by simp [gateTable,pc]; decide +kernel)
  obtain ⟨c,mem,holds⟩ := cases_of_table shown
  change c ∈ casesAt (Pid1Prov.savedIssueContext entry).RIP.toNat at mem
  rw [pc] at mem
  have lit (r : X86.Syntax.Reg) (n : Nat)
      (check : (casesAt 0x4003e6).all (fun c => decide (exactValue r n ∈ c.values)) = true) :
      (ctx.get r).toNat = n :=
    exactValue_iff.mp (holds.1 _ (of_decide_eq_true (List.all_eq_true.mp check _ mem)))
  exact ⟨BitVec.eq_of_toNat_eq (lit .rdi _ (by decide +kernel)),
    BitVec.eq_of_toNat_eq (lit .rsi _ (by decide +kernel)),
    BitVec.eq_of_toNat_eq (lit .rdx _ (by decide +kernel))⟩

/-- A negative result other than ENOENT puts the monitor into the retry phase. -/
theorem failed_open_phase {g w n ctx} {e : Edge} {c : Call}
    (inv : Invariant installed g e.before w) (src : SourceFacts g e.before)
    (here : Here e.before ctx) (pc : ctx.RIP.toNat = 0x4003e6)
    (step : Engine.step P e.before e.decision = .next e.after e.events)
    (seen : e.call = some c) (who : c.tid = pid1) (value : c.result = some n)
    (negative : n < 0) (retry : n ≠ -2)
    (initial : (monAt installed g).session.phase ≠ .retryTruncate ∧
      (monAt installed g).session.phase ≠ .paused) :
    (monAt installed (g ++ [e])).session.phase = .retryTruncate := by
  obtain ⟨t,en,found,carry,num,args,_⟩ := MTruncate.pid1_record_entry seen who
  have atEn : Here e.before (Pid1Prov.savedIssueContext en) := .inr ⟨_,_,found,carry,rfl⟩
  rw [here.unique atEn] at pc
  obtain ⟨ptr,flags,mode⟩ := openOperands src found carry pc
  rw [← args] at ptr flags mode
  have row := PhaseSrc.saved_row src.machine found carry
  rw [pc] at row
  have nr : c.nr = 2 := num.trans ((by decide +kernel : ∀ a ∈ Coverage.syscallRows, a.1 = 0x4003e6 → a.2 = 2) _ row rfl)
  rcases e with ⟨s,d,u,es⟩
  rcases call_cases seen with ⟨a,rfl,_⟩ | ⟨a,rfl⟩
  · have req := truncate_arguments ptr flags (show (Syscalls.Files.Open.Arguments.decode c.args).toRequest.mode = 0 by
      simp [Syscalls.Files.Open.Arguments.decode,Syscalls.Files.Open.Arguments.toRequest,mode]; rfl)
    have obs := truncate_reply_observation inv step seen who nr ptr flags req
      (fun _ _ _ => src.machine.file7.metadataContents)
    rcases obs with done | fail
    · cases done with
      | finished silent log call flags name good =>
        cases Option.some.inj (seen.symm.trans call)
        cases Option.some.inj value
        rcases good with eq | ⟨pos,_⟩ <;> omega
    · exact (truncate_monitor_projection initial.1 initial.2 fail (.inr rfl)).1
  · obtain ⟨_,t',entry,wait,hit,ph,number,_⟩ := call_resume rfl seen
    exact (src.extra.stop.pid1_open_not_blocked (who ▸ hit) ph (number.symm.trans nr)).elim

end ProvableZdr.Gate.Proof.Sub.EmitCuts.TruncateLoop
