import ProvableZdr.Gate.Contracts.Reply.SavedEntryIssue
import ProvableZdr.Gate.Contracts.CallSetup.PhaseEntrySources
import ProvableZdr.Gate.Proof.Sub.ExecIsolation.OutsideFrame
import ProvableZdr.Gate.Proof.Sub.Kept.OfSrc
import ProvableZdr.Gate.Proof.Sub.ChildReadEnds.ChildWaitPosition
import ProvableZdr.Gate.Proof.Sub.MTruncate.Gone

namespace ProvableZdr.Gate.Proof.Sub.ChildReadEnds
open Spec Spec.Gate LinuxUser LinuxUser.Machine Census.Prov Contracts.Reply

/-- The four measured parent instructions requiring a lifetime cut. -/
def earlyParentIssues : List Nat := [0x4000ae, 0x4000ce, 0x40016e, 0x4001f3]

def LiveChildIssueSites : Prop :=
  ∀ {h s w tid t}, Invariant installed h s w → SourceFacts h s →
    outstandingChild h = some tid → s.external.task? tid = some t →
    Control.selected s → s.RIP.toNat ∉ earlyParentIssues

/-- The saved entry in an uninterrupted interval excludes a PID-1 fork reply or retry. -/
private theorem noForkOfSaved {x : Edge} {entry} (saved : SavedEntry x.before entry)
    (notFork : (Engine.syscallNumber entry.context).toNat ≠ 57) :
    ∀ c n, x.call = some c → c.tid = pid1 → c.nr = 57 → c.result = some n → False := by
  intro c _ call who nr _
  obtain ⟨task, found, phases⟩ := saved
  rcases fork_observation_origin call who nr with ⟨_, _, ref, _, number⟩ |
      ⟨_, t, en, wt, _, row, blocked, number⟩
  · obtain ⟨row, pending, _⟩ := Contracts.Attempt.ref_task ref
    cases Option.some.inj (row.symm.trans found)
    rw [pending] at phases
    rcases phases with same | ⟨_, impossible⟩
    · exact notFork (Task.Phase.syscall.inj same ▸ number)
    · cases impossible
  · cases Option.some.inj (row.symm.trans found)
    rw [blocked] at phases
    rcases phases with impossible | ⟨_, same⟩
    · cases impossible
    · exact notFork ((Task.Phase.blocked.inj same).1 ▸ number)

/-- During an uninterrupted blocked entry, a child present at the endpoint was
already outstanding and had a task at the selected instruction that issued the entry. -/
theorem liveChild_at_blocked_issue {h s w tid t task entry wait}
    (inv : Invariant installed h s w) (src : SourceFacts h s) (other : tid ≠ pid1)
    (live : s.external.task? tid = some t) (found : s.external.task? pid1 = some task)
    (phase : task.phase = .blocked entry wait) :
    ∃ pre issue delay v, EntryInterval h entry pre issue delay ∧
      Invariant installed pre issue.before v ∧ SourceFacts pre issue.before ∧
      Control.selected issue.before ∧ (Pid1Prov.savedIssueContext entry).RIP = issue.before.RIP ∧
      outstandingChild pre = some tid ∧ ∃ child, issue.before.external.task? tid = some child := by
  obtain ⟨pre, issue, delay, span⟩ := entry_interval inv.reached ⟨task, found, .inr ⟨wait, phase⟩⟩
  have atIssue : h[pre.length]? = some issue := by simp [span.split]
  obtain ⟨v, prior⟩ := inv.prefix pre.length issue atIssue
  have cut : h.take pre.length = pre := by simp [span.split]
  rw [cut] at prior
  have src0 := Kept.src_prefix src span.split
  obtain ⟨pc, recorded, ret⟩ := span.issuedSaved prior src0.machine
  obtain ⟨i, run, selected, rip⟩ := CallSetup.parentInstruction_source recorded
  have issuePC : (Pid1Prov.savedIssueContext entry).RIP = issue.before.RIP := by
    change entry.returnPoint.rip - 2 = _
    rw [ret, BitVec.add_sub_cancel, rip]
  have tracked : outstandingChild h = some tid := by
    rcases inv.endpoint.refined.lifetime.domain.task tid
        (Std.TreeMap.mem_iff_isSome_getElem?.mpr (Option.isSome_of_eq_some live)) with one | two
    · exact (other one).elim
    · exact two.symm
  have safe : ∀ x ∈ issue :: delay, ∀ c n, x.call = some c → c.tid = pid1 →
      c.nr = 57 → c.result = some n → False := by
    intro x mem
    rcases List.mem_cons.mp mem with rfl | later
    · intro c n call who nr _
      rcases fork_observation_origin call who nr with ⟨_, reply, _⟩ | ⟨_, _, _, _, resume, _⟩
      · rw [run] at reply; contradiction
      · rw [run] at resume; contradiction
    · exact noForkOfSaved (span.continuous x later).1 (src.machine.pid1Ctx.blocked_number found phase)
  have fromFork : outstandingChild pre = some tid := by
    have final : (issue :: delay).foldl childAfter (outstandingChild pre) = some tid := by
      simpa [outstandingChild, span.split, List.foldl_append] using tracked
    rcases MTruncate.fold_noFork _ _ safe with same | gone
    · exact same.symm.trans final
    · rw [gone] at final; contradiction
  refine ⟨pre, issue, delay, v, span, prior, src0, selected, issuePC, fromFork, ?_⟩
  cases row : issue.after.external.task? tid with
  | none =>
    have gone := inv.endpoint.refined.lifetime.gone tid pre.length issue tracked atIssue
      (by rw [cut]; exact fromFork) row (fun y hy c n call who nr res =>
        (safe y (by simpa [span.split] using hy) c n call who nr res).elim)
    rw [gone] at live; contradiction
  | some child =>
    have step := span.step
    rw [run] at step
    obtain ⟨before, was, _⟩ := ExecIsolation.OutsideFrame.taskFrame_run src0.machine step child row
    exact ⟨before, was⟩

private theorem blockedRows :
    ∀ row ∈ Coverage.syscallRows, row.2 ∈ [0, 1, 20, 34, 42, 61, 230] →
      row.1 < 0x400200 → row.1 ∈ earlyParentIssues ∨ row.1 = 0x4001b4 := by decide

/-- A selected-position cut supplies the saved-position bound, including during peer turns. -/
theorem liveChildBlockedPC_of_issueSites (sites : LiveChildIssueSites) : LiveChildBlockedPC := by
  intro h s w tid t task entry wait inv src other live found phase
  obtain ⟨_, issue, _, _, _, prior, src0, selected, atIssue, tracked, child, was⟩ :=
    liveChild_at_blocked_issue inv src other live found phase
  obtain ⟨pc, ret, regs, _⟩ := src.machine.pid1Ctx.blocked found phase
  have saved : (Pid1Prov.savedIssueContext entry).RIP = pc := by
    change entry.returnPoint.rip - 2 = pc
    rw [ret]
    exact BitVec.add_sub_cancel _ _
  have eqPC := atIssue.symm.trans saved
  rw [saved]
  apply Nat.le_of_not_gt
  intro lo
  have nums := src.extra.stop.pid1_blocked_number found phase
  have numbers : (Engine.syscallNumber entry.context).toNat ∈ [0, 1, 20, 34, 42, 61, 230] := by
    simpa using List.mem_map_of_mem (f := BitVec.toNat) nums
  rcases blockedRows _ regs.row numbers lo with early | childOnly
  · exact sites prior src0 tracked was selected (eqPC ▸ early)
  · have captured : (ThreadContext.capture issue.before).RIP.toNat = 0x4001b4 := by
      change issue.before.RIP.toNat = _
      rw [eqPC]
      exact childOnly
    have hit := (Kept.parts_of_src src0).table.1 selected (by
      rw [captured]; decide +kernel)
    obtain ⟨c, mem, _⟩ := cases_of_table hit
    change c ∈ casesAt (ThreadContext.capture issue.before).RIP.toNat at mem
    rw [captured, show casesAt 0x4001b4 = [] by decide +kernel] at mem
    exact List.not_mem_nil mem

end ProvableZdr.Gate.Proof.Sub.ChildReadEnds
