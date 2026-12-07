import ProvableZdr.Gate.Contracts.CallSetup.WrapperBackward
import ProvableZdr.Gate.Contracts.CallSetup.WrapperSolo
import ProvableZdr.Gate.Contracts.CallSetup.LastArrival
import ProvableZdr.Gate.Contracts.CallSetup.PhaseEntrySources

namespace ProvableZdr.Gate.Proof.CallSetup
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUserProofs.Bridge CryptoBridge X86.UserProcess

/-- Only the edge that first enters this wrapper needs a CALL classification.
The issue, any pending delay, the reply and the RET are outside this premise. -/
def WrapperEntryPush (entry : BitVec 64) : Prop :=
  ∀ {pre c} {e : Edge}, Invariant installed pre e.before c →
    Engine.step P e.before e.decision = .next e.after e.events → parentAt e.after entry →
    ¬ (parentInstruction e = none ∧ parentAt e.before entry) → stackChange e = .push ⟨e,5⟩

/-- The caller and actual SYSCALL occurrence in a finite history. The caller
bounds and per-edge framing can be supplied after identifying the caller.
The same prefix can be used when a write resumes or when a later RET exists. -/
inductive WrapperIssuePrefix (p : SyscallPrelude) (h : List Edge) (issue : Edge) : Prop where
  | push {pre s i u body c j}
      (split : h = pre ++ (⟨s,.run i,u,[]⟩ : Edge) :: body)
      (source : Invariant installed pre s c)
      (active : Control.selected s) (call : Ordinary pid1 s i u)
      (direct : gateCallLength s.RIP.toNat = some 5) (target : relativeBranchAt s.RIP.toNat = some p.entry)
      (trace : body.filterMap parentInstruction = p.sites)
      (visible : ∀ e ∈ body, ∃ pc, parentAt e.before pc)
      (first : ∀ e ∈ body, parentInstruction e ≠ some p.issue)
      (childFree : outstandingChild pre = none → ∀ e ∈ body, WrapperPeer ⟨⟨s,.run i,u,[]⟩,5⟩ e)
      (ran : issue.decision = .run j) (selected : Control.selected issue.before) (pc : issue.before.RIP = p.issue) :
      WrapperIssuePrefix p h issue

/-- Recover the push before an observed issue. The prelude trace can be
provided by any measured wrapper, including mmap in the cross-task proof. -/
theorem wrapper_issue_prefix (p : SyscallPrelude) {h issue c tail}
    (inv : Invariant installed h issue.before c) (atIssue : parentInstruction issue = some p.issue)
    (sites : p.sites = p.entry :: tail) (apart : p.issue ∉ p.sites) (away : p.entry ≠ 0x400000)
    (walk : ∃ outer suffix, h = outer ++ suffix ∧ suffix.filterMap parentInstruction = p.sites ∧
      ∀ e ∈ suffix, ∃ pc, parentAt e.before pc) (entryPush : WrapperEntryPush p.entry) :
    WrapperIssuePrefix p h issue := by
  obtain ⟨outer,suffix,rfl,rows,seen⟩ := walk
  rw [sites] at rows
  obtain ⟨skip,enter,after,cut,_,entryPC,otherPC⟩ := List.filterMap_eq_cons_iff.mp rows
  let earlier := outer ++ skip
  have hist : outer ++ suffix = earlier ++ enter :: after := by simp [earlier,cut]
  obtain ⟨v,old⟩ := inv.prefix earlier.length enter (by rw [hist]; simp)
  have atEntry : Invariant installed earlier enter.before v := by rw [hist] at old; simpa using old
  obtain ⟨_,_,entrySel,ip⟩ := parentInstruction_source entryPC
  obtain ⟨pre,e,idle,cursor,split,src,step,pos,changed,quiet,noRuns⟩ := last_arrival atEntry away
    ⟨_,Control.activeContext entrySel.1 entrySel.2,ip⟩
  have action := entryPush src step pos changed
  have member : (⟨e,5⟩ : CallFrame) ∈ callStack [e] := by
    change _ ∈ adjustStack [] (stackChange e)
    rw [action]
    exact List.mem_cons_self
  obtain ⟨_,i,choice,active,call,direct⟩ := callStack_origin member
  have measured := (direct_call_target src.endpoint.refined.machine active direct (choice ▸ step) pos).2.2
  cases e with
  | mk s d u es =>
    change d = .run i at choice
    subst d
    have empty : es = [] := (Step.Result.next.inj (step.symm.trans call.step)).2
    subst es
    let body := idle ++ enter :: after
    have actual : outer ++ suffix = pre ++ (⟨s,.run i,u,[]⟩ : Edge) :: body := by
      rw [hist,split]; simp [body,List.append_assoc]
    have trace : body.filterMap parentInstruction = p.sites := by
      simp [body, List.filterMap_append,noRuns,entryPC,otherPC,sites]
    have first (x : Edge) (mem : x ∈ body) (again : parentInstruction x = some p.issue) : False := by
      exact apart (trace ▸ List.mem_filterMap.mpr ⟨x,mem,again⟩)
    obtain ⟨j,run,user,pc⟩ := parentInstruction_source atIssue
    apply WrapperIssuePrefix.push actual src active call direct measured trace _ first _ run user pc
    · intro x mem
      rcases List.mem_append.mp mem with skipped | inside
      · exact ⟨_,(quiet x skipped).2.1⟩
      · exact seen x (cut ▸ List.mem_append_right skip inside)
    · intro clear
      have dom : ProcessDomain s.external none := clear ▸ src.endpoint.refined.lifetime.domain
      obtain ⟨task,found,phase⟩ := (Option.any_eq_true _ _).mp active.2
      have solo : Solo pid1 s := ⟨active.1,⟨task,found,by cases st : task.phase <;> simp_all [Task.Phase.isUser]⟩,
        dom.onlyTask,dom.noExternalZombie src.endpoint.pid1Process⟩
      exact fun x mem => (call_wrapper_peers_of_solo p (actual ▸ inv) solo call direct measured first).2 x mem _

end ProvableZdr.Gate.Proof.CallSetup
