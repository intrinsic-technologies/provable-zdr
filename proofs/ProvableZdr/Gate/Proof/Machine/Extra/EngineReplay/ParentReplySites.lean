import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.ExitWorkReply

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay
open Spec Spec.Gate LinuxUser LinuxUserProofs

/-- PID 1 is settled at every accepted reply. It must have a pending syscall,
and that entry is precisely the one reported by the edge. -/
theorem observedParentReply {s u answers es} (mi : MachineInv s)
    (selected : s.external.current = some pid1) (step : Engine.step P s (.reply answers) = .next u es) :
    ∃ (call : KernelData.PendingSyscall s.external pid1) (c : Call),
      s.external.pendingSyscall? pid1 = some call ∧ (Edge.mk s (.reply answers) u es).call = some c ∧
      c.tid = pid1 ∧ c.nr = (Engine.syscallNumber call.entry.context).toNat := by
  rcases reply_cases mi.seccomp step with ⟨idle,_⟩ | ⟨owner,current,cases⟩
  · cases selected.symm.trans idle
  cases Option.some.inj (current.symm.trans selected)
  rcases cases with ⟨call,_,pending,_⟩ | ⟨task,_,_,found,ph,_⟩ |
      ⟨task,_,found,ph,_⟩ | ⟨task,_,_,_,found,ph,_⟩
  · refine ⟨call,?_⟩
    simp [Edge.call,selected,pending]
  all_goals have good := (mi.pid1.settled task found).phase; rw [ph] at good; exact good.elim

/-- Both fork and pipe2 replies are issued while PID 1 is the only task. -/
theorem parentPrepAlone (sites : ParentPendingCalls) {h s w answers u es c}
    (inv : Invariant installed h s w) (src : SourceFacts h s)
    (selected : s.external.current = some pid1) (step : Engine.step P s (.reply answers) = .next u es)
    (seen : (Edge.mk s (.reply answers) u es).call = some c) (prep : c.nr = 57 ∨ c.nr = 293) :
    ∀ tid, tid ≠ pid1 → s.external.task? tid = none := by
  obtain ⟨call,observed,_,hit,_,number⟩ := observedParentReply src.machine selected step
  cases Option.some.inj (seen.symm.trans hit)
  intro tid other
  cases row : s.external.task? tid with
  | none => rfl
  | some t =>
    have allowed := sites inv src other row call
    rw [← number] at allowed
    simp only [List.mem_cons,List.not_mem_nil,or_false] at allowed
    omega

/-- Only the lone-parent case is needed for the two preparation syscalls. -/
def ParentPreparation : Prop :=
  ∀ {h s w answers u es c}, Invariant installed h s w → SourceFacts h s →
    s.external.current = some pid1 → (∀ t, executed ⟨s,.reply answers,u,es⟩ t = false) →
    (Edge.mk s (.reply answers) u es).call = some c → (c.nr = 57 ∨ c.nr = 293) →
    (∀ tid, tid ≠ pid1 → s.external.task? tid = none) →
    Engine.step P s (.reply answers) = .next u es → EngineReplay (h ++ [⟨s,.reply answers,u,es⟩]) u

theorem advanceParentForkOf (sites : ParentPendingCalls) (prepare : ParentPreparation) : AdvanceParentFork := by
  intro h s w answers u es c inv src selected noExec seen nr step
  exact prepare inv src selected noExec seen nr (parentPrepAlone sites inv src selected step seen nr) step

/-- With an engine or exiting task present, the ordinary PID-1 replies are close,
release sleep, and wait4. The fork and kill cases have separate replay proofs. -/
def ParentCloseSleepWait : Prop :=
  ∀ {h s w answers u es c}, Invariant installed h s w → SourceFacts h s →
    s.external.current = some pid1 → (∀ t, executed ⟨s,.reply answers,u,es⟩ t = false) →
    ¬ EngineFree s → (Edge.mk s (.reply answers) u es).call = some c → c.nr ∈ [3,230,61] →
    Engine.step P s (.reply answers) = .next u es → EngineReplay (h ++ [⟨s,.reply answers,u,es⟩]) u

theorem advanceParentEngineReplyOf (sites : ParentPendingCalls) (ordinary : ParentCloseSleepWait) :
    AdvanceParentEngineReply := by
  intro h s w answers u es inv src selected noExec excluded occupied step
  obtain ⟨call,c,_,seen,_,number⟩ := observedParentReply src.machine selected step
  have existsChild : ∃ tid t, tid ≠ pid1 ∧ s.external.task? tid = some t := by
    apply Classical.byContradiction
    intro missing
    exact occupied (fun tid t ne row => (missing ⟨tid,t,ne,row⟩).elim)
  obtain ⟨tid,t,other,found⟩ := existsChild
  have allowed := sites inv src other found call
  rw [← number] at allowed
  have notKill := (excluded c seen).2.1
  exact ordinary inv src selected noExec occupied seen (by simpa [notKill] using allowed) step

end ProvableZdr.Gate.Proof.Extra.EngineReplay
