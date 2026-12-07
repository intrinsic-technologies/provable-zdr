import ProvableZdr.Gate.Proof.MachineProcs
import ProvableZdr.Gate.Contracts.Cleanup.Quiet

namespace ProvableZdr.Gate.Proof.Procs
open Spec Spec.Gate LinuxUser

/-- Publishing a child with an unblocked, default or ignored SIGCHLD disposition
leaves the zombie in the table or auto-reaps it immediately. -/
theorem finish_child_cases {k : KernelData}
    (parents : ChildParents k) (init : Pid1ProcessFacts k) (quiet : Cleanup.Pid1SignalsQuiet k)
    (dispositions : ∀ p, k.process? .namespaceInit = some p →
      (p.action Signal.SIGCHLD).handler = Signal.SIG_DFL ∨ (p.action Signal.SIGCHLD).handler = Signal.SIG_IGN)
    {pid child} (other : pid ≠ .namespaceInit) (lookup : k.process? pid = some child)
    (status notifyStatus : ExitStatus) :
    let marked := k.modifyProcess pid fun p => {p with groupExit := some status, leaderExitStatus := some notifyStatus}
    ∃ u, k.finishProcess pid status notifyStatus = .ok (u,[.exit pid status]) ∧
      (u = marked ∨ u = marked.reapProcess pid) := by
  obtain ⟨t,task,leader,_,_⟩ := init.task
  obtain ⟨p,group,_,_,_⟩ := init.group
  let changed (g : Process) := {g with groupExit := some status, leaderExitStatus := some notifyStatus}
  let marked := k.modifyProcess pid changed
  have cmp (a b : ProcessId) : compare a b = compare a.val b.val := by
    cases a; cases b; simp [compare,instOrdProcessId.ord]
  have ne : compare pid .namespaceInit ≠ .eq := by
    intro eq
    exact other (congrArg ProcessId.mk (Std.compare_eq_iff_eq.mp ((cmp _ _).symm.trans eq)))
  have markedChild : marked.process? pid = some (changed child) := by
    simp only [KernelData.process?,Std.TreeMap.get?_eq_getElem?] at lookup
    simp [marked,KernelData.process?,KernelData.modifyProcess,lookup]
  have parentAt : marked.process? t.process = some p := by
    rw [leader]
    simpa [marked,KernelData.process?,KernelData.modifyProcess,Std.TreeMap.getElem?_modify,ne] using group
  have found : marked.task? pid1 = some t := task
  have owner : (changed child).parentThread = some pid1 := parents pid child lookup other
  have ignored : (p.action Signal.SIGCHLD).ignores Signal.SIGCHLD = true := by
    rcases dispositions p group with dfl | ign
    · simp [Signal.Action.ignores,Signal.defaultAction,Signal.SIGCHLD]
      exact Or.inr dfl
    · simp [Signal.Action.ignores,ign]
  have unblocked : Signal.member t.blockedSignals Signal.SIGCHLD = false := by
    rw [(quiet.task t task).2.2]
    decide
  let auto := (p.action Signal.SIGCHLD).handler == Signal.SIG_IGN ||
    (p.action Signal.SIGCHLD).flags &&& Signal.SA_NOCLDWAIT != 0
  let next := if auto then marked.reapProcess pid else marked
  have prepared : marked.prepareParentNotification pid = .ok (next,false) := by
    simp [KernelData.prepareParentNotification,markedChild,owner,found,parentAt,ignored,unblocked,next,auto]
    split <;> rfl
  refine ⟨next,?_,?_⟩
  · unfold KernelData.finishProcess
    change (marked.prepareParentNotification pid >>= _) = _
    rw [prepared]
    rfl
  · dsimp only [next]
    split
    · exact .inr rfl
    · exact .inl rfl

end ProvableZdr.Gate.Proof.Procs
