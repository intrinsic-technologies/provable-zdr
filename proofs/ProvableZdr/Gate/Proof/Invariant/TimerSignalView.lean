import ProvableZdr.Gate.Proof.Files.FatalStep
import ProvableZdr.Gate.Proof.Files.Return
import LinuxUserProofs.VM.ExitGroup

namespace ProvableZdr.Gate.Proof.Timerfd
open Spec Spec.Gate LinuxUser LinuxUserProofs

/-- The open descriptions and the two init facts that exclude synchronous
last-process teardown during fatal signal delivery. -/
def signalView (k : KernelData) :=
  (k.openFiles,k.hostFacts.nestedPidNamespace,(k.task? pid1).map Task.process)

theorem signalView_modify (k : KernelData) (tid : Tid) (f : Task → Task)
    (group : ∀ t, (f t).process = t.process) : signalView (k.modifyTask tid f) = signalView k := by
  apply congrArg (fun init => (k.openFiles,k.hostFacts.nestedPidNamespace,init))
  exact (privconst% LinuxUserProofs.VM.ExitGroup LinuxUserProofs.VM.taskProcess_modify) k tid pid1 f group

theorem signalView_set {k : KernelData} {tid t} (found : k.task? tid = some t)
    (v : Task) (same : v.process = t.process) : signalView (k.setTask tid v) = signalView k := by
  apply congrArg (fun init => (k.openFiles,k.hostFacts.nestedPidNamespace,init))
  change ((k.setTask tid v).task? pid1).map Task.process = (k.task? pid1).map Task.process
  rw [task?_setTask]
  split
  · subst tid
    rw [found]
    exact congrArg some same
  · rfl

theorem signalView_set_after {k u : KernelData} {tid t} (found : k.task? tid = some t)
    (old : signalView u = signalView k) (v : Task) (same : v.process = t.process) :
    signalView (u.setTask tid v) = signalView k := by
  have files := congrArg Prod.fst old
  have ns := congrArg (fun x => x.2.1) old
  refine Prod.ext files (Prod.ext ns ?_)
  change ((u.setTask tid v).task? pid1).map Task.process = (k.task? pid1).map Task.process
  rw [task?_setTask]
  split
  · subst tid; rw [found]; exact congrArg some same
  · exact congrArg (fun x => x.2.2) old

theorem signalView_retarget (k : KernelData) (tid t mask) :
    signalView (k.retargetSignals tid t mask) = signalView k := by
  unfold KernelData.retargetSignals
  simp only [Id.run]
  split
  · rfl
  · apply (privconst% LinuxUserProofs.VM.ExitGroup LinuxUserProofs.VM.forIn_preserves)
      (fun (b : BitVec 64 × KernelData) => signalView b.2)
    intro a b
    by_cases stop : (b.1 == 0) = true
    · simp only [ite_eq_left stop]; rfl
    · simp only [ite_eq_right stop]
      by_cases wake : (a.2.exitWork.isNone && b.1 &&& ~~~a.2.blockedSignals != 0) = true
      · simp only [ite_eq_left wake]; exact signalView_modify _ _ _ (fun _ => rfl)
      · simp only [ite_eq_right wake]; rfl

private theorem copy_page (k : KernelData) (sid page) :
    signalView ((k.copyFilePage sid page).getD k) = signalView k := by
  cases ran : k.copyFilePage sid page with
  | none => rfl
  | some u =>
    unfold KernelData.copyFilePage at ran
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at ran
    obtain ⟨_,_,⟨_,_⟩,_,eq⟩ := ran
    cases eq; rfl

theorem signalView_cow (k : KernelData) (sid addr count) :
    signalView (k.copyFilePages sid addr count) = signalView k := by
  have each (page n : Nat) (u : KernelData) :
      signalView (KernelData.copyFilePages.go sid u page n) = signalView u := by
    induction n generalizing page u with
    | zero => rfl
    | succ n ih =>
      rw [KernelData.copyFilePages.go]
      split <;> first | rfl | split <;> first | rfl | split <;> first | rfl | exact (ih _ _).trans (copy_page _ _ _)
  unfold KernelData.copyFilePages
  split <;> first | rfl | apply each

theorem signalView_copy {k u : KernelData} {addr bytes} (ran : k.copyToUser addr bytes = some u) :
    signalView u = signalView k := by
  unfold KernelData.copyToUser at ran
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at ran
  obtain ⟨t,_,_,_,_,_,rfl⟩ := ran
  exact signalView_cow k t.space addr bytes.length

theorem signalView_refresh {k u : KernelData} {tid} (ran : Rseq.refresh k tid = .ok u) :
    signalView u = signalView k :=
  Files.refresh_relation (fun a b => signalView b = signalView a) (fun _ => rfl)
    (fun a b => b.trans a) signalView_copy (fun _ _ => signalView_modify _ _ _ (fun _ => rfl))
    (fun _ _ => signalView_modify _ _ _ (fun _ => rfl)) ran

end ProvableZdr.Gate.Proof.Timerfd
