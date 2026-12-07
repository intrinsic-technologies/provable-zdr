import ProvableZdr.Gate.Proof.Files.GroupExit

namespace ProvableZdr.Gate.Proof.Files
open Spec Spec.Gate LinuxUser LinuxUser.Syscalls

private theorem retarget_count (k : KernelData) (tid task mask) :
    (k.retargetSignals tid task mask).tasks.size = k.tasks.size := by
  have loop {α : Type} (xs : List α) (p : BitVec 64 × KernelData)
      (f : α → BitVec 64 × KernelData → Id (ForInStep (BitVec 64 × KernelData)))
      (each : ∀ x v, match f x v with
        | .done w | .yield w => w.2.tasks.size = v.2.tasks.size) :
      (forIn xs p f).2.tasks.size = p.2.tasks.size := by
    induction xs generalizing p with
    | nil => rfl
    | cons x xs ih =>
      rw [List.forIn_cons]
      have kept := each x p
      cases eq : f x p with
      | done v => rw [eq] at kept; exact kept
      | yield v => rw [eq] at kept; exact (ih v).trans kept
  unfold KernelData.retargetSignals
  dsimp only [Id.run,bind,pure]
  split
  · rfl
  · apply loop
    rintro ⟨id,other⟩ ⟨bits,kernel⟩
    dsimp only
    by_cases noBits : (bits == 0) = true <;> simp only [noBits,ite_true,ite_false,Bool.false_eq_true] <;>
      first | rfl |
        (by_cases wakes : (other.exitWork.isNone && bits &&& ~~~other.blockedSignals != 0) = true <;>
          simp only [wakes,ite_true,ite_false,Bool.false_eq_true] <;> first | rfl | exact Std.TreeMap.size_modify)

private theorem begin_count (k : KernelData) (tid task status pf) :
    (Exit.beginThread k tid task status pf).tasks.size = k.tasks.size := by
  unfold Exit.beginThread
  dsimp only [Id.run,bind,pure]
  split
  · rfl
  · have first := retarget_count k tid task (~~~task.blockedSignals)
    repeat' first | exact Eq.trans Std.TreeMap.size_modify first | split

private theorem commit_count {ctx last : Context} {pid status members}
    (ran : ((privconst% LinuxUser.Syscalls.Exit LinuxUser.Syscalls.Exit.commitGroup) pid status).run ctx =
      .ok (members,last)) : last.kernel.tasks.size = ctx.kernel.tasks.size := by
  have fold (k : KernelData) (threads : List (Tid × Task)) (status) :
      (threads.foldl (fun k (id,t) => Exit.beginThread k id t status false) k).tasks.size = k.tasks.size := by
    induction threads generalizing k with
    | nil => rfl
    | cons p tail ih => exact (ih _).trans (begin_count _ _ _ _ _)
  rw [commit_group_eq] at ran
  simp only [StateT.run_bind,StateT.run_get,pure_bind] at ran
  cases p : ctx.kernel.process? pid with
  | none => rw [p] at ran; contradiction
  | some g => rw [p] at ran; cases ran; apply fold

private theorem fewer_threads {k : KernelData} {pid peer t}
    (found : k.task? peer = some t) (other : t.process ≠ pid) :
    (k.threadsInOrder pid).length < k.tasks.size := by
  have mem := Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr found
  unfold KernelData.threadsInOrder
  rw [List.length_mergeSort,← Std.TreeMap.length_toList]
  apply List.length_filter_lt_length_iff_exists.mpr
  exact ⟨(peer,t),mem,by simp [other]⟩

expose_eqn LinuxUser.Syscalls.Exit LinuxUser.Syscalls.Exit.checkInitExit as check_init_exit_eq

/-- When another process still has a task-table entry, fatal delivery queues the group
without running terminal cleanup. The queued transition preserves the filesystem, socket table
and the prior bounds on file references. -/
theorem fatal_with_peer {ctx last : Context} {pid peer t status value}
    (found : ctx.kernel.task? peer = some t) (other : t.process ≠ pid)
    (ran : (Exit.fatal pid status).run ctx = .ok (value,last)) : CopyFrame ctx.kernel last.kernel := by
  unfold Exit.fatal at ran
  simp only [StateT.run_bind,StateT.run_get,pure_bind] at ran
  rw [check_init_exit_eq] at ran
  cases allowed : pid.requireNotGlobalInit ctx.kernel.hostFacts.nestedPidNamespace with
  | error err => rw [allowed] at ran; contradiction
  | ok x =>
    cases x
    simp only [allowed,liftRequire,StateT.run_pure,pure_bind] at ran
    cases commit : ((privconst% LinuxUser.Syscalls.Exit LinuxUser.Syscalls.Exit.commitGroup) pid status).run ctx with
    | error err => rw [commit] at ran; contradiction
    | ok pair =>
      obtain ⟨members,mid⟩ := pair
      have ⟨listed,frame⟩ := commit_group_frame commit
      have less := fewer_threads found other
      have noFast : (members.length == mid.kernel.tasks.size) = false := by
        rw [listed,commit_count commit]; exact beq_eq_false_iff_ne.mpr (Nat.ne_of_lt less)
      rw [commit] at ran
      dsimp only [bind,Except.bind] at ran
      simp only [noFast,Bool.false_and,Bool.false_eq_true,ite_false] at ran
      cases ran
      exact frame.trans ⟨rfl,rfl,fun old => ⟨old.tree,old.cwd,old.opened,old.spaces,old.execs⟩⟩

end ProvableZdr.Gate.Proof.Files
