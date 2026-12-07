import ProvableZdr.Gate.Proof.Files.ExitThread
import ProvableZdr.Gate.Contracts.Attempt.Private

namespace ProvableZdr.Gate.Proof.Files
open Spec Spec.Gate LinuxUser LinuxUser.Syscalls

private theorem filtered_execs (k : KernelData) (keep : Tid → PendingExec → Bool) :
    CopyFrame k {k with pendingExecs := k.pendingExecs.filter keep} := by
  refine ⟨rfl,rfl,?_⟩
  intro n old
  refine ⟨old.tree,old.cwd,old.opened,old.spaces,?_⟩
  intro p mem
  apply old.execs p
  change p ∈ (k.pendingExecs.filter keep).toList at mem
  rw [Std.TreeMap.toList_filter] at mem
  exact (List.mem_filter.mp mem).1

private theorem group_threads_frame (k : KernelData) (threads : List (Tid × Task)) (status : ExitStatus) :
    CopyFrame k (threads.foldl (fun k (id,task) => Exit.beginThread k id task status false) k) := by
  induction threads generalizing k with
  | nil => exact .refl _
  | cons p tail ih => exact (begin_thread_frame k p.1 p.2 status false).trans (ih _)

expose_eqn LinuxUser.Syscalls.Exit LinuxUser.Syscalls.Exit.commitGroup as commit_group_eq

/-- Committing group exit returns the original thread list and drops the group's
pending execs. The filesystem, socket table, and existing upper bounds on file IDs survive. -/
theorem commit_group_frame {ctx last : Context} {pid status members}
    (ran : ((privconst% LinuxUser.Syscalls.Exit LinuxUser.Syscalls.Exit.commitGroup) pid status).run ctx =
      .ok (members,last)) :
    members = ctx.kernel.threadsInOrder pid ∧ CopyFrame ctx.kernel last.kernel := by
  rw [commit_group_eq] at ran
  simp only [StateT.run_bind,StateT.run_get,pure_bind] at ran
  cases chosen : ctx.kernel.process? pid with
  | none => rw [chosen] at ran; contradiction
  | some group =>
    rw [chosen] at ran
    cases ran
    constructor
    · rfl
    · refine (filtered_execs ctx.kernel (fun id _ => !(ctx.kernel.task? id).any (·.process == pid))).trans ?_
      refine CopyFrame.trans ?_ (group_threads_frame _ _ _)
      exact ⟨rfl,rfl,fun old => ⟨old.tree,old.cwd,old.opened,old.spaces,old.execs⟩⟩

end ProvableZdr.Gate.Proof.Files
