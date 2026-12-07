import ProvableZdr.Gate.Proof.Machine.Extra.GroupExitStep

namespace ProvableZdr.Gate.Proof.Extra.KernelStop.IoExit
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls SavedDebug

/-- A handler may grow the stack several times before it stages a fatal group exit. -/
theorem after_growth {h s u tid answers es r g pid proc status} (stop : KernelStop h s)
    (noStart : NoStarting s.external) (growth : KernelFrame.Grows s.external g)
    (out : r.outcome = .exits)
    (staged : r.kernel = VM.startGroupExitMembers g pid proc status (g.threadsInOrder pid))
    (done_ : Engine.completeSyscall P s tid r = .next u es) :
    KernelStop (h ++ [⟨s,.reply answers,u,es⟩]) u := by
  obtain ⟨kernel,_,idle⟩ := completeSyscall_exits out done_
  have state := kernel.trans staged
  have q := growth.quiet
  have changed := CopyGrowth.kernel_after_growth growth
  have init := (Resources.initial stop noStart).tables (u := g) q.tasks q.processes
    (by rw [changed]) (by rw [changed]) (by rw [changed]) rfl
  have resources : Resources s.external u.external := state ▸ init.groupExit pid proc status
  have clear : saved u.external := state ▸ group_saved _ _ _ _ _ (saved_tables (saved_of_stop stop) q.tasks)
  have kept : ChildKept g u.external := by
    let prepared := {g with pendingExecs := g.pendingExecs.filter fun t _ =>
      !((g.task? t).any (fun (member : Task) => member.process == pid))}
    let actual := proc.groupExit.getD status
    let marked := prepared.modifyProcess pid (fun p => {p with groupExit := some actual})
    have start : ChildKept g marked :=
      ChildKept.same rfl rfl rfl rfl rfl (fun none => execs_filter_isEmpty _ _ none)
    have rows := start.trans ((privconst% ProvableZdr.Gate.Proof.Machine.ChildKept
      ProvableZdr.Gate.Proof.ChildKept.group_threads) marked (g.threadsInOrder pid) actual)
    rw [state]
    exact ⟨rows.exe,rows.tables,rows.files,rows.tasks,fun _ _ _ _ _ on => by cases on⟩
  have stored : KernelFrame.Stored g u.external := state ▸ KernelFrame.Stored.groupExit _ _ _ _ _
  apply resources.stop stop (fun i => (kept.exe i).trans (q.exe i))
    (debug_of_saved clear (fun _ _ _ _ on => by rw [idle] at on; cases on))
    (fun _ _ _ hit en => issue_of_task_rows stop _ _ (fun id t seen => by
      obtain ⟨old,was,frame⟩ := kept.tasks id t seen
      exact ⟨old,by simpa only [KernelData.task?,q.tasks] using was,frame⟩) hit en)
  intro id old new e wait _ _ _ _ space _ _ args
  have disk := congrArg KernelData.fileSystem stored.fields
  apply waitArgs_of_space (s := {s with external := g}) (u := u) _ disk (CopyGrowth.waitArgs_after_growth growth args)
  change u.external.spaces.get? _ = g.spaces.get? _
  rw [stored.spaces,space]

end ProvableZdr.Gate.Proof.Extra.KernelStop.IoExit
