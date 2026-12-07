import ProvableZdr.Gate.Proof.Machine.Extra.StopReplies.ExecCaller
import ProvableZdr.Gate.Proof.Machine.Extra.StopReplies.ExecRelease
import ProvableZdr.Gate.Proof.Machine.KernelFrame.ReplyHandlers

namespace ProvableZdr.Gate.Proof.Extra.KernelStop.StopReplies.Exec
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls Walk Procs

theorem beforeCleanup {h s k u tid task e} (held : Held h s k) (row : k.task? tid = some task)
    (ph : task.phase = .syscall e)
    (tasks : u.tasks = (k.tasks.erase tid).insert tid {task with threadOrder := 0})
    (groups : u.processes = (k.modifyProcess task.process (fun p => {p with exitedLeader := none,signalTarget := none})).processes)
    (files : u.openFiles = k.openFiles) (net : u.sockets = k.sockets) (pipes : u.pipes = k.pipes)
    (ids : u.nextPidIdentity = k.nextPidIdentity) (fs : u.fileSystem = k.fileSystem) (spaces : u.spaces = k.spaces) :
    Held h s u := by
  apply caller (fresh := {task with threadOrder := 0}) held row ph (.inl ph) (held.stop.exitWork _ _ row).1 rfl
    (fun _ mem => mem) _ _ files net pipes ids fs (fun _ _ _ _ _ _ => by simp only [KernelData.space?,spaces])
  · intro n
    simp only [KernelData.task?,tasks,Std.TreeMap.get?_eq_getElem?,Std.TreeMap.getElem?_insert,Std.TreeMap.getElem?_erase,tid_compare_eq]
    split <;> rfl
  · intro pid p hit
    change u.processes.get? pid = _ at hit
    rw [groups] at hit
    change (k.modifyProcess _ _).process? pid = some p at hit
    rw [Procs.process?_modifyProcess] at hit
    split at hit
    · rename_i eq
      subst pid
      obtain ⟨before,was,rfl⟩ := Option.map_eq_some_iff.mp hit
      exact ⟨_,was,fun _ mem => mem⟩
    · exact ⟨_,hit,fun _ mem => mem⟩

open scoped LinuxUserProofs.VM.FileTableOrder in
theorem install {h s k u tid old fresh e child proc group image} (held : Held h s k) (state : HandlerState child k)
    (row : k.task? tid = some old) (ph : old.phase = .syscall e)
    (tasks : u.tasks = k.tasks.insert tid fresh) (groups : u.processes = k.processes.insert old.process group)
    (areas : u.spaces = k.spaces.insert fresh.space image)
    (ready : fresh.phase = .user)
    (robust : fresh.robustHead = 0) (own : fresh.process = old.process) (pending : fresh.pendingSignals = old.pendingSignals)
    (gp : k.process? old.process = some proc) (sig : group.sharedPending = proc.sharedPending)
    (above : fresh.space.val = 1 + k.spaces.foldl (fun n id _ => max n id.val) 0)
    (files : u.openFiles = k.openFiles) (net : u.sockets = k.sockets) (pipes : u.pipes = k.pipes)
    (ids : u.nextPidIdentity = k.nextPidIdentity) (fs : u.fileSystem = k.fileSystem) : Held h s u := by
  refine caller held row ph (.inr ready) robust own (pending ▸ fun _ mem => mem) ?_ ?_ files net pipes ids fs ?_
  · intro n
    simp only [KernelData.task?,tasks,Std.TreeMap.get?_eq_getElem?,Std.TreeMap.getElem?_insert,tid_compare_eq]
  · intro pid p hit
    letI : Std.LawfulEqCmp (compare : ProcessId → ProcessId → Ordering) := ⟨pid_of_compare⟩
    simp only [KernelData.process?,groups,Std.TreeMap.get?_eq_getElem?,Std.TreeMap.getElem?_insert,Std.compare_eq_iff_eq] at hit
    split at hit
    · rename_i eq
      subst pid; cases hit
      exact ⟨_,gp,sig ▸ fun _ mem => mem⟩
    · exact ⟨_,hit,fun _ mem => mem⟩
  · intro id t en w hit block
    obtain ⟨sp,found⟩ := (KernelFrame.task_resources state.facts.tasks hit
      (by simp [Task.holdsResources,Task.exitWork,block])).2.1
    have apart : fresh.space ≠ t.space := by
      intro eq
      have le := Forks.space_below k t.space sp found
      rw [← eq] at le; omega
    simp only [KernelData.space?,areas,Std.TreeMap.get?_eq_getElem?,Std.TreeMap.getElem?_insert,
      ite_eq_right (fun eq => apart (Std.LawfulEqCmp.eq_of_compare eq))]

theorem fatal {h s} {ctx last : Context} {file out tid caller child}
    (held : Held h s ctx.kernel) (state : HandlerState child ctx.kernel) (current : ctx.kernel.current = some tid)
    (found : ctx.kernel.task? tid = some caller) (off : tid ≠ pid1)
    (ran : ((privconst% LinuxUser.Syscalls.Execve LinuxUser.Syscalls.Execve.fatal) file).run ctx = .ok (out,last)) :
    Held h s last.kernel := by
  revert ran
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Execve `LinuxUser.Syscalls.Execve.fatal))))
  intro ran
  obtain ⟨running, c1, gotTask, ran⟩ := run_bind_ok ran
  obtain ⟨eq1, isCurrent⟩ := run_getCurrentTask gotTask
  rw [eq1] at ran
  obtain rfl : caller = running := by simpa [KernelData.currentTask?, current, found] using isCurrent
  obtain ⟨_, c2, logged, ran⟩ := run_bind_ok ran
  cases logged
  obtain ⟨_, c3, cleared, ran⟩ := run_bind_ok ran
  cases cleared
  have diff : caller.process ≠ .namespaceInit := fun eq => off (congrArg ProcessId.leaderTid
    ((state.facts.leaders tid caller found).symm.trans eq))
  have clear : ctx.kernel.clearUnkillable caller.process = ctx.kernel := by simp [KernelData.clearUnkillable, diff]
  have body {c : Context} (same : c.kernel = ctx.kernel)
      (run : (Exit.fatal caller.process (.killed Signal.SIGSEGV true)).run c = .ok (out,last)) :
      Held h s last.kernel := by
    obtain ⟨p,group⟩ := row_process state.facts.tasks found
    obtain ⟨parent,parentAt,root⟩ := Option.map_eq_some_iff.mp state.ready.init
    have peer := fatal_has_peer parentAt root diff
    have allow : caller.process.requireNotGlobalInit c.kernel.hostFacts.nestedPidNamespace = .ok () := by
      simp [ProcessId.requireNotGlobalInit, diff]
    rw [fatal_run_with_peer _ (same ▸ group) (same ▸ peer) allow] at run
    cases run
    rw [same]
    exact held.commit _ _ _
  exact body clear ran

end ProvableZdr.Gate.Proof.Extra.KernelStop.StopReplies.Exec
