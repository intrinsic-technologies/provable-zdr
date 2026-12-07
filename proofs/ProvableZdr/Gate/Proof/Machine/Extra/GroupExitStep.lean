import ProvableZdr.Gate.Proof.Machine.Extra.ReturnStep
import ProvableZdr.Gate.Proof.Machine.ProcessExitCommit
import ProvableZdr.Gate.Proof.Machine.KernelFrame.Storage

namespace ProvableZdr.Gate.Proof.Extra.KernelStop
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls SavedDebug

/-- Staging a group exit retargets signals and retains each exiting thread's
old wait until its release stage. The caller is deselected. -/
theorem group_exit_step {h s u tid answers es r pid proc status} (stop : KernelStop h s)
    (noStart : NoStarting s.external)
    (out : r.outcome = .exits)
    (staged : r.kernel = VM.startGroupExitMembers s.external pid proc status (s.external.threadsInOrder pid))
    (finish : Engine.completeSyscall P s tid r = .next u es) :
    KernelStop (h ++ [⟨s,.reply answers,u,es⟩]) u := by
  obtain ⟨kernel,_,idle⟩ := completeSyscall_exits out finish
  have state := kernel.trans staged
  have resources : Resources s.external u.external := state ▸ (Resources.initial stop noStart).groupExit pid proc status
  have clear : saved u.external := state ▸ group_saved _ _ _ _ _ (saved_of_stop stop)
  have kept : ChildKept s.external u.external := by
    let prepared := {s.external with pendingExecs := s.external.pendingExecs.filter fun t _ =>
      !((s.external.task? t).any (fun (member : Task) => member.process == pid))}
    let actual := proc.groupExit.getD status
    let marked := prepared.modifyProcess pid (fun p => {p with groupExit := some actual})
    have start : ChildKept s.external marked :=
      ChildKept.same rfl rfl rfl rfl rfl (fun none => execs_filter_isEmpty _ _ none)
    have rows := start.trans ((privconst% ProvableZdr.Gate.Proof.Machine.ChildKept
      ProvableZdr.Gate.Proof.ChildKept.group_threads) marked (s.external.threadsInOrder pid) actual)
    rw [state]
    exact ⟨rows.exe,rows.tables,rows.files,rows.tasks,fun _ _ _ _ _ on => by cases on⟩
  have stored : KernelFrame.Stored s.external u.external := state ▸ KernelFrame.Stored.groupExit _ _ _ _ _
  apply resources.stop stop kept.exe (debug_of_saved clear (by intro _ _ _ _ on; rw [idle] at on; cases on))
    (fun _ _ _ row entry => issue_of_task_rows stop _ _ kept.tasks row entry)
  intro id old new e wait _ _ _ _ space _ _ args
  have disk := congrArg KernelData.fileSystem stored.fields
  apply waitArgs_of_space (s := s) (u := u) _ disk args
  change u.external.spaces.get? _ = s.external.spaces.get? _
  rw [stored.spaces,space]

/-- A child exit_group with the yield packet stops after staging its sole
member. The later cleanup, release and notification occur on subsequent edges. -/
theorem exit_group_yield_step {h s u tid es r} (stop : KernelStop h s) (mi : MachineInv s)
    (noStart : NoStarting s.external) (call : KernelData.PendingSyscall s.external tid)
    (number : Engine.syscallNumber call.entry.context = 231)
    (ran : Syscalls.execute s.external 231 (Engine.syscallArguments call.entry.context) [.yield] (Engine.cpuInfo P) = .ok r)
    (finish : Engine.completeSyscall P s tid r = .next u es) :
    KernelStop (h ++ [⟨s,.reply [.yield],u,es⟩]) u := by
  obtain ⟨cur,found,phase⟩ := pendingSyscall_lookup call
  obtain ⟨_,facts⟩ := mi.procs
  have other : tid ≠ pid1 := by
    rintro rfl
    obtain ⟨_,_,regs⟩ := mi.pid1Ctx.pending found phase
    have allowed := regs.1.allowed
    rw [number] at allowed
    exact (by decide : (231 : Nat) ∉ [0,1,2,3,9,16,34,41,42,57,61,62,228,230,293,318]) allowed
  have noninit : call.task.process ≠ .namespaceInit :=
    fun eq => other (congrArg ProcessId.leaderTid ((facts.leaders tid _ found).symm.trans eq))
  obtain ⟨group,seen⟩ := (KernelFrame.task_resources facts.tasks found
    (by simp [Task.holdsResources,Task.exitWork,phase])).1
  have members := Procs.ExitGroupCall.members facts.leaders found
  have packet := VM.exitGroup_members s.external (Engine.syscallArguments call.entry.context)
    tid call.task group (Engine.cpuInfo P) _ cur found seen rfl
    (by rw [members]; simp) (by simp [ProcessId.requireNotGlobalInit,noninit])
  cases Except.ok.inj (packet.symm.trans ran)
  exact group_exit_step stop noStart rfl rfl finish

end ProvableZdr.Gate.Proof.Extra.KernelStop
