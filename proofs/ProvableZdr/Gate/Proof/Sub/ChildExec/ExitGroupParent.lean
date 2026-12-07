import ProvableZdr.Gate.Proof.Sub.ChildExec.ExitGroupFiles
import ProvableZdr.Gate.Proof.Sub.ChildExec.ExitGroupParentBytes
import ProvableZdr.Gate.Proof.Sub.ChildExec.EmitParent
import ProvableZdr.Gate.Proof.Sub.PhaseWindows.ChildRowsExitGroup

namespace ProvableZdr.Gate.Proof.Sub.ChildExec
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs Sub.PhaseWindows

/-- The remaining kernel resources visible to PID 1 during inline group exit. -/
structure ExitGroupResources (s : KernelState) (u : KernelData) : Prop where
  space : u.space? ⟨0⟩ = s.external.space? ⟨0⟩
  held : ∀ t wait file, s.external.task? pid1 = some t → t.heldWait = some wait → file ∈ wait.references →
    u.openFiles.openFiles.get? file = s.external.openFiles.openFiles.get? file
  peer : ∀ file, installed.vsock.peer {s with external := u} file =
    installed.vsock.peer s file

/-- After an accepted exit_group, the child is off the CPU. PID 1 keeps its
task phase, saved registers, addressable bytes, and its filesystem. -/
theorem exitGroupParent_of_resources {h s w u answers tid r es} (inv : Invariant installed h s w)
    (mi : MachineInv s) (call : KernelData.PendingSyscall s.external tid) (other : tid ≠ pid1)
    (nr : Engine.syscallNumber call.entry.context = 231)
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r)
    (done_ : Engine.completeSyscall P s tid r = .next u es)
    (res : ExitGroupResources s r.kernel) : Pid1Kept s u := by
  obtain ⟨_,facts⟩ := mi.procs
  have pk := inv.sourceFacts.extra.prefixData mi
  have exits := (Procs.ExitGroupCall.dispatchResult mi facts call nr ran).1
  obtain ⟨after,_,idle⟩ := completeSyscall_exits exits done_
  have dep := (KernelFrame.childExitGroupDeparts mi call nr ran).1
  have samePhase := exit_group_exact inv mi (Sub.MTruncate.InitSig.initActionsEmpty inv) call nr ran
  obtain ⟨parent,parentAt,_,_,_⟩ := mi.pid1.pid1Process.task
  obtain ⟨next,hit,_⟩ := dep.init parent parentAt
  obtain ⟨old,oldAt,space,_⟩ := dep.tasks pid1 next hit
  cases Option.some.inj (oldAt.symm.trans parentAt)
  have phase : next.phase = parent.phase := by
    simpa only [Sub.KfFields.ParentRaw.PhaseEq,hit,parentAt,Option.map_some,Option.some.injEq] using samePhase
  have newAt : u.external.task? pid1 = some next := after ▸ hit
  have beforeOff : s.external.current ≠ some pid1 := fun eq => other (Option.some.inj (call.selected.symm.trans eq))
  have off : u.external.current ≠ some pid1 := by rw [idle]; decide
  have ctx : Control.scrubContext u = Control.scrubContext s := by
    cases ph : parent.phase <;> simp [Control.scrubContext,parentAt,newAt,phase,ph,beforeOff,off,guard,failure,Alternative.failure]
  have waits : next.heldWait = parent.heldWait := by
    cases ph : parent.phase <;> simp [Task.heldWait,Task.holdsResources,Task.exitWork,phase,ph]
  obtain ⟨cur,childAt,_⟩ := pendingSyscall_lookup call
  have notInit : call.task.process ≠ .namespaceInit := fun eq => other
    (congrArg ProcessId.leaderTid ((facts.leaders _ _ childAt).symm.trans eq))
  have avoid := (PrefixExitExec.exitGroup_peer (P := fun _ => True) pk
    (Files.DeliveryReady.of_process mi.pid1.pid1Process mi.defaultActions) cur childAt other notInit (nr ▸ ran)).1
  have cursor := (avoid.bssAll (fun _ => trivial) pk mi.peerPages.2).cursor
  have fs := exitGroup_fileSystem mi call other nr ran
  refine ⟨off,ctx,⟨parent,next,parentAt,newAt,space,waits,.inl phase⟩,after ▸ res.space,
    fun sp vm access addr => exitGroup_parentBytes inv mi call other nr ran done_ vm access addr,
    after ▸ cursor,fun p mem => .inl (fs ▸ after ▸ mem),by rw [after,fs],after ▸ res.held,?_,?_,?_,?_⟩
  · intro file
    change installed.vsock.peer {s with external := u.external} file = _
    rw [after]; exact res.peer file
  · intro id mem
    rw [after] at mem
    obtain ⟨t,row⟩ := Option.isSome_iff_exists.mp (Std.TreeMap.mem_iff_isSome_getElem?.mp mem)
    obtain ⟨_,prior,_⟩ := dep.tasks id t row
    exact Std.TreeMap.mem_iff_isSome_getElem?.mpr (Option.isSome_of_eq_some prior)
  · intro id mem
    rw [after] at mem
    obtain ⟨p,row⟩ := Option.isSome_iff_exists.mp (Std.TreeMap.mem_iff_isSome_getElem?.mp mem)
    obtain ⟨_,prior,_⟩ := dep.groups id p row
    exact Std.TreeMap.mem_iff_isSome_getElem?.mpr (Option.isSome_of_eq_some prior)
  · intro t entry here ph num
    cases Option.some.inj (here.symm.trans newAt)
    rw [phase] at ph
    rcases ph with syscall | ⟨reason,blocked⟩
    · exact beforeOff (Sub.KfFields.pid1PendingCurrent inv parentAt syscall)
    · exact Sub.HandlerWalks.close_kill_not_blocked (.inr rfl) (fun src => src.sourceFacts.machine)
        childStepHiddenParentFrame inv parentAt blocked (BitVec.eq_of_toNat_eq num)

end ProvableZdr.Gate.Proof.Sub.ChildExec
