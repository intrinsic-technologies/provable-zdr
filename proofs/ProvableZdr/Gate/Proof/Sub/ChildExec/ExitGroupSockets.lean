import ProvableZdr.Gate.Proof.Machine.KernelFrame.ReplyHandlers
import ProvableZdr.Gate.Proof.Sub.ChildExec.ExitReleaseSockets
import ProvableZdr.Gate.Proof.Sub.ChildExec.ExitGroupWaitFiles
import ProvableZdr.Gate.Proof.Sub.ChildFit.FitAt
import ProvableZdr.Gate.Proof.Machine.Extra.Pid1SocketSite
import ProvableZdr.Gate.Proof.Machine.Extra.Pid1SocketExit

namespace ProvableZdr.Gate.Proof.Sub.ChildExec
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls KernelFrame Procs
open Extra.KernelStop Sub.ChildFit

private def SocketState (base : KernelData) (id : FileTableId) (table : FileTable) (k : KernelData) : Prop :=
  Pid1SocketFiles.Pinned id table k ∧ ChildFit.Pinned id k ∧ k.sockets = base.sockets

private theorem socketFrame {base k u id table} (h : SocketState base id table k)
    (tab : Pid1SocketFiles.Pinned id table u) (fds : u.openFiles = k.openFiles)
    (same : u.sockets = k.sockets) : SocketState base id table u := by
  refine ⟨tab,?_,same.trans h.2.2⟩
  intro key file sid found target
  obtain ⟨old,fd,entry,row,slot,eq⟩ := h.2.1 key file sid (fds ▸ found) target
  exact ⟨old,fd,entry,tab.2.1.trans (h.1.2.1.symm.trans row),slot,eq⟩

private theorem socketStage {base id table} : Extra.ExitGroupFrame.PreservesStage (SocketState base id table) := by
  intro child c last tid t work clear out a old off cur row ph run
  change SocketState base id table c.kernel at old
  change SocketState base id table last.kernel
  have tab : Pid1SocketFiles.Pinned id table last.kernel :=
    (privconst% ProvableZdr.Gate.Proof.Machine.Extra.Pid1SocketExit
      ProvableZdr.Gate.Proof.Extra.KernelStop.Pid1SocketFiles.stage) a old.1 off cur row ph run
  cases st : work.stage with
  | cleanup =>
    obtain ⟨_,m,next,mem,shape⟩ := exit_cleanup_body a.handler.facts cur row st run
    apply socketFrame old tab <;> rw [shape] <;> cases mem <;> rfl
  | release =>
    obtain ⟨_,events,released⟩ := exit_release_raw cur row st run
    let marked : KernelData := {c.kernel.modifyTask tid
      (fun t => {t with phase := .exiting {work with stage := .notify}}) with current := none}
    obtain ⟨pins,same⟩ := release_pinnedSockets (k := marked) (T := id) old.2.1
      ⟨a.handler.noKvm.files,a.handler.noKvm.vms⟩ (fun sid sock hit => a.sockets sid sock hit)
      (old.1.2.2 _ _ off row) released
    exact ⟨tab,pins,same.trans old.2.2⟩
  | notify =>
    obtain ⟨_,status,reported,events,ret,finish⟩ := exit_notify_exact a.handler.facts off cur row st run
    have choices := ret.finish_choices a.handler.facts a.init a.quiet a.handler.ready.actions off finish
    obtain ⟨fds,_,sockets,_⟩ := (privconst% ProvableZdr.Gate.Proof.Sub.ChildExec.ExitGroupWaitFiles
      ProvableZdr.Gate.Proof.Sub.ChildExec.retireTables) c.kernel tid t.process
    rcases choices with eq | eq <;> apply socketFrame old tab <;> rw [eq] <;> assumption

private theorem socketCommit {base id table} : Extra.ExitGroupFrame.PreservesCommit (SocketState base id table) := by
  intro child k tid t active old off row p status
  change SocketState base id table k at old
  have stored := (KernelFrame.Stored.groupExit k t.process p status (k.threadsInOrder t.process)).fields
  have tab := (privconst% ProvableZdr.Gate.Proof.Machine.Extra.Pid1SocketExit
    ProvableZdr.Gate.Proof.Extra.KernelStop.Pid1SocketFiles.commit) active old.1 off row p status
  have fds := congrArg KernelData.openFiles stored
  have sockets := congrArg KernelData.sockets stored
  exact socketFrame old tab fds sockets

/-- Every socket is unchanged across the entire child exit_group. The parent's
descriptor table pins each socket description through the release loop. -/
theorem exitGroup_sockets {h s w tid answers r} (inv : Invariant installed h s w) (mi : MachineInv s)
    (site : Pid1SocketFiles.LastSocketCloseBeforeFork)
    (call : KernelData.PendingSyscall s.external tid) (other : tid ≠ pid1)
    (nr : Engine.syscallNumber call.entry.context = 231)
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r) :
    r.kernel.sockets = s.external.sockets := by
  obtain ⟨child,facts⟩ := mi.procs
  obtain ⟨cur,row,_⟩ := pendingSyscall_lookup call
  obtain ⟨parent,parentAt,_,alive,_⟩ := mi.pid1.pid1Process.task
  obtain ⟨_,_,⟨table,atTable⟩,_⟩ := KernelFrame.task_resources facts.tasks parentAt (by simp [Task.holdsResources,alive])
  let S := SocketState s.external parent.fileTable table
  have start : S s.external := ⟨Pid1SocketFiles.Pinned.source mi parentAt atTable,
    pinned_of_held parentAt (pid1HoldsSockets_of_site site inv),rfl⟩
  rw [nr] at ran
  let raw := Engine.syscallArguments call.entry.context
  have which : catalog.lookup 231 = some (fun a => growingStacks (ExitGroup.execute (a.arg1.setWidth 32))) := rfl
  unfold Syscalls.execute at ran
  rw [which] at ran
  obtain ⟨last,accepted,kernel⟩ := Walk.runOutcome_ok ran
  unfold withDriverReleaseOnReturn at accepted
  obtain ⟨out,mid,body,tail⟩ := run_bind_ok accepted
  obtain ⟨rfl,kept⟩ := Walk.retry_exit (body := ExitGroup.execute (raw.arg1.setWidth 32))
    (ctx := ⟨s.external,answers,[],none,Engine.cpuInfo P⟩)
    (P := fun k => ExitGroupCall.Active child k ∧ k.current = some tid ∧
      k.task? tid = some call.task ∧ S k)
    (Q := fun out k => out = .exits ∧ S k)
    (fun k id addr n perm kind h => by
      have q := Quiet.grow k id addr n perm kind
      have old : S k := h.2.2.2
      refine ⟨h.1.grow ..,q.current.trans h.2.1,by simpa only [KernelData.task?,q.tasks] using h.2.2.1,?_⟩
      exact socketFrame old (old.1.same q.tasks (by simp only [KernelData.fileTable?,q.tables]))
        (by unfold StackGrowth.grow; split <;> rfl) (by unfold StackGrowth.grow; split <;> rfl))
    (fun h run => Extra.ExitGroupFrame.group (Q := S)
      socketStage socketCommit h.1 h.2.2.2 h.2.1 h.2.2.1 other run)
    ⟨.of_machine mi facts,cur,row,start⟩ body
  obtain ⟨_,midEq⟩ := Prod.mk.inj (Except.ok.inj tail)
  exact kernel ▸ midEq ▸ kept.2.2

end ProvableZdr.Gate.Proof.Sub.ChildExec
