import ProvableZdr.Gate.Proof.Sub.ChildExec.ExitGroupParent
import ProvableZdr.Gate.Proof.Machine.Extra.ExitReleaseTables

namespace ProvableZdr.Gate.Proof.Sub.ChildExec
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls KernelFrame Procs
open Extra.KernelStop Sub.KfFields.ParentRaw

/-- Every open description referenced by PID 1's current blocked call still
resolves to its value at the start of group exit. -/
private structure WaitFiles (base k : KernelData) : Prop where
  tables : ReleaseTables k
  held : ∀ {e w file}, Coverage.WaitingAt k pid1 e w → file ∈ w.references →
    k.openFiles.openFiles.get? file = base.openFiles.openFiles.get? file

private theorem previousWait {k u : KernelData} {e w file} (back : WaitBack k u)
    (row : Coverage.WaitingAt u pid1 e w) (mem : file ∈ w.references) :
    Coverage.WaitingAt k pid1 e w := by
  obtain ⟨old,was,change⟩ := back.waits row
  cases change with
  | same => exact was
  | reaped => simp [Wait.references] at mem

private theorem WaitFiles.frame {base k u : KernelData} (old : WaitFiles base k) (back : WaitBack k u)
    (fds : u.openFiles = k.openFiles) (pipes : u.pipes = k.pipes) (sockets : u.sockets = k.sockets)
    (vms : u.drivers.kvm = k.drivers.kvm) : WaitFiles base u :=
  ⟨old.tables.frame fds pipes sockets vms, fun row mem => fds ▸ old.held (previousWait back row mem) mem⟩

private theorem WaitFiles.idle {base k : KernelData} (h : WaitFiles base k) :
    Extra.ExitGroupFrame.Idle (WaitFiles base) k :=
  h.frame (.phase rfl) rfl rfl rfl rfl

private theorem WaitFiles.unidle {base k : KernelData} (h : Extra.ExitGroupFrame.Idle (WaitFiles base) k) :
    WaitFiles base k :=
  WaitFiles.frame (k := {k with current := none}) h (.phase rfl) rfl rfl rfl rfl

private theorem retireTables (k : KernelData) (tid : Tid) (pid : ProcessId) :
    let u := VM.retireExitTask k tid pid
    u.openFiles = k.openFiles ∧ u.pipes = k.pipes ∧ u.sockets = k.sockets ∧ u.drivers.kvm = k.drivers.kvm := by
  unfold VM.retireExitTask KernelData.rememberLeader KernelData.retireSignalTarget
  repeat' first | exact ⟨rfl,rfl,rfl,rfl⟩ | split | dsimp only [Id.run]

private theorem waitStage {base : KernelData} : Extra.ExitGroupFrame.PreservesStage (WaitFiles base) := by
  intro child c last tid t work clear out active old off cur found ph ran
  have old := WaitFiles.unidle (k := c.kernel) old
  apply WaitFiles.idle
  have back := Sub.KfFields.ParentRaw.stage active cur found ph off ran
  cases st : work.stage with
  | cleanup =>
    obtain ⟨_,mid,next,mem,shape⟩ := exit_cleanup_body active.handler.facts cur found st ran
    apply old.frame back <;> rw [shape] <;> cases mem <;> rfl
  | release =>
    obtain ⟨_,events,run⟩ := exit_release_raw cur found st ran
    let marked : KernelData := {c.kernel.modifyTask tid
      (fun v => {v with phase := .exiting {work with stage := .notify}}) with current := none}
    have released := release_departed_files (k := marked) (old.tables.frame rfl rfl rfl rfl) run
    refine ⟨released.tables,?_⟩
    intro e w file row mem
    have was := previousWait back row mem
    obtain ⟨parent,parentAt,blocked⟩ := was
    have atMarked : marked.task? pid1 = some parent := by
      change (c.kernel.modifyTask tid _).task? pid1 = _
      rw [LinuxUserProofs.task?_modifyTask,ite_eq_right off,parentAt]
    exact (released.files pid1 parent w file atMarked (by simp [Task.heldWait,blocked]) mem).trans
      (old.held ⟨parent,parentAt,blocked⟩ mem)
  | notify =>
    obtain ⟨_,status,reported,events,ret,finish⟩ := exit_notify_exact active.handler.facts off cur found st ran
    have choices := ret.finish_choices active.handler.facts active.init active.quiet active.handler.ready.actions off finish
    obtain ⟨fds,pipes,sockets,vms⟩ := retireTables c.kernel tid t.process
    rcases choices with eq | eq <;> apply old.frame back <;> rw [eq] <;> assumption

private theorem waitCommit {base : KernelData} : Extra.ExitGroupFrame.PreservesCommit (WaitFiles base) := by
  intro child k tid t active old off row p status
  have old := WaitFiles.unidle (k := k) old
  apply WaitFiles.idle
  have stored := (KernelFrame.Stored.groupExit k t.process p status (k.threadsInOrder t.process)).fields
  apply old.frame (.kept (ScheduleRows.group_exit k t.process p status (k.threadsInOrder t.process)).waits)
  · have eq := congrArg KernelData.openFiles stored
    exact eq
  · have eq := congrArg KernelData.pipes stored
    exact eq
  · have eq := congrArg KernelData.sockets stored
    exact eq
  · have eq := congrArg (fun k : KernelData => k.drivers.kvm) stored
    exact eq

/-- The child may release its last descriptors during synchronous group exit.
PID 1's saved wait keeps each of its open descriptions through that release. -/
theorem exitGroup_waitFiles {h s w tid answers r} (inv : Invariant installed h s w)
    (mi : MachineInv s) (call : KernelData.PendingSyscall s.external tid) (other : tid ≠ pid1)
    (nr : Engine.syscallNumber call.entry.context = 231)
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r) :
    ∀ t wait file, s.external.task? pid1 = some t → t.heldWait = some wait → file ∈ wait.references →
      r.kernel.openFiles.openFiles.get? file = s.external.openFiles.openFiles.get? file := by
  have stop := inv.sourceFacts.extra.stop
  have tables : ReleaseTables s.external := ⟨stop.files,stop.ownership.1,stop.ownership.2,mi.sockets,
    ⟨mi.pid1.noKvm.files,mi.pid1.noKvm.vms⟩⟩
  obtain ⟨child,facts⟩ := mi.procs
  obtain ⟨cur,row,_⟩ := pendingSyscall_lookup call
  have same := Sub.PhaseWindows.exit_group_exact inv mi (Sub.MTruncate.InitSig.initActionsEmpty inv) call nr ran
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
      k.task? tid = some call.task ∧ WaitFiles s.external k)
    (Q := fun out k => out = .exits ∧ WaitFiles s.external k)
    (fun k id addr n perm kind h => by
      have q := Quiet.grow k id addr n perm kind
      refine ⟨h.1.grow ..,q.current.trans h.2.1,by simpa only [KernelData.task?,q.tasks] using h.2.2.1,?_⟩
      apply h.2.2.2.frame (.phase (.of_tasks q.tasks)) <;> unfold StackGrowth.grow <;> split <;> rfl)
    (fun h run => by
      obtain ⟨exits,held⟩ := Extra.ExitGroupFrame.group (Q := WaitFiles s.external)
        waitStage waitCommit h.1 h.2.2.2.idle h.2.1 h.2.2.1 other run
      exact ⟨exits,WaitFiles.unidle held⟩)
    ⟨.of_machine mi facts,cur,row,⟨tables,fun _ _ => rfl⟩⟩ body
  obtain ⟨_,midEq⟩ := Prod.mk.inj (Except.ok.inj tail)
  have kept : WaitFiles s.external r.kernel := kernel ▸ midEq ▸ kept
  intro t wait file found held member
  obtain ⟨parent,parentAt,_,alive,_⟩ := mi.pid1.pid1Process.task
  cases Option.some.inj (parentAt.symm.trans found)
  obtain ⟨entry,phase⟩ : ∃ e, t.phase = .blocked e wait := by
    cases ph : t.phase <;> simp_all [Task.heldWait,Task.exitWork]
  have target : (r.kernel.task? pid1).map Task.phase = some (.blocked entry wait) := by
    rw [same,found,Option.map_some,phase]
  obtain ⟨new,newAt,ph⟩ := Option.map_eq_some_iff.mp target
  exact kept.held ⟨new,newAt,ph⟩ member

end ProvableZdr.Gate.Proof.Sub.ChildExec
