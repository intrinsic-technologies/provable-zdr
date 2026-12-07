import ProvableZdr.Gate.Proof.Machine.Extra.Wait4HistoryAdmin
import ProvableZdr.Gate.Proof.Machine.Extra.Wait4HistoryNotify
import ProvableZdr.Gate.Proof.Machine.Extra.ExitGroupFrame

namespace ProvableZdr.Gate.Proof.Extra.KernelStop.Wait4Handler.GroupExit
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs KernelFrame
open LinuxUser.Syscalls Procs Walk

private abbrev ParentRows (base k : KernelData) :=
  k.task? pid1 = base.task? pid1 ∧ DefaultChildSignal k

private theorem stage {base : KernelData} {c last : Context} {child tid task work clear out}
    (a : ExitGroupCall.Active child c.kernel) (old : ParentRows base c.kernel) (off : tid ≠ pid1)
    (sel : c.kernel.current = some tid) (row : c.kernel.task? tid = some task) (ph : task.phase = .exiting work)
    (ran : (Exit.advance work clear).run c = .ok (out,last)) : ParentRows base last.kernel := by
  cases st : work.stage with
  | cleanup =>
    obtain ⟨_,m,next,frame,eq⟩ := exit_cleanup_body a.handler.facts sel row st ran
    have same {k u : KernelData} (edit : MemoryFrame k u) : u.tasks = k.tasks ∧ u.processes = k.processes := by
      cases edit; exact ⟨rfl,rfl⟩
    obtain ⟨tasks,groups⟩ := same frame
    rw [eq]
    refine ⟨?_,old.2.of_processes groups⟩
    change (m.modifyTask tid _).task? pid1 = _
    rw [Procs.task?_modifyTask,ite_eq_right off]
    simpa only [KernelData.task?,tasks] using old.1
  | release =>
    obtain ⟨_,_,_,tasks,groups⟩ := exit_release_body a.handler a.sockets sel row ph st ran
    have eq := VM.finishExitStage_task c.kernel tid work .notify pid1
    rw [ite_eq_right off] at eq
    exact ⟨(show last.kernel.task? pid1 = _ by simpa only [KernelData.task?,tasks] using eq).trans old.1,
      old.2.of_processes groups⟩
  | notify =>
    obtain ⟨_,_,_,_,ret,finish⟩ := exit_notify_exact a.handler.facts off sel row st ran
    obtain ⟨task,group⟩ := retire_parent_rows ret off a.handler.facts.parents a.init a.quiet old.2 finish
    exact ⟨task.trans old.1,fun p row => old.2 p (group ▸ row)⟩

private theorem commit {base : KernelData} : ExitGroupFrame.PreservesCommit (ParentRows base) := by
  intro child k tid task h old off row p status
  have diff : task.process ≠ .namespaceInit := fun eq => off
    (congrArg ProcessId.leaderTid ((h.handler.facts.leaders _ _ row).symm.trans eq))
  have kept := (privconst% ProvableZdr.Gate.Proof.Machine.ProcessExitCommit ProvableZdr.Gate.Proof.Procs.ExitGroupCall.initRows)
    off diff (ExitGroupCall.members h.handler.facts.leaders row) p status
  exact ⟨kept.1.trans old.1,fun p row => old.2 p (kept.2 ▸ row)⟩

theorem dispatch {s : KernelState} {tid a r} (mi : MachineInv s) (sig : DefaultChildSignal s.external)
    (call : KernelData.PendingSyscall s.external tid) (nr : Engine.syscallNumber call.entry.context = 231)
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) a (Engine.cpuInfo P) = .ok r) : Rows s.external r.kernel := by
  obtain ⟨child,facts⟩ := mi.procs
  obtain ⟨cur,found,phase⟩ := pendingSyscall_lookup call
  have off : tid ≠ pid1 := by
    rintro rfl
    obtain ⟨_,_,registers⟩ := mi.pid1Ctx.pending found phase
    have listed := registers.1.allowed
    rw [nr] at listed
    exact absurd listed (by decide)
  have prior : ExitGroupCall.Active child s.external := .of_machine mi facts
  rw [nr] at ran
  apply Rows.dispatch (handler := fun raw => growingStacks (ExitGroup.execute (raw.arg1.setWidth 32))) rfl _ ran
  intro last out body
  have frame : ParentRows s.external last.kernel := by
    apply stack_retries (Q := fun _ k => ParentRows s.external k) _ body
    intro c last out growth run
    have active := growth.induct_state prior (fun _ _ _ _ _ _ h => h.grow ..)
    have qc := growth.quiet
    have rows : ParentRows s.external c.kernel :=
      ⟨by simp only [KernelData.task?,qc.tasks], sig.of_processes qc.processes⟩
    exact (ExitGroupFrame.group (Q := ParentRows s.external) (fun h old off cur row ph run => stage h old off cur row ph run) commit (task := call.task) active rows (qc.current.trans cur)
      (by simpa only [KernelData.task?,qc.tasks] using found) off run).2
  exact ⟨fun _ => congrArg (Option.map Task.phase) frame.1,fun _ => frame.2⟩

end ProvableZdr.Gate.Proof.Extra.KernelStop.Wait4Handler.GroupExit
