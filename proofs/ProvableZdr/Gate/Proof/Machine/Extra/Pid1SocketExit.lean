import ProvableZdr.Gate.Proof.Machine.Extra.Pid1SocketTable
import ProvableZdr.Gate.Proof.Machine.Extra.ExitGroupFrame
import ProvableZdr.Gate.Proof.Machine.KernelFrame.Dispatch

namespace ProvableZdr.Gate.Proof.Extra.KernelStop.Pid1SocketFiles
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs KernelFrame Procs Walk LinuxUser.Syscalls

private theorem stage {id table} : ExitGroupFrame.PreservesStage (Pinned id table) := by
  intro child c last tid t work clear out a h off cur row ph ran
  change Pinned id table c.kernel at h
  change Pinned id table last.kernel
  cases st : work.stage with
  | cleanup =>
    obtain ⟨_,m,next,frame,eq⟩ := exit_cleanup_body a.handler.facts cur row st ran
    have mid : Pinned id table m := by cases frame; exact h
    rw [eq]
    exact mid.modify tid (fun t => {t with phase := .exiting next}) (fun _ => rfl)
  | release =>
    obtain ⟨_,es,ok⟩ := exit_release_raw cur row st ran
    let m : KernelData := {c.kernel.modifyTask tid (fun t => {t with phase := .exiting {work with stage := .notify}}) with current := none}
    have mid : Pinned id table m := h.modify tid _ (fun _ => rfl)
    exact mid.release (h.2.2 _ _ off row) ⟨a.handler.noKvm.files,a.handler.noKvm.vms⟩ a.sockets ok
  | notify =>
    obtain ⟨_,status,reported,_,ret,finish⟩ := exit_notify_exact a.handler.facts off cur row st ran
    have mid := h.retire off ret
    let retired := VM.retireExitTask c.kernel tid t.process
    let marked := retired.modifyProcess tid.toProcessId fun p => {p with groupExit := some status,leaderExitStatus := some reported}
    have pre : Pinned id table marked := mid
    rcases ret.finish_choices a.handler.facts a.init a.quiet a.handler.ready.actions off finish with eq | eq
    · exact eq ▸ pre
    · exact eq ▸ pre.reap _

private theorem commit {id table} : ExitGroupFrame.PreservesCommit (Pinned id table) := by
  intro child k tid t a h off row p status
  let u := VM.startGroupExitMembers k t.process p status (k.threadsInOrder t.process)
  change Pinned id table k at h
  change Pinned id table u
  have members := ExitGroupCall.members a.handler.facts.leaders row
  have snap : ∀ x ∈ k.threadsInOrder t.process, k.task? x.1 = some x.2 ∧ x.2.phase ≠ .exec := by
    intro x mem
    rw [members] at mem
    obtain rfl := List.mem_singleton.mp mem
    exact ⟨row,a.handler.facts.noExec_of_empty a.handler.empty row⟩
  have st := Staged.groupExit a.handler.facts.tasks t.process p status (k.threadsInOrder t.process) snap
  have root := (privconst% ProvableZdr.Gate.Proof.Machine.ProcessExitCommit ProvableZdr.Gate.Proof.Procs.ExitGroupCall.initRows)
    off (fun eq => off (congrArg ProcessId.leaderTid ((a.handler.facts.leaders _ _ row).symm.trans eq))) members p status
  have rest := st.rest
  simp only [restView,Prod.mk.injEq] at rest
  apply h.of_rows (congrArg (Option.map Task.fileTable) root.1) _ _
  · intro key new _ hit
    obtain ⟨old,was,kept⟩ := st.rows key new hit
    exact ⟨old,was,kept.fileTable⟩
  · simp only [KernelData.fileTable?,rest.2.1]

theorem group {s : KernelState} {tid answers r} (prior : Holds s.external) (mi : MachineInv s)
    (call : KernelData.PendingSyscall s.external tid) (nr : Engine.syscallNumber call.entry.context = 231)
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r) : Holds r.kernel := by
  have files := (KernelFrame.childExitGroupDeparts mi call nr ran).1.files
  obtain ⟨child,facts⟩ := mi.procs
  obtain ⟨cur,found,ph⟩ := pendingSyscall_lookup call
  have off : tid ≠ pid1 := by
    rintro rfl
    obtain ⟨_,_,regs⟩ := mi.pid1Ctx.pending found ph
    have allowed := regs.1.allowed
    rw [nr] at allowed
    exact absurd allowed (by decide)
  rw [nr] at ran
  apply of_pinned prior mi (socketBack_of_files files)
  intro id table h
  refine (Walk.dispatch_rel (R := Pinned id table) (post := fun _ => True)
    (handler := fun raw => growingStacks (ExitGroup.execute (raw.arg1.setWidth 32))) rfl ?_
    (fun prior q => prior.same q.tasks (by simp only [KernelData.fileTable?,q.tables])) ran).1
  intro last out body
  refine ⟨?_,trivial⟩
  apply stack_retries (Q := fun _ k => Pinned id table k) _ body
  intro c last out growth run
  have active := growth.induct_state (ExitGroupCall.Active.of_machine mi facts) (fun _ _ _ _ _ _ h => h.grow ..)
  have q := growth.quiet
  have frame := h.same (u := c.kernel) q.tasks (by simp only [KernelData.fileTable?,q.tables])
  exact (ExitGroupFrame.group (Q := Pinned id table) stage commit active frame (q.current.trans cur)
    (task := call.task) (by simpa only [KernelData.task?,q.tasks] using found) off run).2

theorem exit {s : KernelState} {tid t work answers r} (prior : Holds s.external) (mi : MachineInv s)
    (cur : s.external.current = some tid) (row : s.external.task? tid = some t) (ph : t.phase = .exiting work)
    (ran : runOutcome s.external answers (advanceExit work) (Engine.cpuInfo P) = .ok r) : Holds r.kernel := by
  have files := (KernelFrame.childExitDeparts mi cur row ph ran).1.files
  have off : tid ≠ pid1 := by
    rintro rfl
    obtain ⟨root,atRoot,_,alive,_⟩ := mi.pid1.pid1Process.task
    cases Option.some.inj (atRoot.symm.trans row)
    simp [Task.exitWork,ph] at alive
  obtain ⟨child,facts⟩ := mi.procs
  obtain ⟨last,body,eq⟩ := Walk.runOutcome_ok ran
  apply of_pinned prior mi (socketBack_of_files files)
  intro id table old
  rw [eq]
  unfold advanceExit at body
  apply stack_retries (Q := fun _ k => Pinned id table k) _ body
  intro c last out growth run
  have a := growth.induct_state (ExitGroupCall.Active.of_machine mi facts) (fun _ _ _ _ _ _ h => h.grow ..)
  have q := growth.quiet
  exact stage a (old.same (u := c.kernel) q.tasks (by simp only [KernelData.fileTable?,q.tables])) off
    (q.current.trans cur) (by simpa only [KernelData.task?,q.tasks] using row) ph run

end ProvableZdr.Gate.Proof.Extra.KernelStop.Pid1SocketFiles
