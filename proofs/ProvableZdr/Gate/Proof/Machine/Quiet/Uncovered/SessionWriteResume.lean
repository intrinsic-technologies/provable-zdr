import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.SessionWriteEvents
import ProvableZdr.Gate.Proof.Sub.IoRetry.BodyAll
import ProvableZdr.Gate.Proof.Sub.IoRetry.Cut
import ProvableZdr.Gate.Proof.Sub.HandlerWalks.PipeRetry

/-! # A resumed `write` (1) emits no VSOCK close

PID 1 blocks in `write` on a VSOCK send or a pipe write. Its retry (`regular_trace_all`, a copy of
`Sub.HandlerWalks.regular_trace` that also records a retry ending in `.exits`) runs the chosen body from
the started kernel and then releases the wait. -/

namespace ProvableZdr.Gate.Proof.QuietRest.ParentWire.SessionOutputs
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls
open Contracts.Reply.HandlerEvents
open LinuxUser.Syscalls.Socket

namespace WriteResume

/-- The end of a resume step: the wait's descriptions are released from the restored selection
and the released sockets' outputs appended (a copy of `Sub.HandlerWalks`'s `finish_events`). -/
private theorem finish_events {ctx last : Context} {selected : Option Tid} {wait : Wait} {v : BitVec 64}
    (ran : (do
      match (wait.releaseOrder ({ctx.kernel with current := selected} : KernelData).openFileHeld).foldlM
          (fun (current : KernelData) file => current.releaseOpenFileChecked file)
          ({ctx.kernel with current := selected} : KernelData) with
      | .ok released => setReleased released
      | .error reason => throw (Stop.gap reason)
      pure (0 : BitVec 64)).run ctx = .ok (v,last)) :
    ∃ es, (let k := {ctx.kernel with current := selected}
      k.releaseOpenFilesChecked (wait.releaseOrder k.openFileHeld)) = .ok (last.kernel,es) ∧
      last.events = ctx.events ++ es := by
  cases fold : (wait.releaseOrder ({ctx.kernel with current := selected} : KernelData).openFileHeld).foldlM
      (fun (current : KernelData) file => current.releaseOpenFileChecked file)
      ({ctx.kernel with current := selected} : KernelData) with
  | error reason =>
    rw [fold] at ran
    dsimp only at ran
    first
      | (obtain ⟨_,_,bad,_⟩ := Contracts.Attempt.run_bind_ok ran; cases bad)
      | cases ran
  | ok u =>
    rw [fold] at ran
    dsimp only at ran
    obtain ⟨_,_,emit,ret⟩ := Contracts.Attempt.run_bind_ok ran
    cases ret
    rw [setReleased_run] at emit
    cases emit
    refine ⟨KernelData.releaseOutputs ctx.kernel u,?_,rfl⟩
    show KernelData.releaseOpenFilesChecked _ _ = _
    unfold KernelData.releaseOpenFilesChecked
    rw [fold]
    rfl

private theorem modify_task_events (f : Task → Task) : KeepsEvents (modifyCurrentTask f) := by
  unfold modifyCurrentTask modifyKernel getCurrent getCurrentTask
  repeat' handler_event_step

local macro "pass_guard " h:ident : term => `( (privconst% ProvableZdr.Gate.Proof.Machine.ChildResume
  ProvableZdr.Gate.Proof.Resume.run_else) $h )

local macro "guard_fails " h:ident : term => `( (privconst% ProvableZdr.Gate.Proof.Machine.ChildResume
  ProvableZdr.Gate.Proof.Resume.run_else_guard) $h )

local macro "pass_then " h:ident : term => `( (privconst% ProvableZdr.Gate.Proof.Machine.ChildResume
  ProvableZdr.Gate.Proof.Resume.run_then) $h )

set_option maxHeartbeats 1700000 in
/-- Copy of `Sub.HandlerWalks.regular_trace` without its outcome hypothesis: a retry ending in `.exits`
(a pipe write or stream send) is recorded as `.exits`, and one that restores or executes is
refused by `resumeStep`. -/
theorem regular_trace_all {ctx last : Context} {t entry wait op v}
    (found : ctx.kernel.task? pid1 = some t) (phase : t.phase = .blocked entry wait)
    (away : ctx.kernel.current ≠ some pid1) (quiet : t.signalPending = false)
    (which : (waitOperations pid1 t entry wait).resume = .asCurrent op)
    (gate : GateWait wait)
    (ran : (resumeStep pid1).run ctx = .ok (v,last)) : Sub.HandlerWalks.RegularTrace op wait t entry ctx last := by
  unfold resumeStep at ran
  have tail := Transfers.run_get_bind ran
  dsimp only at tail
  rw [found] at tail
  dsimp only at tail
  rw [phase] at tail
  dsimp only at tail
  rw [ite_eq_right (show ¬ (ctx.kernel.current == some pid1) = true from fun h => away (beq_iff_eq.mp h)),which] at tail
  dsimp only at tail
  obtain ⟨picked,c0,answer,tail⟩ := Contracts.Attempt.run_bind_ok tail
  cases picked with
  | some other =>
    dsimp only at tail
    obtain ⟨_,_,first,tail⟩ := Contracts.Attempt.run_bind_ok tail
    cases first
    dsimp only at tail
    exact absurd (by simp [quiet]) (guard_fails tail)
  | none =>
    have same : c0 = ctx := by
      split at answer
      · obtain ⟨g,m,rg,rest⟩ := Contracts.Attempt.run_bind_ok answer
        cases g
        · cases Contracts.Attempt.readIfNext_false_run rg
          simp only [Bool.not_false,ite_true] at rest
          exact (Contracts.Attempt.pure_run rest).2
        · simp only [Bool.not_true,Bool.false_eq_true,ite_false] at rest
          cases (Contracts.Attempt.pure_run rest).1
      · exact (Contracts.Attempt.pure_run answer).2
    have pickedEvents : c0.events = ctx.events := by rw [same]
    dsimp only at tail
    obtain ⟨_,_,first,tail⟩ := Contracts.Attempt.run_bind_ok tail
    cases first
    dsimp only at tail
    have tail := pass_guard tail
    obtain ⟨_,_,installed,tail⟩ := Contracts.Attempt.run_bind_ok tail
    cases installed
    obtain ⟨out,mid,body,tail⟩ := Contracts.Attempt.run_bind_ok tail
    cases out with
    | returns value =>
      dsimp only at tail
      have tail := pass_guard tail
      obtain ⟨_,c6,modifyRan,tail⟩ := Contracts.Attempt.run_bind_ok tail
      obtain ⟨tid,old,selected,found',kernel⟩ := Contracts.Attempt.modifyCurrentTask_run modifyRan
      have events := modify_task_events _ modifyRan
      have tail := Transfers.run_get_bind tail
      obtain ⟨es,released,append⟩ := finish_events tail
      refine .mk (start := {c0 with kernel := Resume.started ctx.kernel pid1 t entry}) rfl pickedEvents body
        (.returns _ _ _ selected found') ?_ (events ▸ append)
      rw [kernel] at released
      exact released
    | blocked =>
      dsimp only at tail
      obtain ⟨cur,c5,curRan,tail⟩ := Contracts.Attempt.run_bind_ok tail
      obtain ⟨same,lookup⟩ := Contracts.Attempt.getCurrentTask_run curRan
      rw [same] at tail
      cases saved : cur.phase <;> rw [saved] at tail <;> try contradiction
      case blocked en w =>
        dsimp only at tail
        have tail := pass_guard tail
        have tail := Transfers.run_get_bind tail
        obtain ⟨es,released,append⟩ := finish_events tail
        exact .mk (start := {c0 with kernel := Resume.started ctx.kernel pid1 t entry}) rfl pickedEvents body
          (.blocked _ _ _ lookup saved) released append
      all_goals first
        | (dsimp only at tail; cases tail; done)
        | (dsimp only at tail; obtain ⟨_,_,bad,_⟩ := Contracts.Attempt.run_bind_ok tail; cases bad)
    | exits =>
      dsimp only at tail
      have tail := pass_then tail
      have tail := Transfers.run_get_bind tail
      have tail := pass_guard tail
      have tail := Transfers.run_get_bind tail
      obtain ⟨es,released,append⟩ := finish_events tail
      exact .mk (start := {c0 with kernel := Resume.started ctx.kernel pid1 t entry}) rfl pickedEvents body
        .exits released append
    | restores c fp =>
      first
        | (dsimp only at tail; cases tail; done)
        | (dsimp only at tail; obtain ⟨_,_,bad,_⟩ := Contracts.Attempt.run_bind_ok tail; cases bad)
        | (dsimp only at tail; contradiction)
    | executes work =>
      first
        | (dsimp only at tail; cases tail; done)
        | (dsimp only at tail; obtain ⟨_,_,bad,_⟩ := Contracts.Attempt.run_bind_ok tail; cases bad)
        | (dsimp only at tail; contradiction)

/-- Stack growth keeps the facts a retried transfer reads at its start (as in
`Sub.IoRetry.resume_cut`). -/
private theorem grown_carried {k g : KernelData} (grew : KernelFrame.Grows k g)
    (old : Sub.IoRetry.Carried k) : Sub.IoRetry.Carried g :=
  grew.induct_state (A := Sub.IoRetry.Carried) old (by
    intro v id start count region hit now
    refine ⟨peerPages_step now.1 (PageStep.retryGrowth hit), ?_⟩
    unfold StackGrowth.grow
    split <;>
      exact ⟨⟨now.2.1.root, now.2.1.init, now.2.1.actions⟩, ⟨now.2.2.1.files, now.2.2.1.vms⟩, now.2.2.2⟩)

/-- The kernel a retry body starts from keeps the mask rows and delivery readiness (as in
`KfSigkill.started_hold`). -/
private theorem started_ready_rows {k : KernelData} {t : Task} {entry wait}
    (ready : MaskSteps.ReadyRows k) (row : k.task? pid1 = some t) (phase : t.phase = .blocked entry wait) :
    MaskSteps.ReadyRows (Resume.started k pid1 t entry) := by
  refine ⟨?_, (privconst% ProvableZdr.Gate.Proof.Machine.ChildResume ProvableZdr.Gate.Proof.Resume.started_ready) row ready.2⟩
  apply (ready.1.tables (u := {k with current := some pid1}) rfl rfl).set row
  exact ⟨id,(fun _ => by simp [Task.exitWork,phase]),fun _ _ mem _ => mem⟩

/-- The facts at the kernel a PID-1 retry starts from, after stack growth. -/
private theorem retry_source {s : KernelState} {g : KernelData} {t entry wait} (mi : MachineInv s)
    (grew : KernelFrame.Grows s.external g) (found : s.external.task? pid1 = some t)
    (phase : t.phase = .blocked entry wait) (transfer : Sub.IoRetry.TransferWait wait)
    (off : s.external.current ≠ some pid1) :
    Sub.IoRetry.Carried g ∧ MaskSteps.Rows g ∧ Sub.IoRetry.BodySource g pid1 t entry wait := by
  have before := grew.quiet
  have row : g.task? pid1 = some t := by simpa only [KernelData.task?,before.tasks] using found
  obtain ⟨_, facts⟩ := mi.procs
  have carried := grown_carried grew ⟨mi.peerPages,
    Files.DeliveryReady.of_process mi.pid1.pid1Process mi.defaultActions, mi.pid1.noKvm, mi.sockets⟩
  refine ⟨carried, (MaskSteps.Rows.of_fields mi.masks).tables before.tasks before.processes,
    row, phase, transfer, before.current ▸ off, carried.2.1, carried.2.2.1, carried.2.2.2, ?_,
    fun ne => absurd rfl ne⟩
  intro id t' hit same
  exact Sub.IoRetry.solo_of_leaders facts.leaders found id t'
    (by simpa only [KernelData.task?,before.tasks] using hit) same

/-- Releasing a send wait whose description a descriptor still names releases nothing. -/
private theorem retainedSendRelease {k u : KernelData} {it : SocketTransfer} {notes : List Event}
    (retained : ∃ id table fd desc, k.fileTable? id = some table ∧
      table.descriptors.get? fd = some desc ∧ desc.openFileId = it.file)
    (rel : k.releaseOpenFilesChecked ((Wait.socket (.vsock (.send it))).releaseOrder k.openFileHeld) =
      .ok (u, notes)) : notes = [] := by
  obtain ⟨id, table, fd, desc, tableAt, slot, name⟩ := retained
  have held : k.openFileHeld it.file = true :=
    name ▸ LinuxUserProofs.TwoProcessFrame.held_of_descriptor k tableAt slot
  have order : (Wait.socket (.vsock (.send it))).releaseOrder k.openFileHeld = [] := by
    simp [Wait.releaseOrder, Wait.references, SocketWait.references, held]
  rw [order] at rel
  exact (congrArg Prod.snd (Except.ok.inj rel)).symm.trans (KernelData.releaseOutputs_self k)

/-- A resumed VSOCK send of PID 1 emits no VSOCK close. The retry (`regular_trace_all`) runs
`Vsock.resumeTransfer it true false`, which emits stream bytes only (`WriteEvents.resumeSend`), and
keeps the descriptor tables (`Sub.IoRetry.bodyFrames`). A descriptor still names the waited
description (`MachineInv.fds.blockedSession`), so releasing the wait releases nothing. -/
theorem send_resume_no_close {h s w answers r t entry it} (inv : Invariant installed h s w)
    (mi : MachineInv s) (found : s.external.task? pid1 = some t)
    (phase : t.phase = .blocked entry (.socket (.vsock (.send it))))
    (off : s.external.current ≠ some pid1)
    (run : Syscalls.run s.external answers (Syscalls.resume pid1) (Engine.cpuInfo P) = .ok r) :
    NoCloses r.events := by
  obtain ⟨outer,last,_,grew,empty,took,ev,_,_⟩ := Sub.HandlerWalks.resume_envelope run
  have before := grew.quiet
  obtain ⟨carried, rows, source⟩ := retry_source mi grew found phase
    (.inr (.inr (.inr (.inr (.inl ⟨it, rfl⟩))))) off
  have which : (waitOperations pid1 t entry (.socket (.vsock (.send it)))).resume =
      .asCurrent (Vsock.resumeTransfer it true false) := rfl
  obtain @⟨src,mid,out,committed,notes,kernel,first,body,record,release,append⟩ :=
    regular_trace_all source.found phase source.away (inv.endpoint.pid1Quiet.not_pending found)
      which trivial took
  have start := started_ready_rows ⟨rows, carried.2.1⟩ source.found phase
  rw [← kernel] at start
  have bodyEv := (WriteEvents.resumeSend it false start body (by rw [first, empty]; exact NoCloses.nil)).2
  have post := Sub.IoRetry.bodyFrames source (.retry which) kernel body
  have recorded : committed.fileTables = mid.kernel.fileTables := by
    cases record <;> rfl
  have tables := recorded.trans (post.tables.trans before.tables)
  obtain ⟨id, table, fd, desc, tableAt, slot, name⟩ := mi.fds.blockedSession found (.inr phase)
  try dsimp only at release
  have silent := retainedSendRelease ⟨id, table, fd, desc,
    by simpa only [KernelData.fileTable?, tables] using tableAt, slot, name⟩ release
  rw [ev, append, silent, List.append_nil]
  exact bodyEv

/-- `Pipe.resumeWrite` looks its pipe up first (a copy of `Sub.HandlerWalks.pipe_from_run`). -/
private theorem pipe_write_from_run {c next : Context} {file buffers count written out}
    (run : (Pipe.resumeWrite file buffers count written).run c = .ok (out,next)) :
    ∃ f id, c.kernel.openFiles.openFiles.get? file = some f ∧ f.target = .pipe id := by
  unfold Pipe.resumeWrite at run
  obtain ⟨⟨f,id⟩,mid,lookup,_⟩ := Contracts.Attempt.run_bind_ok run
  change ((do let some f := (← get).kernel.openFiles.openFiles.get? file | throw .heldOpenFileMissing
              match f.target.testPipe with
              | .is p => pure (f,p)
              | .isNot | .unknown => throw (.invariant "the open description a blocked pipe call waits on is not a pipe")
            : SysM (OpenFile × PipeId)).run c) = _ at lookup
  have tail := Transfers.run_get_bind lookup
  split at tail <;> try contradiction
  rename_i opened found
  cases target : opened.target <;> simp [target,OpenTarget.testPipe] at tail
  all_goals first | exact ⟨_,_,found,target⟩ | cases tail

/-- A resumed pipe write of PID 1 emits nothing. The retry (`regular_trace_all`) runs
`Pipe.resumeWrite`, which keeps the event list (`Contracts.Reply.PipeWriteEvents.resume`), and the
waited description stays a pipe (`Sub.IoRetry.bodyFrames`), so releasing it emits nothing
(`Sub.HandlerWalks.release_pipe`). -/
theorem pipe_write_resume_events {h s w answers r t entry file buffer count written}
    (inv : Invariant installed h s w) (mi : MachineInv s) (found : s.external.task? pid1 = some t)
    (phase : t.phase = .blocked entry (.pipeWrite file buffer count written))
    (off : s.external.current ≠ some pid1)
    (run : Syscalls.run s.external answers (Syscalls.resume pid1) (Engine.cpuInfo P) = .ok r) :
    r.events = [] := by
  obtain ⟨outer,last,_,grew,empty,took,ev,_,_⟩ := Sub.HandlerWalks.resume_envelope run
  obtain ⟨carried, _, source⟩ := retry_source mi grew found phase
    (.inr (.inr (.inl ⟨_, _, _, _, rfl⟩))) off
  have which : (waitOperations pid1 t entry (.pipeWrite file buffer count written)).resume =
      .asCurrent (Pipe.resumeWrite file [⟨buffer.toNat, count⟩] count written) := rfl
  obtain @⟨src,mid,out,committed,notes,kernel,first,body,record,release,append⟩ :=
    regular_trace_all source.found phase source.away (inv.endpoint.pid1Quiet.not_pending found)
      which trivial took
  have startReady : Files.DeliveryReady src.kernel := by
    rw [kernel]
    exact (privconst% ProvableZdr.Gate.Proof.Machine.ChildResume ProvableZdr.Gate.Proof.Resume.started_ready)
      source.found carried.2.1
  have caller : src.kernel.currentTask?.map Task.process = some .namespaceInit := by
    have cur : src.kernel.current = some pid1 := by rw [kernel]; rfl
    rw [KernelData.currentTask?, cur, Option.bind_some]
    exact startReady.init
  have bodyEv := Contracts.Reply.PipeWriteEvents.resume _ _ _ _ startReady.root caller body
  obtain ⟨f, id, atFile, target⟩ := pipe_write_from_run body
  have atOuter : outer.kernel.openFiles.openFiles.get? file = some f := by
    rw [kernel] at atFile
    exact atFile
  have post := Sub.IoRetry.bodyFrames source (.retry which) kernel body
  obtain ⟨after, afterAt, _, keptT⟩ := post.descriptions.kept file f atOuter
  have pipeT : after.target = .pipe id := by
    rcases keptT with same | ⟨_, _, _, other⟩ | ⟨_, _, _, other⟩ | ⟨_, _, _, other⟩
    · rw [same, target]
    all_goals (rw [target] at other; cases other)
  have free := (Sub.IoRetry.body_free carried
    (show GateWait (.pipeWrite file buffer count written) from trivial) source.found (.retry which) kernel body).1
  have held : Sub.HandlerWalks.HeldPipe file
      ({committed with current := Resume.restoredSelection outer.kernel committed out} : KernelData).current
      {committed with current := Resume.restoredSelection outer.kernel committed out} := by
    cases record <;> exact ⟨rfl, ⟨after, id, afterAt, pipeT⟩, ⟨free.files, free.vms⟩⟩
  have silent := (Sub.HandlerWalks.release_pipe held _ rfl release).1
  rw [ev, append, silent, List.append_nil, bodyEv, first, empty]

end WriteResume

end ProvableZdr.Gate.Proof.QuietRest.ParentWire.SessionOutputs
