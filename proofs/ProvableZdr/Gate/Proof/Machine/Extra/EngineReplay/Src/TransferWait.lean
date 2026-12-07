import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.PendingIngress
import ProvableZdr.Gate.Proof.Machine.Extra.ReplySafeWrite
import ProvableZdr.Gate.Proof.Machine.Extra.IoFrames.ReadBody
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.ExitIngress

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay.Src
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls
open KernelStop KernelStop.IoFrames

private def NoRetainedWait (tid : Tid) (k : KernelData) : Prop :=
  ∀ t work, k.task? tid = some t → t.phase = .exiting work → work.wait = none

private theorem readWait {s : KernelState} {tid pipe answers r} (mi : MachineInv s) (input : EngineInput s tid pipe)
    (call : KernelData.PendingSyscall s.external tid)
    (nr : (Engine.syscallNumber call.entry.context).toNat = 0 ∨ (Engine.syscallNumber call.entry.context).toNat = 19)
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r) : NoRetainedWait tid r.kernel := by
  have target := engine_read_fd mi input.image.1 input.image.2 call nr
  let raw := Engine.syscallArguments call.entry.context
  have dispatch {n : BitVec 64} {body : SysM Outcome} {handler : RawArguments → SysM Outcome}
      (number : Engine.syscallNumber call.entry.context = n)
      (route : catalog.lookup n = some handler) (applyBody : handler raw = growingStacks body)
      (rows : ∀ {c last : Context} {out}, ReadFd (raw.arg1.setWidth 32).toNat c.kernel →
        body.run c = .ok (out,last) → TransferFrame c.kernel last.kernel) : NoRetainedWait tid r.kernel := by
    obtain ⟨mid,ok,_,tasks,_⟩ := Cleanup.OpenEvents.dispatch_outcome_release route (number ▸ ran)
    change (handler raw).run _ = _ at ok
    rw [applyBody] at ok
    have kept : NoRetainedWait tid mid.kernel := by
      apply KernelFrame.stack_retries (Q := fun _ k => NoRetainedWait tid k) _ ok
      intro c last out grown success
      have atFd := grown.induct_state (A := ReadFd (raw.arg1.setWidth 32).toNat) target (fun _ id a n r _ old => old.grow id a n r.permissions r.kind)
      have frame := (rows atFd success).rows
      obtain ⟨sel,found,ph⟩ := pendingSyscall_lookup call
      have atC : c.kernel.task? tid = some call.task := by simpa only [KernelData.task?,grown.quiet.tasks] using found
      obtain ⟨_,_,b,row,_,_,_,_,_,modes⟩ := frame.caller tid call.task (grown.quiet.current.trans sel) atC
      intro t work hit exit_
      cases Option.some.inj (row.symm.trans hit)
      rcases modes with same | ⟨_,_,_,blocked⟩
      · cases (same.trans ph).symm.trans exit_
      · cases blocked.symm.trans exit_
    intro t work hit ph
    exact kept t work (by simpa only [KernelData.task?,← tasks] using hit) ph
  rcases nr with n|n
  · exact dispatch (BitVec.eq_of_toNat_eq (y := 0#64) n) rfl rfl (fun target ran => read_body (.decode raw) target ran)
  · exact dispatch (BitVec.eq_of_toNat_eq (y := 19#64) n) rfl rfl (fun target ran => readv_body (.decode raw) target ran)

private abbrev Pass := privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.writePass
private abbrev Clamp := privconst% LinuxUser.Syscalls.Files.Iovec LinuxUser.Syscalls.Files.clampIovecs

private theorem clampBound {iter : Files.ImportedIovecs} (xs acc : List Files.Iovec) (n : Nat)
    (bounded : n ≤ Files.maxRwCount) (ok : Clamp xs n acc = .ok iter) : iter.request ≤ Files.maxRwCount := by
  induction xs generalizing n acc with
  | nil => cases ok; exact bounded
  | cons x xs ih =>
    revert ok
    run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
      `LinuxUser.Syscalls.Files.Iovec `LinuxUser.Syscalls.Files.clampIovecs))))
    intro ok
    split at ok <;> try contradiction
    apply ih _ _ _ ok
    omega

private theorem boundedImport {buffers : List Files.Iovec} {iter : Files.ImportedIovecs}
    (ok : Files.importIovecs buffers = .ok iter) : iter.request ≤ Files.maxRwCount := by
  unfold Files.importIovecs at ok
  split at ok
  · rename_i b
    cases valid : AddressSpace.isUserRange b.address (min b.length Files.maxRwCount) with
    | false => simp [valid] at ok <;> cases ok
    | true =>
      simp only [valid] at ok
      cases ok
      exact Nat.min_le_right ..
  · exact clampBound _ _ _ (Nat.zero_le _) ok

private theorem importBound {ctx last : Context} {address count iter}
    (ran : (Files.importUserIovecs address count).run ctx = .ok (.imported iter,last)) :
    iter.request ≤ Files.maxRwCount := by
  unfold Files.importUserIovecs at ran
  split at ran <;> first | (cases ran; done) | skip
  split at ran <;> first | (cases ran; done) | skip
  obtain ⟨allocation,c,_,tail⟩ := run_bind_ok ran
  cases allocation <;> first | (cases tail; done) | skip
  obtain ⟨copied,mid,_,one⟩ := run_bind_ok tail
  cases copied <;> first | (cases one; done) | skip
  dsimp only at one
  split at one <;> first | (cases one; done) | skip
  rename_i vec ok
  split at one <;> first | (cases one; done) | skip
  cases one
  exact boundedImport ok

private structure Writer (tid : Tid) (k : KernelData) : Prop where
  caller : ∃ t entry proc pt, k.current = some tid ∧ k.task? tid = some t ∧ t.phase = .syscall entry ∧
    k.process? t.process = some proc ∧ t.process ≠ .namespaceInit ∧ k.task? pid1 = some pt ∧ pt.process = .namespaceInit

private theorem Writer.grow {tid k} (old : Writer tid k) {g} (growth : KernelFrame.Grows k g) : Writer tid g := by
  obtain ⟨t,entry,p,pt,sel,row,ph,grp,off,peer,init⟩ := old.caller
  rw [CopyGrowth.kernel_after_growth growth]
  exact ⟨t,entry,p,pt,sel,row,ph,grp,off,peer,init⟩

private abbrev ClosedFirst := privconst% ProvableZdr.Gate.Proof.Machine.Extra.ReplySafeWrite
  ProvableZdr.Gate.Proof.Extra.KernelStop.ReplyCases.closedFirst

private theorem writePassWait {tid c last f opened id bs n}
    (writer : Writer tid c.kernel) (bound : n ≤ Files.maxRwCount)
    (ran : (Pass f opened id bs n 0 true).run c = .ok (.exits,last)) : NoRetainedWait tid last.kernel := by
  cases reader : c.kernel.pipeHasReader id with
  | true =>
    have packet := (privconst% ProvableZdr.Gate.Proof.Machine.Extra.ReplySafeWrite
      ProvableZdr.Gate.Proof.Extra.KernelStop.ReplyCases.pipeReaderPass) bound reader ran
    cases packet.1
  | false =>
    obtain ⟨t,entry,p,pt,sel,row,phase,group,child,peer,init⟩ := writer.caller
    unfold Pass at ran
    rw [Contracts.Reply.pipe_write_pass_def] at ran
    obtain ⟨q,m,lookup,more⟩ := Contracts.Attempt.run_bind_ok ran
    obtain ⟨rfl,_⟩ := Quiet.Handlers.Good.pipeOf_run lookup
    have body := Transfers.run_get_bind more
    have on : m.kernel.currentTask? = some t := by simp [KernelData.currentTask?,sel,row]
    have cur : getCurrent.run m = .ok (tid,m) := by simp [getCurrent,StateT.run_bind,sel]; rfl
    have get : getCurrentTask.run m = .ok (t,m) := by simp [getCurrentTask,StateT.run_bind,on]; rfl
    simp only [reader,Bool.not_false,ite_true,StateT.run_bind,cur,Contracts.Wire.ok_bind,get] at body
    change (((Tkill.send tid t Signal.SIGPIPE Signal.SI_USER).run m).bind _) = _ at body
    cases signal : (Tkill.send tid t Signal.SIGPIPE Signal.SI_USER).run m with
    | error why => rw [signal] at body; cases body
    | ok pair =>
      obtain ⟨sent,mid⟩ := pair
      rw [signal] at body
      have tail : (ClosedFirst id sent).run mid = .ok (.exits,last) := body
      unfold Tkill.send at signal
      obtain ⟨delivery,prepared,prep,rest⟩ := Contracts.Attempt.run_bind_ok signal
      have same := io_prepare_kernel (Or.inl rfl) tid t Signal.SI_USER m prepared delivery prep
      cases delivery with
      | dropped ret => cases rest; cases tail
      | queued info =>
        obtain ⟨_,_,queued,done_⟩ := Contracts.Attempt.run_bind_ok rest
        cases queued; cases done_; cases tail
      | fatal =>
        have got : getCurrentTask.run prepared = .ok (t,prepared) := by
          simp [getCurrentTask,StateT.run_bind,show prepared.kernel.currentTask? = some t from same ▸ on]; rfl
        rw [StateT.run_bind,got,Contracts.Wire.ok_bind] at rest
        let status := ExitStatus.killed Signal.SIGPIPE false
        let killed := VM.startGroupExitMembers prepared.kernel t.process p status (prepared.kernel.threadsInOrder t.process)
        have kill : (SendSignal.killCaller t.process Signal.SIGPIPE).run prepared = .ok (.exits,{prepared with kernel := killed}) :=
          fatal_run_with_peer (ctx := prepared) status (same ▸ group)
            (Procs.fatal_has_peer (show prepared.kernel.task? pid1 = some pt from same ▸ peer) init child)
            (by simp [ProcessId.requireNotGlobalInit,child])
        cases rest.symm.trans kill
        cases tail
        intro b work hit ph
        have raw : killed.task? tid = some b := hit
        apply waitAtGroupEntry (show prepared.kernel.task? tid = some t from same ▸ row)
          (by simp [Task.exitWork,phase]) (syscallHeldWaitNone phase)
        change (killed.task? tid).bind Task.exitWork = some work
        simp [raw,Task.exitWork,ph]

private theorem scalarWriteWait {tid} {ctx last : Context} (args : Files.Write.Arguments)
    (writer : Writer tid ctx.kernel) (nf : PipeFd args.descriptor.toNat ctx.kernel)
    (ran : (Files.Write.execute args).run ctx = .ok (.exits,last)) : NoRetainedWait tid last.kernel := by
  unfold Files.Write.execute at ran
  have tail := Transfers.run_get_bind ran
  dsimp only at tail
  obtain ⟨table, c1, tableRun, tail⟩ := Contracts.Attempt.run_bind_ok tail
  obtain ⟨tableSame, found⟩ := Transfers.run_getFileTable tableRun
  subst c1
  obtain ⟨space, c2, spaceRun, tail⟩ := Contracts.Attempt.run_bind_ok tail
  obtain ⟨d, c3, fdRun, tail⟩ := Contracts.Attempt.run_bind_ok tail
  have kernel := (ProvableZdr.Gate.Proof.Walk.Reads.descriptor _ _ _ fdRun).trans
    (ProvableZdr.Gate.Proof.Walk.Reads.space spaceRun)
  cases d with
  | none => cases tail
  | some d =>
    dsimp only at tail
    have fdEq := Transfers.run_descriptorContext fdRun
    obtain ⟨id, pipe⟩ := nf table d.entry d.openFile found (fdEq ▸ d.descriptorPresent) d.openFilePresent
    obtain ⟨choice, c4, checked, tail⟩ := Contracts.Attempt.run_bind_ok tail
    have k4 : c4.kernel = ctx.kernel := (Transfers.checkedWrite _ _ _ _ checked).trans kernel
    cases choice with
    | error err => cases tail
    | ok access =>
      change (Files.FileOperations.write d space args.buffer args.count access).run c4 =
        .ok (.exits, last) at tail
      unfold Files.FileOperations.write at tail
      split at tail <;> try (rename_i kind; rw [pipe] at kind; contradiction)
      unfold Pipe.write at tail
      dsimp only at tail
      split at tail
      · cases tail
      · exact writePassWait (k4 ▸ writer) (Nat.min_le_right _ _) tail

private theorem vectorWriteWait {tid} {ctx last : Context} (args : Files.Writev.Arguments)
    (writer : Writer tid ctx.kernel) (nf : PipeFd args.descriptor.toNat ctx.kernel)
    (ran : (Files.Writev.execute args).run ctx = .ok (.exits,last)) : NoRetainedWait tid last.kernel := by
  have packet := writev_pipe_body_with
    (fun k out u => Writer tid k → out = .exits → NoRetainedWait tid u)
    (fun _ _ _ eq => by cases eq) (fun f opened id addr count {c final out} action start died => by
      subst out
      unfold Pipe.vector at action
      obtain ⟨imported,mid,got,tail⟩ := run_bind_ok action
      have same := ProvableZdr.Gate.Proof.Walk.Reads.importIovecs _ _ got
      cases imported with
      | empty => cases tail
      | failed err => cases tail
      | imported iter => exact writePassWait (same ▸ start) (importBound got) tail) args nf ran
  exact packet writer rfl

theorem transferExitWait : TransferExitWait := by
  intro h s w tid pipe answers r t work inv src input call member ran out hit ph
  have mi := src.machine
  obtain ⟨sel,row,pending⟩ := pendingSyscall_lookup call
  obtain ⟨_,facts⟩ := mi.procs
  obtain ⟨p,group⟩ := Procs.row_process facts.tasks row
  obtain ⟨pt,peer,init,_⟩ := mi.pid1.pid1Process.task
  have other : call.task.process ≠ .namespaceInit := by
    rw [facts.leaders tid _ row]
    exact fun eq => input.image.1 (congrArg ProcessId.leaderTid eq)
  have writer : Writer tid s.external := ⟨_,_,_,_,sel,row,pending,group,other,peer,init⟩
  let raw := Engine.syscallArguments call.entry.context
  have dispatch {n : BitVec 64} {body : SysM Outcome} {handler : RawArguments → SysM Outcome}
      (number : Engine.syscallNumber call.entry.context = n)
      (route : catalog.lookup n = some handler) (applyBody : handler raw = growingStacks body)
      (targets : PipeFd (raw.arg1.setWidth 32).toNat s.external)
      (pass : ∀ {c last : Context}, Writer tid c.kernel → PipeFd (raw.arg1.setWidth 32).toNat c.kernel →
        body.run c = .ok (.exits,last) → NoRetainedWait tid last.kernel) : work.wait = none := by
    obtain ⟨mid,ok,_,tasks,_⟩ := Cleanup.OpenEvents.dispatch_outcome_release route (number ▸ ran)
    change (handler raw).run _ = _ at ok
    rw [applyBody,out] at ok
    have kept : NoRetainedWait tid mid.kernel := by
      have walk := KernelFrame.stack_retries (Q := fun o k => o = .exits → NoRetainedWait tid k)
        (fun {c last value} grown success eq => by
          subst value
          have target := grown.induct_state (A := PipeFd (raw.arg1.setWidth 32).toNat) targets
            (fun _ id a n r _ old => old.grow id a n r.permissions r.kind)
          exact pass (writer.grow grown) target success) ok
      exact walk rfl
    exact kept _ _ (by simpa only [KernelData.task?,← tasks] using hit) ph
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with n|n|n|n
  · exact readWait mi input call (.inl n) ran t work hit ph
  · exact dispatch (BitVec.eq_of_toNat_eq (y := 1#64) n) rfl rfl
      (engine_pipe_fd mi input.image.1 input.image.2 call (.inl n)) (fun wr fd => scalarWriteWait (.decode raw) wr fd)
  · exact readWait mi input call (.inr n) ran t work hit ph
  · exact dispatch (BitVec.eq_of_toNat_eq (y := 20#64) n) rfl rfl
      (engine_pipe_fd mi input.image.1 input.image.2 call (.inr n)) (fun wr fd => vectorWriteWait (.decode raw) wr fd)

theorem recordedExitIngress (safe : Llama2c.PrefixConfined engineElf) : RecordedExitIngress :=
  recordedExitIngressOfStep (recordedResourceStepOfReply safe (pendingReplyOfTransferExitWait transferExitWait))

theorem engineReleaseFiles (safe : Llama2c.PrefixConfined engineElf) : EngineReleaseFilesSrc :=
  engineReleaseFilesOfIngress (recordedExitIngress safe)

end ProvableZdr.Gate.Proof.Extra.EngineReplay.Src
