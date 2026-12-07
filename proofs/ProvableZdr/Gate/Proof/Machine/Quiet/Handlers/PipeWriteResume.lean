import ProvableZdr.Gate.Proof.Machine.Quiet.Handlers.PipeWriteRecorded
import ProvableZdr.Gate.Proof.Machine.Quiet.Handlers.PipeOneWait
import ProvableZdr.Gate.Proof.Sub.KfSigkill.FatalPipeGrowth
import ProvableZdr.Gate.Proof.Machine.Extra.TransferSocketSource

namespace ProvableZdr.Gate.Proof.Quiet.Handlers.PipeWriteQueue
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls
open Sub.IoRetry Sub.KfFields Contracts.Attempt ReadTail

private structure Issued (tid : Tid) (task : Task) (entry : SyscallEntry) (file : OpenFileId)
    (addr : BitVec 64) (id : PipeId) (k : KernelData) : Prop where
  caller : BodySource k tid task entry (.pipeWrite file addr 1 0)
  valid : PipeBuffersValid k
  retained : Retains k file
  target : ∃ op, k.openFiles.openFiles.get? file = some op ∧ op.target = .pipe id

private theorem Issued.grow {k tid task entry file addr id} (source : Issued tid task entry file addr id k)
    (space lo n perm kind) : Issued tid task entry file addr id (StackGrowth.grow k space lo n perm kind) := by
  obtain ⟨c, valid, held, target⟩ := source
  unfold StackGrowth.grow
  split <;> exact ⟨⟨c.found,c.blocked,c.transfer,c.away,⟨c.ready.root,c.ready.init,c.ready.actions⟩,
    ⟨c.free.files,c.free.vms⟩,c.sockets,c.solo,c.childPipe⟩,valid,held,target⟩

private theorem attempt {c last : Context} {tid task entry file addr id value}
    (bodies : BodyFrames) (source : Issued tid task entry file addr id c.kernel)
    (ran : (withDriverReleaseOnCompletion tid (resumeStep tid)).run c = .ok (value,last)) :
    ObservedFill tid id last.kernel := by
  let src := source.caller
  have waits : ∀ t e w, c.kernel.task? tid = some t → t.phase = .blocked e w → GateWait w := by
    intro t e w found phase
    cases Option.some.inj (src.found.symm.trans found)
    cases (Task.Phase.blocked.inj (src.blocked.symm.trans phase)).2
    trivial
  unfold withDriverReleaseOnCompletion at ran
  have tail := Transfers.run_get_bind ran
  split at tail
  rotate_left
  · cases tail
  obtain ⟨_, mid, run, tail⟩ := Walk.run_bind_ok tail
  obtain ⟨_, _, _, found, phase, _, _, trace⟩ := Resume.resumeStep_trace src.ready src.sockets waits run
  cases Option.some.inj (src.found.symm.trans found)
  obtain ⟨rfl,rfl⟩ := Task.Phase.blocked.inj (src.blocked.symm.trans phase)
  obtain ⟨op, row, target⟩ := source.target
  have filled := trace_fills bodies src source.valid source.retained row target trace
  have tail := Transfers.run_get_bind tail
  split at tail
  · obtain ⟨_, _, sweep, fin⟩ := Walk.run_bind_ok tail
    cases fin
    exact filled.over (Resume.Quiets.driver _ sweep).tasks (SinkDispatch.driver_pipes sweep).1
  · cases tail
    exact filled

private theorem run_fills {k tid task entry file addr id answers r} (bodies : BodyFrames)
    (source : Issued tid task entry file addr id k) (ran : Syscalls.run k answers (Syscalls.resume tid)
      (Engine.cpuInfo P) = .ok r) : ObservedFill tid id r.kernel := by
  obtain ⟨_, last, body, kernel⟩ := Resume.run_value ran
  rw [kernel]
  unfold Syscalls.resume at body
  exact Installs.retry_fields (P := Issued tid task entry file addr id) (Q := ObservedFill tid id)
    (fun _ _ _ _ _ _ now => now.grow ..) (fun now run => attempt bodies now run) source body

private theorem at_wait {h s w tid answers u es c opened id}
    (inv : Invariant installed h s w) (src : SourceFacts h s) (safe : Llama2c.PrefixConfined engineElf)
    (seen : (Edge.mk s (.resume tid answers) u es).call = some c) (nr : c.nr = 1) (n : c.args.arg3 = 1)
    (fileAt : (Edge.mk s (.resume tid answers) u es).callFile c = some opened)
    (pipe : opened.target = .pipe id) :
    ∃ task entry file addr, s.external.task? tid = some task ∧ task.phase = .blocked entry (.pipeWrite file addr 1 0) ∧
      s.external.openFiles.openFiles.get? file = some opened := by
  obtain ⟨who, task, entry, wait, found, blocked, num, args, _⟩ := call_resume (e := ⟨s,_,u,es⟩) rfl seen
  have atFile {f : OpenFileId} (head : wait.references.head? = some f) :
      s.external.openFiles.openFiles.get? f = some opened := by
    simpa only [Edge.callFile,found,Task.heldWait,blocked,head,Option.bind_eq_bind,Option.bind_some] using fileAt
  by_cases init : tid = pid1
  · subst init
    have one : Engine.syscallNumber entry.context = 1 := BitVec.eq_of_toNat_eq (num.symm.trans nr)
    rcases writeWait_of_args (src.extra.stop.pid1WaitArgs found blocked) one with
      ⟨f,b,count,d,rfl⟩ | ⟨it,rfl⟩
    · obtain ⟨rfl,rfl⟩ := parentOne_of_source inv src found blocked one (args ▸ n)
      exact ⟨_,_,_,_,found,blocked,atFile rfl⟩
    · obtain ⟨_, other, sock, _, _, _, row, target, _⟩ := Extra.KernelStop.transfer_socket_source src.extra.stop true found blocked
      cases Option.some.inj ((atFile (f := it.file) rfl).symm.trans row)
      cases target.symm.trans pipe
  · have child : c.tid ≠ pid1 := who ▸ init
    by_cases engine : childExecutable s c.tid = some 4
    · exact (src.extra.replay.noWaiting safe init found (who ▸ engine) entry (.inl ⟨wait,blocked⟩)).elim
    obtain ⟨old,e,f,b,row,phase⟩ := (privconst% ProvableZdr.Gate.Proof.Sub.KfSigkill.FatalPipeGrowth
      ProvableZdr.Gate.Proof.KfSigkill.FatalPipeGrowth.preExec_wait) inv src seen child engine nr
    cases Option.some.inj (found.symm.trans row)
    obtain ⟨rfl,rfl⟩ := Task.Phase.blocked.inj (blocked.symm.trans phase)
    exact ⟨_,_,_,_,found,blocked,atFile rfl⟩

theorem resume_fills (bodies : BodyFrames) (frame : Sub.Pid1OpenSites.Pid1FdsFrame)
    {h s w u tid answers es c opened id} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (safe : Llama2c.PrefixConfined engineElf) (step : Engine.step P s (.resume tid answers) = .next u es)
    (seen : (Edge.mk s (.resume tid answers) u es).call = some c) (nr : c.nr = 1) (n : c.args.arg3 = 1)
    (fileAt : (Edge.mk s (.resume tid answers) u es).callFile c = some opened) (pipe : opened.target = .pipe id)
    (result : c.result = some 1) : pbytes u.external id ≠ [] := by
  obtain ⟨task,entry,file,addr,found,blocked,row⟩ := at_wait inv src safe seen nr n fileAt pipe
  obtain ⟨_,_,_,_,_,_,_,_,obs⟩ := call_resume (e := ⟨s,_,u,es⟩) rfl seen
  have valid := PipeBuffersValid.of_source inv src
  let mi := src.machine
  obtain ⟨_, facts⟩ := mi.procs
  have away : s.external.current ≠ some tid := by
    intro sel
    have ok := facts.tasks
    simp [KernelData.tasksValid,KernelData.currentTask?,sel,found,blocked] at ok
  have ref : Retains s.external file := PipeWaitSlots.pipeWaitRetained_of_source frame safe inv src found blocked
    (.inr (.inr (.inl ⟨_,_,_,_,rfl⟩))) file (by simp [Wait.references])
  have body : BodySource s.external tid task entry (.pipeWrite file addr 1 0) :=
    ⟨found,blocked,.inr (.inr (.inl ⟨_,_,_,_,rfl⟩)),away,Files.DeliveryReady.of_process mi.pid1.pid1Process mi.defaultActions,
      mi.pid1.noKvm,mi.sockets,solo_of_leaders facts.leaders found,fun _ => .inr (.inr (.inl ⟨_,_,_,_,rfl⟩))⟩
  obtain ⟨r, ran, kernel⟩ := Contracts.Sink.resume_run_result step
  rw [pbytes_congr (congrArg KernelData.pipes kernel)]
  exact run_fills bodies ⟨body,valid,ref,opened,row,pipe⟩ ran u (congrArg KernelData.tasks kernel) (obs.symm.trans result)

end ProvableZdr.Gate.Proof.Quiet.Handlers.PipeWriteQueue
