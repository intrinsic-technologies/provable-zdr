import ProvableZdr.Gate.Proof.Machine.Extra.ChildReporterKernelReply
import ProvableZdr.Gate.Proof.Machine.Extra.ChildReporterPrefix
import ProvableZdr.Gate.Proof.Sub.ChildSetup.MarkerResources
import ProvableZdr.Gate.Proof.Sub.ChildSetup.ReporterWriteSource

namespace ProvableZdr.Gate.Proof.Sub.ChildSetup
open Spec Spec.Gate LinuxUser LinuxUserProofs Extra ChildTrack

theorem marker_call_resources {s : KernelState} {tid p answers r} (mi : MachineInv s) (other : tid ≠ pid1)
    (gate : childExecutable s tid ≠ some 4) (call : KernelData.PendingSyscall s.external tid)
    (pkt : MarkerWriteEntry s tid p call.entry)
    (ran : Syscalls.execute s.external 1 (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r)
    (alive : r.outcome ≠ .exits) : MarkerResources s.external r.kernel := by
  obtain ⟨table, d, files, fd, file⟩ := (privconst% ProvableZdr.Gate.Proof.Machine.Extra.ChildReporterKernelReply
    ProvableZdr.Gate.Proof.Extra.ChildTrack.marker_descriptor) mi other call gate pkt
  have target : KernelStop.IoFrames.PipeFd ((Engine.syscallArguments call.entry.context).arg1.setWidth 32).toNat s.external := by
    intro tab desc ofd tabled slot opened
    cases Option.some.inj (files.symm.trans tabled)
    rw [fd] at slot
    cases Option.some.inj (d.descriptorPresent.symm.trans slot)
    cases Option.some.inj (d.openFilePresent.symm.trans opened)
    exact ⟨p.status, file ▸ rfl⟩
  exact marker_resources target mi.pid1.noKvm ran alive

/-- The blocked write retains its source entry, exact one-byte wait and physical
bytes through the rseq refresh and deschedule. -/
theorem marker_block {s u : KernelState} {tid p answers r es} (mi : MachineInv s) (other : tid ≠ pid1)
    (gate : childExecutable s tid ≠ some 4) (call : KernelData.PendingSyscall s.external tid)
    (pending : s.external.pendingSyscall? tid = some call) (number : Engine.syscallNumber call.entry.context = 1)
    (pkt : MarkerWriteEntry s tid p call.entry) (small : p.statusFd < 2^32)
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r)
    (blocked : r.outcome = .blocked) (done_ : Engine.completeSyscall P s tid r = .next u es) :
    MarkerResources s.external u.external ∧ ∃ id t, descriptorId s tid p.statusFd = some id ∧ u.external.task? tid = some t ∧
      t.phase = .blocked call.entry (.pipeWrite id (Engine.syscallArguments call.entry.context).arg2 1 0) ∧
      taskResume? u tid = taskResume? s tid ∧ (∀ addr, taskByte u tid addr = taskByte s tid addr) := by
  have ready := Files.DeliveryReady.of_process mi.pid1.pid1Process mi.defaultActions
  have listed : (Engine.syscallNumber call.entry.context).toNat ∈ closedReplyNumbers := by rw [number]; decide
  obtain ⟨handled, _⟩ := Handlers.closed ready mi.sockets (KernelFrame.callerTargets mi call)
    (KernelFrame.ioctlSite mi call) listed ran
  have rows := handled.replied
  obtain ⟨id,slot,owner,task,entry,cur,found,wait⟩ :=
    pkt.block_reason call.selected small (number ▸ ran) blocked
  have empty := Std.TreeMap.contains_of_isEmpty (a := tid) (rows.files.execs mi.childCalls.gate.noExec)
  have finish : r.kernel.current = some tid ∧
      u = {s with external := {Rseq.scheduleRefreshFor r.kernel tid with current := none}} := by
    simp only [Engine.completeSyscall, blocked, Rseq.guardTransition, empty, Bool.false_and,
      Bool.false_eq_true, ite_false] at done_
    split at done_ <;> try contradiction
    split at done_ <;> try contradiction
    split at done_ <;> try contradiction
    cases done_
    exact ⟨by simpa [bne_iff_ne] using (by assumption : ¬ (r.kernel.current != some tid) = true), rfl⟩
  cases Option.some.inj (finish.1.symm.trans cur)
  obtain ⟨_,source,issued⟩ := pendingSyscall_lookup call
  obtain ⟨prior,was,space,_,_,waits,_⟩ := rows.tasks tid task found
  cases Option.some.inj (source.symm.trans was)
  obtain rfl : call.entry = entry := by
    rcases waits entry (.inl ⟨_,wait⟩) with old | ⟨was,_⟩
    · rcases old with ⟨_,bad⟩ | ⟨_,bad⟩ <;> rw [issued] at bad <;> contradiction
    · exact Task.Phase.syscall.inj (issued.symm.trans was)
  have visible : u.external.task? tid = some (Rseq.scheduleRefresh task) := by
    rw [finish.2]
    change (Rseq.scheduleRefreshFor r.kernel tid).task? tid = _
    simp [Rseq.scheduleRefreshFor, task?_modifyTask, found]
  have stored := KernelFrame.handler_storage_all mi call pending ran done_
  obtain ⟨spaces,back⟩ := (privconst% ProvableZdr.Gate.Proof.Machine.Extra.ChildReporterKernelReply
    ProvableZdr.Gate.Proof.Extra.ChildTrack.MarkerStorage.marker_write_storage) mi other call gate pkt (number ▸ ran)
  have kept := marker_call_resources mi other gate call pkt (number ▸ ran) (by rw [blocked]; decide)
  refine ⟨finish.2 ▸ kept.park tid,id,_,slot,visible,wait,?_,?_⟩
  · simp [taskResume?, visible, source, issued, show (Rseq.scheduleRefresh task).phase = _ from wait]
  · intro addr
    simp only [taskByte,visible,source,Option.bind_eq_bind,Option.bind_some,
      show (Rseq.scheduleRefresh task).space = call.task.space from space,
      KernelData.space?,stored.spaces,spaces,stored.backing,back]

/-- Read the physical marker and its descriptor bound at the actual fork cut
before advancing the surviving reporter on its own reply. -/
theorem child_marker_reply_of_packet {h s w u tid answers es} (inv : Invariant installed h s w)
    (src : SourceFacts h s) (other : tid ≠ pid1) (gate : childExecutable s tid ≠ some 4)
    (call : KernelData.PendingSyscall s.external tid) (nr : Engine.syscallNumber call.entry.context = 1)
    (step : Engine.step P s (.reply answers) = .next u es)
    (advance : ∀ p j, Holds rules tid p (.reporter j) s → MarkerWriteEntry s tid p call.entry → p.statusFd < 2^32 →
      ∃ ph, Changes tid (.reporter j) ⟨s,.reply answers,u,es⟩ ph ∧ Holds rules tid p ph u) :
    ChildTrack rules (h ++ [⟨s,.reply answers,u,es⟩]) u := by
  apply extend (e := ⟨s,.reply answers,u,es⟩) src.extra.childTrack step
    (headerNoChild_step_of_run inv src.machine src.prefixMachine src.extra.transfers src.extra.childTrack.1
      (fun _ impossible => nomatch impossible) step)
  · intro _ _ _ _ seen
    obtain ⟨actual,_,_,_,_⟩ := Contracts.Attempt.call_reply (e := ⟨s,.reply answers,u,es⟩) rfl seen
    exact (other (Option.some.inj (call.selected.symm.trans actual.selected))).elim
  · intro t pre f tail p ph cut birth live walk index _
    obtain rfl := Option.some.inj (index.symm.trans
      (TaskBound.of_domain inv.endpoint.refined.lifetime.domain _ _ other (Option.get_mem call.present)))
    obtain ⟨_,found,issued⟩ := pendingSyscall_lookup call
    have saved := (privconst% ProvableZdr.Gate.Proof.Machine.ExtraDefs ProvableZdr.Gate.Proof.Extra.resume_of_pending) call
    have off := return_ne_dup (src.machine.childCalls.gate.pending _ other call gate) (by rw [nr]; decide)
    obtain ⟨j,rfl⟩ := reporter_of_saved (n := 1) walk.last saved off nr (by decide) (by decide) gate
    rcases reporterState_of_walk inv src other cut birth live walk with away | state
    · rcases away _ found with engine | ⟨_,gone⟩
      · exact (gate engine).elim
      · cases issued.symm.trans gone
    have pkt := markerWriteEntry walk.last state.2.1.2 saved nr
    obtain ⟨⟨_,before⟩,origin⟩ := (privconst% ProvableZdr.Gate.Proof.Sub.ChildExecPath.Archive
      ProvableZdr.Gate.Proof.Sub.ChildExecPath.source_at_cut) inv src cut
    have small := (birth.statusFd_bounds before origin.machine (CallSetup.last_segment (cut ▸ inv.reached)).1).2
    exact advance p j walk.last pkt (by omega)

/-- If the status write blocks, the same fork stays in the reporter at its
original entry with all three channels and its saved return word. -/
theorem child_marker_block {h s w u tid answers es r} (inv : Invariant installed h s w)
    (src : SourceFacts h s) (other : tid ≠ pid1) (gate : childExecutable s tid ≠ some 4)
    (call : KernelData.PendingSyscall s.external tid) (pending : s.external.pendingSyscall? tid = some call)
    (nr : Engine.syscallNumber call.entry.context = 1)
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r)
    (blocked : r.outcome = .blocked) (done_ : Engine.completeSyscall P s tid r = .next u es)
    (step : Engine.step P s (.reply answers) = .next u es) : ChildTrack rules (h ++ [⟨s,.reply answers,u,es⟩]) u := by
  apply child_marker_reply_of_packet inv src other gate call nr step
  intro p j held pkt small
  have saved := (privconst% ProvableZdr.Gate.Proof.Machine.ExtraDefs ProvableZdr.Gate.Proof.Extra.resume_of_pending) call
  obtain ⟨rows,id,t,slot,found,phase,same,bytes⟩ :=
    marker_block src.machine other gate call pending nr pkt small ran blocked done_
  obtain ⟨«slots»,res⟩ := rows.setup (held.2.1 _ saved).1 (SetupChannels.of_row held.2.1 saved)
  refine ⟨.reporter j,rfl,reporter_of_park held same bytes ?_ res⟩
  intro task e w hit wait
  cases Option.some.inj (found.symm.trans hit)
  obtain ⟨rfl,rfl⟩ := Task.Phase.blocked.inj (phase.symm.trans wait)
  exact .inr ⟨pkt.rip,nr,id,(«slots» _).trans slot,rfl⟩


end ProvableZdr.Gate.Proof.Sub.ChildSetup
