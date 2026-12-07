import ProvableZdr.Gate.Proof.Sub.SealSite.ChildWritePages
import ProvableZdr.Gate.Proof.Sub.SealSite.ChildReporterTrace
import ProvableZdr.Gate.Proof.Machine.Extra.ChildReporterKernelReply

namespace ProvableZdr.Gate.Proof.Sub.SealSite.ChildGate
open Spec Spec.Gate LinuxUser LinuxUserProofs Extra Extra.ChildTrack Sub.ChildExecPath KernelFrame CallSetup ReporterStep

private theorem blockedOrdinary {s u : KernelState} {tid r es} (mi : MachineInv s)
    (rows : ChildReplied s.external r.kernel) (blocked : r.outcome = .blocked)
    (done_ : Engine.completeSyscall P s tid r = .next u es) : OrdinaryRestart u tid := by
  have empty := Std.TreeMap.contains_of_isEmpty (a := tid) (rows.files.execs mi.childCalls.gate.noExec)
  have shape : ∃ t e reason, r.kernel.task? tid = some t ∧ t.phase = .blocked e reason ∧
      u = {s with external := {Rseq.scheduleRefreshFor r.kernel tid with current := none}} := by
    simp only [Engine.completeSyscall,blocked,Rseq.guardTransition,empty,Bool.false_and,Bool.false_eq_true,ite_false] at done_
    split at done_ <;> try contradiction
    split at done_ <;> try contradiction
    split at done_ <;> try contradiction
    cases done_
    exact ⟨_,_,_,by assumption,rfl,rfl⟩
  obtain ⟨t,e,wait,found,phase,rfl⟩ := shape
  intro b en row intr
  change (Rseq.scheduleRefreshFor r.kernel tid).task? tid = some b at row
  simp only [Rseq.scheduleRefreshFor,task?_modifyTask,ite_true,found,Option.map_some,Option.some.injEq] at row
  subst b
  cases phase.symm.trans intr

private theorem returnedOrdinary {s u : KernelState} {tid r val es}
    (ready : Files.DeliveryReady r.kernel) (clean : ∀ t, r.kernel.task? tid = some t → t.rseq = none)
    (out : r.outcome = .returns val) (done_ : Engine.completeSyscall P s tid r = .next u es) :
    OrdinaryRestart u tid := by
  obtain ⟨caller,delivery⟩ := returning_delivery out done_
  obtain ⟨_,found,_⟩ := pendingSyscall_lookup caller
  let resumed := Engine.resumeSyscall {s with external := r.kernel} caller (Engine.returnFromSyscall caller.entry val)
  let t := {caller.task with phase := Task.Phase.user}
  have row : resumed.external.task? tid = some t := by simp [resumed,t,Engine.resumeSyscall,task?_setTask]
  have safe : Files.DeliveryReady resumed.external := (privconst% ProvableZdr.Gate.Proof.Machine.Extra.Schedule
    ProvableZdr.Gate.Proof.Extra.KernelStop.ready_set) ready found rfl
  have free : ∀ q, resumed.external.task? tid = some q → q.rseq = none := by
    intro q hit
    cases Option.some.inj (row.symm.trans hit)
    exact clean caller.task found
  have phases := (PhaseFrame.delivery safe free delivery).1
  intro b e hit ph
  obtain ⟨prev,was,prior⟩ := phases tid b hit (by simp [Task.exitWork,ph])
  cases Option.some.inj (row.symm.trans was)
  cases prior.symm.trans ph

/-- A marker, pause or exit reply either leaves the reporter loop or retains its
private mappings and an ordinary continuation for the same child. -/
theorem reporterReply {h s w u tid p j n a es} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (other : tid ≠ pid1) (call : KernelData.PendingSyscall s.external tid) (gate : childExecutable s tid ≠ some 4)
    (held : Holds rules tid p (.reporter j) s) (next : Holds rules tid p (.reporter n) u)
    (old : ReporterState s tid p) (step : Engine.step P s (.reply a) = .next u es) : Outside u tid ∨ ReporterState u tid p := by
  rcases reporter_own_reply inv src other call gate held next (savedFrame_iff.mpr old.2.1) step with out | kept
  · exact .inl out
  have frame := savedFrame_iff.mp kept
  obtain ⟨cur,hit,phase⟩ := pendingSyscall_lookup call
  obtain ⟨actual,pending,_,_⟩ := pendingSyscall?_of cur hit phase
  have sites := (privconst% ProvableZdr.Gate.Proof.Machine.Extra.ChildReporterKernelReply
    ProvableZdr.Gate.Proof.Extra.ChildTrack.reporter_number) held actual
  rcases sites with write | pause | group
  case inr.inr =>
    exact .inl ((privconst% ProvableZdr.Gate.Proof.Machine.Extra.ChildReporterKernelReply
      ProvableZdr.Gate.Proof.Extra.ChildTrack.outside_of_exit) (exitGroup_target src.machine other pending group step).2)
  all_goals
    have allow : Engine.seccompVerdict s.external actual = .allow := by
      simp [Engine.seccompVerdict,src.machine.seccomp tid actual.task (Option.get_mem actual.present)]
    simp only [Engine.step,cur,Option.isNone_some,Bool.false_and,Bool.false_eq_true,ite_false,pending,Engine.replySyscall,allow] at step
    cases ran : Syscalls.execute s.external (Engine.syscallNumber actual.entry.context)
        (Engine.syscallArguments actual.entry.context) a (Engine.cpuInfo P) with
    | error stop => rw [ran] at step; cases stop <;> contradiction
    | ok r =>
      rw [ran] at step
      have classify : (Engine.syscallNumber actual.entry.context).toNat ∈ closedReplyNumbers := by first | rw [write]; decide | rw [pause]; decide
      have ready := Files.DeliveryReady.of_process src.machine.pid1.pid1Process src.machine.defaultActions
      obtain ⟨handled,quiet⟩ := Handlers.closed ready src.machine.sockets (KernelFrame.callerTargets src.machine actual)
        (KernelFrame.ioctlSite src.machine actual) classify ran
      have raw : PageStep s.external r.kernel ∧ r.kernel.spaces = s.external.spaces := by
        first
        | have before : taskResume? s tid = some (entryView actual.entry) :=
            (privconst% ProvableZdr.Gate.Proof.Machine.ExtraDefs ProvableZdr.Gate.Proof.Extra.resume_of_pending) actual
          have packet := markerWriteEntry held old.2.1.2 before write
          exact ⟨WritePages.handler src actual other write ran,((privconst% ProvableZdr.Gate.Proof.Machine.Extra.ChildReporterKernelReply
            ProvableZdr.Gate.Proof.Extra.ChildTrack.MarkerStorage.marker_write_storage) src.machine other actual gate packet (write ▸ ran)).1⟩
        | obtain ⟨mem,pg⟩ := SameMemory.handler src.machine actual (by rw [pause]; decide) ran
          exact ⟨pg,mem.spaces⟩
      have stored := KernelFrame.handler_storage_all src.machine actual pending ran step
      have copy := (KernelFrame.completion (handled.ready ready) quiet.1 step).child
      have fs := congrArg KernelData.fileSystem stored.fields
      have pages : PageStep r.kernel u.external := .of_frame (.of_tables stored.spaces fs (by
        intro id t found
        obtain ⟨prior,was,fields⟩ := copy.tasks id t found
        exact ⟨prior,was,fields.1.symm⟩) (Nat.le_of_eq (congrArg BackingStore.nextPage stored.backing).symm))
      have space := old.1.of_spaces ((raw.1.trans pages) src.machine.peerPages.2) (stored.spaces.trans raw.2)
      cases out : r.outcome with
      | returns val => exact .inr ⟨space,frame,returnedOrdinary (handled.ready ready) (handler_unregistered src.machine actual ran tid) out step⟩
      | blocked => exact .inr ⟨space,frame,blockedOrdinary src.machine handled.replied out step⟩
      | exits => exact .inl ((privconst% ProvableZdr.Gate.Proof.Machine.Extra.ChildReporterKernelReply
          ProvableZdr.Gate.Proof.Extra.ChildTrack.outside_of_exit) (exiting_target out step))
      | executes ip sp => exact (quiet.2 ip sp out).elim
      | restores ctx fp => exact (quiet.1 ctx fp out).elim

end ProvableZdr.Gate.Proof.Sub.SealSite.ChildGate
