import ProvableZdr.Gate.Proof.Machine.Extra.ChildTrackExit

namespace ProvableZdr.Gate.Proof.Extra.ChildTrack
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs Syscalls CallSetup

/-- The exit stage keeps the same physical child domain. The engine's
completion check requires any surviving task to have exit work even when
the release stage has already removed its address space and descriptors. -/
theorem exitStage_target {s u : KernelState} {tid task work answers es} (mi : MachineInv s)
    (other : tid ≠ pid1) (current : s.external.current = some tid) (found : s.external.task? tid = some task)
    (phase : task.phase = .exiting work) (step : Engine.step P s (.reply answers) = .next u es) :
    ProcessDomain u.external (some tid) ∧
      (u.external.task? tid = none ∨ ∃ t next, u.external.task? tid = some t ∧ t.phase = .exiting next) := by
  obtain ⟨child,facts⟩ := mi.procs
  have id := (facts.domain.task tid (Std.TreeMap.mem_iff_isSome_getElem?.mpr
    (Option.isSome_of_eq_some found))).resolve_left other
  have noCall : s.external.pendingSyscall? tid = none := by
    cases pending : s.external.pendingSyscall? tid with
    | none => rfl
    | some call =>
      obtain ⟨_,hit,issued⟩ := pendingSyscall_lookup call
      cases Option.some.inj (found.symm.trans hit)
      cases phase.symm.trans issued
  simp only [Engine.step,current,Option.isNone_some,Bool.false_and,Bool.false_eq_true,ite_false,
    noCall,found,Option.map_some,phase] at step
  cases raw : Syscalls.runOutcome s.external answers (advanceExit work) (Engine.cpuInfo P) with
  | error err => rw [raw] at step; cases err <;> contradiction
  | ok r =>
    rw [raw] at step
    obtain ⟨last,ran,kernel⟩ := ProvableZdr.Gate.Proof.Walk.runOutcome_ok raw
    let Closed := fun k : KernelData => Procs.ExitGroupCall.Active child k ∧ k.current = some tid ∧ k.task? tid = some task
    have result : r.outcome = .exits ∧ Procs.Facts {last.kernel with current := none} child := by
      apply ProvableZdr.Gate.Proof.Walk.retry_exit (P := Closed)
        (Q := fun v k => v = .exits ∧ Procs.Facts {k with current := none} child) _ _ (ctx := _) _ ran
      · intro k addr a b perm kind old
        refine ⟨old.1.grow ..,?_⟩
        unfold StackGrowth.grow
        split <;> exact old.2
      · intro ctx last v old body
        have preserved := (old.1.stage old.2.1 old.2.2 phase other body).facts
        refine ⟨?_,preserved⟩
        cases stage : work.stage with
        | cleanup => exact (Procs.exit_cleanup_body old.1.handler.facts old.2.1 old.2.2 stage body).1
        | release => exact (Procs.exit_release_body old.1.handler old.1.sockets old.2.1 old.2.2 phase stage body).1
        | notify => exact (Procs.exit_notify_body old.1.handler.facts old.1.init old.1.quiet old.1.handler.ready.actions
            old.1.handler.empty other old.2.1 old.2.2 stage body).1
      · exact ⟨.of_machine mi facts,current,found⟩
    obtain ⟨same,_,off⟩ := completeSyscall_exits result.1 step
    refine ⟨?_,exiting_target result.1 step⟩
    have eq : {last.kernel with current := none} = u.external := by rw [←off,same,kernel]
    exact eq ▸ id ▸ result.2.domain

/-- Every exit stage preserves the pre-exec user setup, including release
before notification, when neither an inode lookup nor a resume is available. -/
theorem childSetup_exit_stage {s u : KernelState} {tid task work answers es} (mi : MachineInv s)
    (other : tid ≠ pid1) (current : s.external.current = some tid) (found : s.external.task? tid = some task)
    (phase : task.phase = .exiting work) (step : Engine.step P s (.reply answers) = .next u es) :
    ChildSetup u := by
  obtain ⟨domain,endState⟩ := exitStage_target mi other current found phase step
  exact childSetup_of_exit domain endState

/-- Cleanup, release and notification preserve the actual recorded cause
of exit until the task disappears. -/
theorem record_exit_stage {h s u es tid task work answers ph} (mi : MachineInv s)
    (other : tid ≠ pid1) (cause : ExitPhase ph) (record : RecordedPhase h s tid ph)
    (current : s.external.current = some tid) (found : s.external.task? tid = some task) (phase : task.phase = .exiting work)
    (step : Engine.step P s (.reply answers) = .next u es) :
    RecordedPhase (h ++ [⟨s,.reply answers,u,es⟩]) u tid (afterExit u tid ph) := by
  apply record.exitReply cause other current step _ (exitStage_target mi other current found phase step).2
  cases ph <;> first | rfl | exact cause.elim

end ProvableZdr.Gate.Proof.Extra.ChildTrack
