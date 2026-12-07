import ProvableZdr.Gate.Census.IdleScrub
import ProvableZdr.Gate.Proof.Machine.Extra.KernelStop
import ProvableZdr.Gate.Proof.AttestSiteRows

namespace ProvableZdr.Gate.Proof.Extra.KernelStop
open Spec Spec.Gate LinuxUser LinuxUserProofs Census

/-- A fatal exit in the root PID namespace preserves the init task phase and
dispositions. Init itself cannot pass the global-init exit check. -/
theorem fatal_parent_rows {ctx last : Syscalls.Context} {pid status out}
    (ready : Files.DeliveryReady ctx.kernel) (act : (Syscalls.Exit.fatal pid status).run ctx = .ok (out,last)) :
    Pid1PhaseKeptExact ctx.kernel last.kernel ∧ ScheduleRows.Kept ctx.kernel last.kernel := by
  obtain ⟨init,hit,group⟩ := Option.map_eq_some_iff.mp ready.init
  by_cases same : pid = .namespaceInit
  · rw [same] at act
    unfold Syscalls.Exit.fatal at act
    simp only [StateT.run_bind,StateT.run_get,pure_bind,Files.check_init_exit_eq,ready.root] at act
    contradiction
  have ok : pid.requireNotGlobalInit ctx.kernel.hostFacts.nestedPidNamespace = .ok () := by
    simp [ProcessId.requireNotGlobalInit,same]
  cases hp : ctx.kernel.process? pid with
  | none =>
    unfold Syscalls.Exit.fatal at act
    simp only [StateT.run_bind,StateT.run_get,pure_bind,Files.check_init_exit_eq,ok,Syscalls.liftRequire,
      StateT.run_pure,Files.commit_group_eq,hp] at act
    contradiction
  | some proc =>
    have peer := ChildKept.fewer_threads hit (fun eq => same (eq.symm.trans group))
    have kept := phaseExact_fatal_with_peer ⟨init,hit,group⟩ same act
    have rows := ScheduleRows.group_exit ctx.kernel pid proc status (ctx.kernel.threadsInOrder pid)
    rw [fatal_run_with_peer _ hp (Nat.ne_of_lt peer) ok] at act
    cases act
    exact ⟨kept,rows⟩

/-- Running a different task leaves PID 1's phase unchanged, including during fault repair
and a synchronous fatal trap in the running task. -/
theorem run_peer_phase {s u : KernelState} {i es} (mi : MachineInv s) (off : s.external.current ≠ some pid1)
    (step : Engine.step P s (.run i) = .next u es) :
    (u.external.task? pid1).map Task.phase = (s.external.task? pid1).map Task.phase := by
  let platform := ProvableZdr.Gate.FrameProofs.generatedPlatformFrame
  let R (k v : KernelData) := k.current ≠ some pid1 → Pid1PhaseKeptExact k v
  obtain plain | ⟨tid,actor,mid,trap,ref,sel,_,ran,_,walk,edge⟩ :=
    Files.run_relation_or_trapped R
      (fun i t run nc => (privconst% ProvableZdr.Gate.Census.IdleScrub
        ProvableZdr.Gate.Proof.Census.attempt_other_phaseExact) platform
          (fun eq => nc (t.selected.trans (congrArg some eq))) i t run nc)
      (fun t _ part nc => phaseExact_trans (part nc) (phaseExact_setTask_other _ _ _
        (fun eq => (part nc).2.2 nc (t.selected.trans (congrArg some eq))))) step
  · exact (plain off).1
  obtain ⟨root,groups,threads⟩ := Files.attempt_processes platform i actor (.inr (.inr ⟨trap,ran⟩))
  obtain ⟨_,facts⟩ := mi.procs
  have peer : ref.task.process ≠ .namespaceInit := by
    have same := threads tid
    rw [show mid.external.task? tid = some ref.task from Option.get_mem ref.present,
      show s.external.task? tid = some actor.task from Option.get_mem actor.present] at same
    have procs := Option.some.inj same
    intro init
    have id := (facts.leaders _ _ (Option.get_mem actor.present)).symm.trans (procs.symm.trans init)
    exact off (sel.trans (congrArg some (congrArg ProcessId.leaderTid id)))
  unfold Engine.trapped at edge
  dsimp only [Id.run,bind,pure] at edge
  split at edge <;> try contradiction
  rename_i proc present
  split at edge <;> try contradiction
  split at edge <;> try contradiction
  rename_i sig _
  have before : s.external.process? ref.task.process = some proc := by
    simpa only [KernelData.process?,groups] using present
  have forced : Engine.forcedHandler proc ref.task sig = none := by
    rcases mi.defaultActions _ _ before sig with d | d <;> simp [Engine.forcedHandler,d]
  rw [forced] at edge
  obtain ⟨task,row,identity,_,_⟩ := mi.pid1.pid1Process.task
  have atInit := threads pid1
  rw [row,Option.map_some,identity] at atInit
  exact (phaseExact_fatal_delivery (root.trans mi.pid1.pid1Process.rootNamespace)
    (Option.map_eq_some_iff.mp atInit) peer edge).1.trans (walk off).1

end ProvableZdr.Gate.Proof.Extra.KernelStop
