import ProvableZdr.Gate.Proof.Machine.CallPolicyWaitFiles
import ProvableZdr.Gate.Proof.Machine.ChildResume

namespace ProvableZdr.Gate.Proof.CallPolicy
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls LinuxUser.Syscalls.Socket

private abbrev held := (privconst% LinuxUser.Syscalls.Socket.Vsock LinuxUser.Syscalls.Socket.Vsock.held)

/-- A target that tests as socket `id` is that socket. -/
private theorem socket_of_test {t : OpenTarget} {id : SocketId} (h : t.testSocket = .is id) :
    t = .socket id := by
  cases t <;> first | (cases h; rfl) | cases h | simp_all [OpenTarget.testSocket]

private theorem heldTarget {ctx mid : Context} {id f x}
    (opened : ctx.kernel.openFiles.openFiles.get? id = some f)
    (ran : (held id).run ctx = .ok (x, mid)) : ∃ sock, f.target = .socket sock := by
  obtain ⟨pair, _, lookup, _⟩ := Contracts.Attempt.run_bind_ok (a := heldSocket id) ran
  unfold heldSocket at lookup
  simp only [StateT.run_bind, StateT.run_get, pure_bind, opened] at lookup
  split at lookup
  · first
      | exact ⟨_, socket_of_test (by assumption)⟩
      | (rename_i sock test; exact ⟨sock, socket_of_test test⟩)
  · contradiction

private theorem connectTarget {c mid : Context} {id f intr out}
    (opened : c.kernel.openFiles.openFiles.get? id = some f)
    (ran : (Vsock.resumeConnect id intr).run c = .ok (out, mid)) : ∃ sock, f.target = .socket sock := by
  unfold Vsock.resumeConnect at ran
  obtain ⟨_, _, first, _⟩ := run_bind_ok ran
  exact heldTarget opened first

private theorem transferTarget {c mid : Context} {it : SocketTransfer} {sending intr out f task}
    (opened : c.kernel.openFiles.openFiles.get? it.file = some f)
    (current : c.kernel.currentTask? = some task)
    (ran : (Vsock.resumeTransfer it sending intr).run c = .ok (out, mid)) :
    (∃ sock, f.target = .socket sock) ∨ (sending = true ∧ task.signalPending = true) := by
  have getTask : getCurrentTask.run c = .ok (task,c) := by
    simp [getCurrentTask, StateT.run_bind, current]; rfl
  obtain ⟨owner, st, get, rest⟩ := Contracts.Attempt.run_bind_ok (a := getCurrentTask) ran
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj (get.symm.trans getTask))
  cases sig : owner.signalPending <;> cases sending <;> cases intr <;>
    simp only [sig, Bool.false_eq_true, Bool.not_false, Bool.not_true, ite_false, ite_true,
      and_true, and_false, or_false, or_true] at rest ⊢
  all_goals first
    | trivial
    | contradiction
    | cases rest
    | obtain ⟨_, _, first, _⟩ := Contracts.Attempt.run_bind_ok (a := held it.file) rest
      exact heldTarget opened first

private def vsockFile : VsockWait → OpenFileId
  | .connect id => id
  | .send it | .receive it => it.file

private theorem bodyTarget {k u : KernelData} {tid task entry wait f}
    (opened : k.openFiles.openFiles.get? (vsockFile wait) = some f)
    (trace : Resume.RetryTrace k u tid task entry (.socket (.vsock wait))) :
    (∃ sock, f.target = .socket sock) ∨ (task.signalPending = true ∧ ∃ it, wait = .send it) := by
  rcases trace with @⟨body, c, mid, out, committed, es, choice, started, ran, _, _⟩
  have file : c.kernel.openFiles.openFiles.get? (vsockFile wait) = some f := by
    rw [started]; exact opened
  have current : c.kernel.currentTask? = some {task with phase := .syscall entry} := by
    rw [started]
    change (({k with current := some tid} : KernelData).setTask tid {task with phase := .syscall entry}).task? tid = _
    rw [task?_setTask]; simp
  cases wait with
  | connect id =>
    cases choice <;> rename_i eq <;> cases eq <;> exact .inl (connectTarget file ran)
  | receive it =>
    cases choice <;> rename_i eq <;> cases eq
    all_goals
      have h := transferTarget (sending := false) file current ran
      exact .inl (h.resolve_right (fun h => by cases h.1))
  | send it =>
    cases choice <;> rename_i eq <;> cases eq
    all_goals
      rcases transferTarget (sending := true) file current ran with hit | ⟨_, pending⟩
      · exact .inl hit
      · exact .inr ⟨pending, _, rfl⟩

/-- A resume is rejected once the child's process starts exiting. The process table and
the SIGKILL queue invariant therefore discharge the engine's signal precondition. -/
theorem engineResumeQuiet {s u : KernelState} {tid ans es task entry wait} (mi : MachineInv s)
    (step : Engine.step P s (.resume tid ans) = .next u es)
    (child : tid ≠ pid1) (engine : childExecutable s tid = some 4)
    (found : s.external.task? tid = some task) (blocked : task.phase = .blocked entry wait) :
    task.signalPending = false := by
  obtain ⟨_, facts⟩ := mi.procs
  have row := List.all_eq_true.mp (Bool.and_eq_true_iff.mp facts.tasks).2
    (tid, task) (Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr found)
  simp only [Bool.and_eq_true] at row
  have alive := row.1.1.1.1.1.2
  cases lookup : s.external.process? task.process with
  | none => simp [lookup] at alive
  | some p =>
    have status : p.exitStatus = none := by simpa [lookup] using alive
    have active : task.exitWork = none := by simp [Task.exitWork, blocked]
    have group : p.groupExit = none := by
      cases ended : p.groupExit with
      | none => rfl
      | some st =>
        have reject : Engine.step P s (.resume tid ans) = .reject := by
          simp only [Engine.step, found, lookup, ended, Option.any_some, Option.isSome_some, Bool.or_true]
          split <;> rfl
        rw [reject] at step; contradiction
    apply mi.childCalls.quiet tid task p child found engine lookup active group
    intro info queued killed
    have same := facts.leaders tid task found
    have proc : s.external.process? tid.toProcessId = some p := same ▸ lookup
    have dying := mi.masks.2 tid task p found proc active group info queued killed
    let killedBy : ExitStatus → Bool := fun st => match st with
      | .killed sig _ => sig == Signal.SIGKILL
      | _ => false
    change ((s.external.process? tid.toProcessId).any (fun q => q.groupExit.any killedBy || q.exitStatus.any killedBy) ||
      (s.external.task? tid).any (fun t => t.exitWork.any (fun work => killedBy work.status))) = true at dying
    simp [proc, found, active, group, status] at dying

/-- Connect and receive retries always inspect the held socket. A send consults the
task's pending signals first. Only a child interrupted in that branch can bypass lookup. -/
theorem vsockWrite {s u : KernelState} {tid ans es c task entry wait f} (mi : MachineInv s)
    (step : Engine.step P s (.resume tid ans) = .next u es)
    (found : s.external.task? tid = some task) (blocked : task.phase = .blocked entry (.socket (.vsock wait)))
    (file : (Edge.mk s (.resume tid ans) u es).callFile c = some f) :
    (∃ sock, f.target = .socket sock) ∨
      (tid ≠ pid1 ∧ childExecutable s tid ≠ some 4 ∧ task.signalPending = true ∧ ∃ it, wait = .send it) := by
  have opened : s.external.openFiles.openFiles.get? (vsockFile wait) = some f := by
    cases wait <;> simpa only [Edge.callFile, found, Task.heldWait, blocked,
      Wait.references, SocketWait.references, List.head?_cons, vsockFile, Option.bind_eq_bind, Option.bind_some] using file
  suffices result : (∃ sock, f.target = .socket sock) ∨ (task.signalPending = true ∧ ∃ it, wait = .send it) by
    rcases result with hit | ⟨sig, reason⟩
    · exact .inl hit
    · have child : tid ≠ pid1 := by
        rintro rfl
        rw [mi.pid1.pid1Quiet.not_pending found] at sig
        contradiction
      refine .inr ⟨child, ?_, sig, reason⟩
      intro engine
      rw [engineResumeQuiet mi step child engine found blocked] at sig
      contradiction
  obtain ⟨r, ran, _⟩ := Resume.resume_cases step
  obtain ⟨_, last, body, _⟩ := Resume.run_value ran
  obtain ⟨_, facts⟩ := mi.procs
  have ready := Files.DeliveryReady.of_process mi.pid1.pid1Process mi.defaultActions
  unfold Syscalls.resume at body
  apply Installs.retry_fields (P := fun g => Quiet s.external g ∧ OnlyVsockSockets g ∧
      g.openFiles = s.external.openFiles) (Q := fun _ => _) _ _ ⟨.refl _, mi.sockets, rfl⟩ body
  · rintro g id start count perm kind ⟨kept, sockets, files⟩
    refine ⟨kept.trans (Quiet.grow g id start count perm kind), ?_⟩
    unfold StackGrowth.grow
    split <;> exact ⟨sockets, files⟩
  · rintro ctx final v ⟨kept, sockets, files⟩ accepted
    unfold withDriverReleaseOnCompletion at accepted
    have tail := Transfers.run_get_bind accepted
    split at tail
    rotate_left
    · cases tail
    obtain ⟨_, _, act, _⟩ := Contracts.Attempt.run_bind_ok tail
    have waits := facts.waits.of_tasks kept.tasks
    obtain ⟨t,e,w,hit,phase,_,_,trace⟩ :=
      Resume.resumeStep_trace ((Handled.of_quiet kept).ready ready) sockets (waits tid) act
    have oldRow : s.external.task? tid = some t := by
      simpa only [KernelData.task?, kept.tasks] using hit
    cases Option.some.inj (found.symm.trans oldRow)
    cases phase.symm.trans blocked
    exact bodyTarget (files ▸ opened) trace

end ProvableZdr.Gate.Proof.CallPolicy
