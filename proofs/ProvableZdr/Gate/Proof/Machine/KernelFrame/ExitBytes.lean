import ProvableZdr.Gate.Proof.Machine.KernelFrame.Notify
import ProvableZdr.Gate.Proof.Machine.KernelFrame.Reply
import ProvableZdr.Gate.Proof.Machine.PrefixExitExec

namespace ProvableZdr.Gate.Proof.KernelFrame
open Spec Spec.Gate LinuxUser LinuxUserProofs

/-- Neither final exit stage can retry a userspace store. Release may collect backing,
but every byte referenced by a file or mapping in the successor keeps its source value. -/
theorem exit_final_storage {h s w u answers r tid task work es} (inv : Invariant installed h s w)
    (mi : MachineInv s) (pk : PrefixData s.external) (current : s.external.current = some tid)
    (found : s.external.task? tid = some task) (phase : task.phase = .exiting work) (final : work.stage ≠ .cleanup)
    (ran : Syscalls.runOutcome s.external answers (Syscalls.advanceExit work) (Engine.cpuInfo P) = .ok r)
    (finished : Engine.completeSyscall P s tid r = .next u es) :
    (u.external.task? pid1).map Task.space = (s.external.task? pid1).map Task.space ∧ u.external.space? ⟨0⟩ = s.external.space? ⟨0⟩ ∧
      ReleasedBytes s.external u.external := by
  obtain ⟨parent, parentAt, _, alive, _⟩ := mi.pid1.pid1Process.task
  have dep := (childExitDeparts mi current found phase ran).1
  obtain ⟨next, nextAt, _⟩ := dep.init parent parentAt
  obtain ⟨prior, priorAt, same⟩ := dep.tasks pid1 next nextAt
  cases Option.some.inj (priorAt.symm.trans parentAt)
  have taskSpace : (r.kernel.task? pid1).map Task.space = (s.external.task? pid1).map Task.space := by
    simp only [nextAt, parentAt, Option.map_some, same.1]
  have off : tid ≠ pid1 := by
    rintro rfl
    cases Option.some.inj (parentAt.symm.trans found)
    simp [Task.exitWork,phase] at alive
  obtain ⟨child, facts⟩ := mi.procs
  have other : task.process ≠ .namespaceInit := fun eq => off (congrArg ProcessId.leaderTid ((facts.leaders tid task found).symm.trans eq))
  obtain ⟨last, raw, kernel⟩ := PrefixExitExec.final_stage_raw pk current found off other final ran
  cases stage : work.stage with
  | cleanup => exact (final stage).elim
  | release =>
    obtain ⟨out,events,release⟩ := exit_release_raw current found stage raw
    rw [completed_exit out finished]
    refine ⟨taskSpace, ?_⟩
    rw [kernel]
    let base : KernelData := {s.external.modifyTask tid (fun t => {t with phase := .exiting {work with stage := .notify}}) with current := none}
    change base.releaseDepartedE [task] = _ at release
    have free : VM.NoKvm base := ⟨mi.pid1.noKvm.files, mi.pid1.noKvm.vms⟩
    have sockets : OnlyVsockSockets base := mi.sockets
    have atBase : base.task? pid1 = some parent := by
      change (s.external.modifyTask tid _).task? pid1 = some parent
      rw [task?_modifyTask, ite_eq_right off, parentAt]
    have frame := release_spaces free sockets release
    have keep := frame.held pid1 parent atBase (by simp [Task.holdsResources,alive])
    rw [inv.endpoint.refined.machine.images.taskSpace parent parentAt] at keep
    exact ⟨keep, fun pb used off bound => release_referenced_bytes free sockets release pb used off bound⟩
  | notify =>
    obtain ⟨out,status,reported,events,retired,finish⟩ := Procs.exit_notify_exact facts off current found stage raw
    rw [completed_exit out finished]
    refine ⟨taskSpace, ?_⟩
    rw [kernel]
    have choices := retired.finish_choices facts mi.pid1.pid1Process mi.pid1.pid1Quiet mi.defaultActions off finish
    obtain ⟨spaces,store,_⟩ := retire_storage s.external tid task.process
    have kept : last.kernel.spaces = s.external.spaces ∧ last.kernel.backing = s.external.backing := by
      rcases choices with eq | eq <;> rw [eq] <;>
        exact ⟨spaces, store⟩
    exact ⟨congrArg (·.get? ⟨0⟩) kept.1, fun pb _ n _ => congrArg (fun back => BackingStore.read back pb n) kept.2⟩

/-- Final exit release and notification preserve PID 1's byte lookup at every address,
including an inaccessible or absent source mapping. -/
theorem exit_final_gateByte {h s w u answers r tid task work es} (inv : Invariant installed h s w)
    (mi : MachineInv s) (pk : PrefixData s.external) (current : s.external.current = some tid)
    (found : s.external.task? tid = some task) (phase : task.phase = .exiting work) (final : work.stage ≠ .cleanup)
    (ran : Syscalls.runOutcome s.external answers (Syscalls.advanceExit work) (Engine.cpuInfo P) = .ok r)
    (finished : Engine.completeSyscall P s tid r = .next u es) (a : Nat) :
    Control.gateByte u a = Control.gateByte s a := by
  obtain ⟨row, space, bytes⟩ := exit_final_storage inv mi pk current found phase final ran finished
  obtain ⟨parent, hit, _, _, _⟩ := mi.pid1.pid1Process.task
  have sid := inv.endpoint.refined.machine.images.taskSpace parent hit
  rw [hit, Option.map_some, sid] at row
  obtain ⟨next, now, nextSpace⟩ := Option.map_eq_some_iff.mp row
  simp only [Control.gateByte, now, nextSpace, hit, bind, Option.bind, sid, space]
  cases vm : s.external.space? ⟨0⟩ with
  | none => rfl
  | some sp =>
    cases mapped : sp.mappingAt? a with
    | none => simp only [AddressSpace.readByte?, AddressSpace.resolve, mapped, bind, Option.bind]
    | some m =>
      cases back : m.backing with
      | none => simp only [AddressSpace.readByte?, AddressSpace.resolve, mapped, back, bind, Option.bind, Option.map_none]
      | some pb =>
        have used := ReferencedPage.of_mapping (space.trans vm) mapped back
        have same := bytes pb used (a % BackingStore.pageSize) (Nat.mod_lt _ (by decide))
        simp only [AddressSpace.readByte?, AddressSpace.resolve, mapped, back, Option.map_some, bind, Option.bind, same]

end ProvableZdr.Gate.Proof.KernelFrame
