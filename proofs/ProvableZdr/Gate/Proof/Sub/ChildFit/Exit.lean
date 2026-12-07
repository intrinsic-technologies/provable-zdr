import ProvableZdr.Gate.Proof.Sub.ChildFit.Pieces
import ProvableZdr.Gate.Proof.Sub.ChildFit.Release
import ProvableZdr.Gate.Proof.Machine.ChildExec

/-!
# Exit code under `Fit`

The exit code's frame `Departs` (`Machine.ChildExit`) keeps every task's descriptor table, PID 1's
task and the open descriptions. With the NSM log, table `T` and the VMs (`Rest`) it gives `Keeps`.

* `fatal_calm : FatalCalm`: a fatal group exit of a group without PID 1's task only queues the
  group's exit (`Departs.fatal`): PID 1's task, present by `Fit.init`, stays outside it.
-/

namespace ProvableZdr.Gate.Proof.Sub.ChildFit
open Spec Spec.Gate LinuxUser LinuxUser.Syscalls LinuxUserProofs
open scoped LinuxUserProofs.VM.FileTableOrder

variable {T : FileTableId}

/-- `Departs` with the NSM log, table `T` and the VMs. -/
theorem Keeps.of_departs {k u : KernelData} (departs : Departs k u)
    (nsm : u.drivers.nsmRequests = k.drivers.nsmRequests) (table : u.fileTable? T = k.fileTable? T)
    (vms : u.drivers.kvm.vms = k.drivers.kvm.vms) : Keeps T k u := by
  refine ⟨nsm, table, .of_files departs.files, vms, fun tid t found => ?_, fun t0 h => ?_⟩
  · obtain ⟨old, was, step⟩ := departs.tasks tid t found
    exact ⟨old, was, step.2.1⟩
  · obtain ⟨new, got, _⟩ := departs.init t0 h
    exact ⟨new, got⟩

/-- The NSM log, the descriptor tables and the KVM state stay. -/
structure Rest (k u : KernelData) : Prop where
  nsm : u.drivers.nsmRequests = k.drivers.nsmRequests
  tables : u.fileTables = k.fileTables
  kvm : u.drivers.kvm = k.drivers.kvm

namespace Rest

theorem refl (k : KernelData) : Rest k k := ⟨rfl, rfl, rfl⟩

theorem trans {a b c : KernelData} (ab : Rest a b) (bc : Rest b c) : Rest a c :=
  ⟨bc.nsm.trans ab.nsm, bc.tables.trans ab.tables, bc.kvm.trans ab.kvm⟩

theorem keeps {k u : KernelData} (rest : Rest k u) (departs : Departs k u) : Keeps T k u :=
  .of_departs departs rest.nsm (by simp only [KernelData.fileTable?, rest.tables])
    (by rw [rest.kvm])

private theorem id_loop {P : KernelData → Prop} {α : Type}
    (items : List α) (start : BitVec 64 × KernelData)
    (body : α → BitVec 64 × KernelData → Id (ForInStep (BitVec 64 × KernelData)))
    (init : P start.2)
    (each : ∀ x p, P p.2 →
      match body x p with
      | .done k | .yield k => P k.2) :
    P (forIn items start body).2 := by
  induction items generalizing start with
  | nil => exact init
  | cons x xs ih =>
    rw [List.forIn_cons]
    have next := each x start init
    cases tag : body x start with
    | done v => rw [tag] at next; exact next
    | yield v => rw [tag] at next; exact ih _ next

theorem retarget (k : KernelData) (tid : Tid) (t : Task) (mask : BitVec 64) :
    Rest k (k.retargetSignals tid t mask) := by
  unfold KernelData.retargetSignals
  dsimp only [Id.run, bind, pure]
  split
  · exact .refl _
  · apply id_loop (P := Rest k)
    · exact .refl _
    · intro x p kept
      obtain ⟨id, other⟩ := x
      obtain ⟨bits, kernel⟩ := p
      dsimp only
      by_cases noBits : (bits == 0) = true <;>
        simp only [noBits, ite_true, ite_false, Bool.false_eq_true] <;>
        first | exact kept |
        (by_cases wakes : (other.exitWork.isNone && bits &&& ~~~other.blockedSignals != 0) = true <;>
          simp only [wakes, ite_true, ite_false, Bool.false_eq_true] <;>
          first | exact kept | exact kept.trans ⟨rfl, rfl, rfl⟩)

theorem beginThread (k : KernelData) (tid : Tid) (t : Task) (status : ExitStatus) (pf : Bool) :
    Rest k (Syscalls.Exit.beginThread k tid t status pf) := by
  unfold Syscalls.Exit.beginThread
  dsimp only [Id.run, bind, pure]
  split
  · exact .refl _
  · have first := retarget k tid t (~~~t.blockedSignals)
    repeat' first
      | exact first.trans ⟨rfl, rfl, rfl⟩
      | split

theorem groupThreads (k : KernelData) (threads : List (Tid × Task)) (status : ExitStatus) :
    Rest k (threads.foldl (fun k (id, task) => Exit.beginThread k id task status false) k) := by
  induction threads generalizing k with
  | nil => exact .refl _
  | cons p tail ih => exact (beginThread k p.1 p.2 status false).trans (ih _)

theorem commitGroup {ctx last : Context} {pid : ProcessId} {status : ExitStatus}
    {members : List (Tid × Task)}
    (ran : ((privconst% LinuxUser.Syscalls.Exit LinuxUser.Syscalls.Exit.commitGroup) pid status).run
      ctx = .ok (members, last)) :
    Rest ctx.kernel last.kernel ∧ last.events = ctx.events := by
  rw [Files.commit_group_eq] at ran
  simp only [StateT.run_bind, StateT.run_get, pure_bind] at ran
  cases chosen : ctx.kernel.process? pid with
  | none => rw [chosen] at ran; contradiction
  | some group =>
    rw [chosen] at ran
    cases ran
    refine ⟨Rest.trans ?_ (groupThreads _ _ _), rfl⟩
    exact ⟨rfl, rfl, rfl⟩

end Rest

/-- A fatal group exit of a group other than that of a present task: the NSM log, the tables and
the VMs stay, no event, and no task is selected. -/
theorem fatal_rest {ctx last : Context} {pid : ProcessId} {peer : Tid} {t : Task}
    {status : ExitStatus} {value : Outcome}
    (found : ctx.kernel.task? peer = some t) (other : t.process ≠ pid)
    (ran : (Exit.fatal pid status).run ctx = .ok (value, last)) :
    Rest ctx.kernel last.kernel ∧ last.events = ctx.events ∧ last.kernel.current = none := by
  unfold Exit.fatal at ran
  simp only [StateT.run_bind, StateT.run_get, pure_bind] at ran
  rw [Files.check_init_exit_eq] at ran
  cases allowed : pid.requireNotGlobalInit ctx.kernel.hostFacts.nestedPidNamespace with
  | error err => rw [allowed] at ran; contradiction
  | ok x =>
    cases x
    simp only [allowed, liftRequire, StateT.run_pure, pure_bind] at ran
    cases commit : ((privconst% LinuxUser.Syscalls.Exit LinuxUser.Syscalls.Exit.commitGroup)
        pid status).run ctx with
    | error err => rw [commit] at ran; contradiction
    | ok pair =>
      obtain ⟨members, mid⟩ := pair
      have ⟨listed, _⟩ := Departs.commitGroup commit
      have ⟨rest, events⟩ := Rest.commitGroup commit
      have less := ChildKept.fewer_threads found other
      have noFast : (members.length == mid.kernel.tasks.size) = false := by
        rw [listed, ChildKept.commit_count commit]
        exact beq_eq_false_iff_ne.mpr (Nat.ne_of_lt less)
      rw [commit] at ran
      dsimp only [bind, Except.bind] at ran
      simp only [noFast, Bool.false_and, Bool.false_eq_true, ite_false] at ran
      cases ran
      exact ⟨rest.trans ⟨rfl, rfl, rfl⟩, events, rfl⟩

/-- Piece C: `FatalCalm`. -/
theorem fatal_calm : FatalCalm := by
  intro T pid status ctx v last fit outside ran
  obtain ⟨t, found, _⟩ := fit.init
  have other := outside t found
  obtain ⟨departs, _⟩ := Departs.fatal found other ran
  obtain ⟨rest, events, none⟩ := fatal_rest found other ran
  have keeps : Keeps T ctx.kernel last.kernel := rest.keeps departs
  exact ⟨fit.uncurrent keeps none, keeps, .of_eq events⟩

end ProvableZdr.Gate.Proof.Sub.ChildFit
