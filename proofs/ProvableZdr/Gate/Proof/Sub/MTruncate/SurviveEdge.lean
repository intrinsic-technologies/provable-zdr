import ProvableZdr.Gate.Proof.Sub.MTruncate.SurviveReply
import ProvableZdr.Gate.Proof.Sub.MTruncate.SurviveResume
import ProvableZdr.Gate.Proof.Sub.MTruncate.ChildPresent
import ProvableZdr.Gate.Proof.Sub.MTruncate.SurviveFork
import ProvableZdr.Gate.Proof.Machine.Extra.KernelStop
import ProvableZdr.Gate.Proof.Machine.EngineForkHistory
import ProvableZdr.Gate.LinuxLemmas.ExternalPipe

/-! `ChildSurvivesEdge`: across every decision the outstanding child's process stays in the table,
unless the edge is PID 1's `wait4` recording a negative value or the child's PID.

`KernelFrame.accepted` splits the decision. An instruction attempt only edits rows
(`RunEdits`), a schedule keeps the rows, a network decision keeps the machine view, and trigger
and external reap are rejected. A reply is `Survive.replyEdge`. A resume is `Survive.resume`;
when its retried `wait4` reaped the child, the caller's group is the child's parent group, which
is namespace init, so the caller is PID 1, and PID 1's blocked `wait4` row (`KernelStop`) names
syscall 61. The parked value is the recorded result. -/

namespace ProvableZdr.Gate.Proof.Sub.MTruncate
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls
open ProvableZdr.Gate.Contracts.Attempt

/-- A resume whose retried `wait4` reaped the outstanding child is PID 1's `wait4` and records a
negative value or the child's PID. -/
theorem resume_records {h s u es t a task entry wait} {kid : Tid} (mi : MachineInv s)
    (stop : Extra.KernelStop h s) (lo : 1 < kid.val) (small : kid.val < pidMaxLimit)
    (found : s.external.task? t = some task) (phase : task.phase = .blocked entry wait)
    (pr : Survive.ParkedReap kid.toProcessId s.external t task entry wait u.external) :
    Survive.WaitRecords ⟨s, .resume t a, u, es⟩ kid := by
  obtain ⟨⟨target, addr, usage, rfl⟩, ⟨p, got, parent⟩, t', v, parkedAt, parkedPh, which⟩ := pr
  obtain ⟨_, old⟩ := mi.procs
  have isInit : task.process = .namespaceInit := by
    have notInit : kid.toProcessId ≠ .namespaceInit := by
      intro eq
      have : kid.val = 1 := congrArg ProcessId.val eq
      omega
    rw [old.parents _ p got notInit] at parent
    obtain ⟨t0, f0, p0, _⟩ := mi.pid1.pid1Process.task
    simp only [Option.bind_some, f0, Option.map_some, Option.some.injEq] at parent
    rw [← parent, p0]
  have who : t = pid1 := by
    refine Classical.byContradiction fun child => ?_
    exact (ChildCases.childApart mi found child).1 isInit
  subst who
  obtain ⟨wargs, _⟩ := stop.blocked pid1 task entry _ found phase (.inl rfl)
  obtain ⟨_, number, _⟩ := wargs
  obtain ⟨c, seen⟩ : ∃ c, (Edge.mk s (.resume pid1 a) u es).call = some c := by
    simp [Edge.call, found, phase]
  obtain ⟨ctid, task', entry', w', found', phase', nr, _, res⟩ :=
    call_resume (e := ⟨s, .resume pid1 a, u, es⟩) rfl seen
  cases Option.some.inj (found'.symm.trans found)
  rw [phase] at phase'
  cases phase'
  have value : callValue u pid1 = some v := by
    unfold callValue
    rw [parkedAt]
    simp only [Option.bind_eq_bind, Option.bind_some, parkedPh, complete_rax]
    rfl
  refine ⟨c, v.toInt, seen, ctid, ?_, ?_, ?_⟩
  · rw [nr, number]
    rfl
  · rw [res, value]
    rfl
  · rcases which with rfl | rfl
    · exact .inl (errno_toInt_neg _)
    · exact .inr (tid_toInt small)

/-- `ChildSurvivesEdge` from the machine invariant and the `KernelStop` record at the source, and
init's empty signal table at every reached state. -/
theorem childSurvivesEdge {Src : List Edge → KernelState → Prop}
    (srcMachine : ∀ {h : List Edge} {s : KernelState}, Src h s → MachineInv s)
    (srcStop : ∀ {h : List Edge} {s : KernelState}, Src h s → Extra.KernelStop h s)
    (initEmpty : ∀ {h : List Edge} {s : KernelState} {w : Cursor}, Invariant installed h s w →
      Survive.InitActionsEmpty s.external) :
    ChildSurvivesEdge Src := by
  intro h s w d u es kid inv src step tracked present
  have mi := srcMachine src
  obtain ⟨lo, small, _⟩ := ChildFds.engine_fork_origin inv tracked
  have m : Survive.Present kid.toProcessId s.external := Std.TreeMap.mem_iff_isSome_getElem?.mpr present
  have back : ∀ {k : KernelData}, Survive.Present kid.toProcessId k →
      (k.process? kid.toProcessId).isSome = true :=
    fun p => Std.TreeMap.mem_iff_isSome_getElem?.mp p
  cases d with
  | run i => exact .inl (back (Survive.Keeps.runEdits (KernelFrame.run mi step).edits _ m))
  | reply a =>
    rcases Survive.replyEdge inv mi (initEmpty inv) m small step with keep | wait
    · exact .inl (back keep)
    · exact .inr wait
  | resume t a =>
    rcases Survive.resume mi m small step with keep | ⟨task, entry, wait, found, phase, pr⟩
    · exact .inl (back keep)
    · exact .inr (resume_records mi (srcStop src) lo small found phase pr)
  | schedule t => exact .inl (back (Survive.Keeps.of_rows (KernelFrame.schedule mi step).rows _ m))
  | network id event => exact .inl (back (Survive.Keeps.network step _ m))
  | trigger id a => exact False.elim (KernelFrame.accepted mi step)
  | externalPipeEnd _ => external_pipe_end
  | reapExternal pid => exact False.elim (KernelFrame.accepted mi step)

/-- `ChildPresentNoFailedWait` from the machine invariant and `KernelStop` record at each source,
init's empty signal table, and the routed `WaitArgOutstanding`. -/
theorem childPresent {Src : List Edge → KernelState → Prop}
    (srcMachine : ∀ {h : List Edge} {s : KernelState}, Src h s → MachineInv s)
    (srcStop : ∀ {h : List Edge} {s : KernelState}, Src h s → Extra.KernelStop h s)
    (initEmpty : ∀ {h : List Edge} {s : KernelState} {w : Cursor}, Invariant installed h s w →
      Survive.InitActionsEmpty s.external)
    (waitArg : WaitArgOutstanding Src) : ChildPresentNoFailedWait Src :=
  childPresentNoFailedWait srcMachine (childSurvivesEdge srcMachine srcStop initEmpty) (forkPresent srcMachine)
    waitArg

end ProvableZdr.Gate.Proof.Sub.MTruncate
