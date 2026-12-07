import ProvableZdr.Gate.Proof.Sub.MTruncate.SurviveWait
import ProvableZdr.Gate.Proof.Sub.MTruncate.SurviveIO
import ProvableZdr.Gate.Proof.Machine.Fields.MasksResume

/-! Process survival across a resumed call.

The walk follows `MaskSteps.resume_masks`. A retried pipe, socket, sleep or pause body keeps every
process. A retried `wait4` (`.child`) can reap the child it waits for (`doWait_keeps`); then the
call returns `EFAULT` or the child's PID, so the caller is parked on that value (`ParkedReap`). -/

namespace ProvableZdr.Gate.Proof.Sub.MTruncate.Survive
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls Walk
open ProvableZdr.Gate.Contracts.Attempt

/-- The retried `wait4` of task `tid` (blocked in `wait` from `task`, `entry`) reaped process `q`:
`q` was a child of the caller's group, and the caller is parked on `EFAULT` or `q`'s PID. -/
structure ParkedReap (q : ProcessId) (k : KernelData) (tid : Tid) (task : Task) (entry : SyscallEntry)
    (wait : Wait) (u : KernelData) : Prop where
  child : ∃ target addr usage, wait = .child target addr usage
  parent : ∃ p, k.process? q = some p ∧ (p.parentThread.bind k.task?).map Task.process = some task.process
  parked : ∃ t v, u.task? tid = some t ∧ t.phase = .parked (entry.complete v) ∧
    (v = Errno.EFAULT.result ∨ v = BitVec.ofNat 64 q.val)

theorem restart_efault : Errno.restartCode? Errno.EFAULT.result = none := by decide

theorem restart_small {n : Nat} (small : n < pidMaxLimit) : Errno.restartCode? (BitVec.ofNat 64 n) = none := by
  have ne : ∀ e : Errno, e.result ≠ BitVec.ofNat 64 n := by
    intro e eq
    have neg := errno_toInt_neg e
    rw [eq, tid_toInt (tid := ⟨n⟩) small] at neg
    have : Int.ofNat (⟨n⟩ : Tid).val = (n : Int) := rfl
    omega
  unfold Errno.restartCode?
  rw [List.find?_eq_none]
  intro e _
  simpa using ne e

/-- The started kernel reads the same group for every task. -/
theorem started_process {k : KernelData} {tid : Tid} {task : Task} {entry : SyscallEntry}
    (row : k.task? tid = some task) (x : Tid) :
    ((Resume.started k tid task entry).task? x).map Task.process = (k.task? x).map Task.process := by
  unfold Resume.started
  rw [task?_setTask]
  split
  · rename_i eq
    subst eq
    rw [row]
    rfl
  · rfl

private theorem body_keeps {q : ProcessId} {tid t e wait body} {c mid : Context} {out}
    (gate : GateWait wait) (pick : Resume.ChosenBody tid t e wait body)
    (m : Present q c.kernel) (old : MaskSteps.Rows c.kernel) (ready : Files.DeliveryReady c.kernel)
    (ran : body.run c = .ok (out,mid)) :
    Present q mid.kernel ∨ ((∃ target addr usage, wait = .child target addr usage) ∧
      Reaped q c.kernel out mid.kernel) := by
  cases wait <;> try exact False.elim gate
  case socket w =>
    cases w <;> try exact False.elim gate
    rename_i w
    cases w with
    | connect => cases pick <;> rename_i eq <;> cases eq <;> exact .inl (Sure.connect _ _ ⟨m,old,ready⟩ ran).1
    | send => cases pick <;> rename_i eq <;> cases eq <;> exact .inl (Sure.resumeSend _ _ ⟨m,old,ready⟩ ran).1
    | receive => cases pick <;> rename_i eq <;> cases eq <;>
        exact .inl (Sure.resumeReceive _ _ ⟨m,old,ready⟩ ran).1
  case pipeRead | pipeReadv =>
    cases pick with
    | signal eq => cases eq
    | interrupt eq => cases eq; exact .inl (Keeps.of_setter (SetterFrame.PipeIO.interrupt_read _ ran) m)
    | retry eq => cases eq; exact .inl (Keeps.of_setter (SetterFrame.PipeIO.resume_read _ _ _ ran) m)
  case pipeWrite | pipeWritev =>
    cases pick with
    | signal eq => cases eq
    | interrupt eq => cases eq; exact .inl (Keeps.of_setter (SetterFrame.PipeIO.interrupt_write _ _ ran) m)
    | retry eq => cases eq; exact .inl (Sure.resumeWrite _ _ _ _ ⟨m,old,ready⟩ ran).1
  case child target addr usage =>
    cases pick with
    | signal eq => cases eq
    | interrupt eq => cases eq; cases ran; exact .inl m
    | retry eq =>
      cases eq
      exact (doWait_keeps _ _ _ false m ran).imp id (fun r => ⟨⟨_, _, _, rfl⟩, r⟩)
  case pause => cases pick <;> rename_i eq <;> cases eq <;> cases ran <;> exact .inl m
  case sleep =>
    cases pick with
    | signal eq => cases eq
    | interrupt eq => cases eq; exact .inl (Keeps.of_setter (SetterFrame.ClockRead.sleep_interrupt _ ran) m)
    | retry eq => cases eq; exact .inl (Keeps.of_setter (SetterFrame.ClockRead.sleep_resume _ ran) m)

namespace ParkedReap

theorem after {q : ProcessId} {k u u' : KernelData} {tid task entry wait}
    (pr : ParkedReap q k tid task entry wait u) (quiet : Quiet u u') : ParkedReap q k tid task entry wait u' := by
  obtain ⟨child, parent, t, v, got, ph, val⟩ := pr
  exact ⟨child, parent, t, v, by simpa only [KernelData.task?, quiet.tasks] using got, ph, val⟩

theorem before {q : ProcessId} {k g u : KernelData} {tid task entry wait}
    (pr : ParkedReap q g tid task entry wait u) (quiet : Quiet k g) : ParkedReap q k tid task entry wait u := by
  obtain ⟨child, ⟨p, got, parent⟩, parked⟩ := pr
  have ht : g.task? = k.task? := funext fun x => by simp only [KernelData.task?, quiet.tasks]
  refine ⟨child, ⟨p, ?_, ?_⟩, parked⟩
  · simpa only [KernelData.process?, quiet.processes] using got
  · rw [← ht]
    exact parent

end ParkedReap

private theorem traced {q : ProcessId} {k u : KernelData} {tid t e wait}
    (m : Present q k) (old : MaskSteps.Rows k) (ready : Files.DeliveryReady k) (socks : OnlyVsockSockets k)
    (row : k.task? tid = some t) (phase : t.phase = .blocked e wait) (gate : GateWait wait)
    (small : q.val < pidMaxLimit) (trace : Resume.RetryTrace k u tid t e wait) :
    Present q u ∨ ParkedReap q k tid t e wait u := by
  cases trace with
  | @intro body c mid out committed es pick src ran rec release =>
    have start : MaskSteps.Rows (Resume.started k tid t e) := by
      apply (old.tables (u := {k with current := some tid}) rfl rfl).set row
      exact ⟨id, (fun _ => by simp [Task.exitWork, phase]), fun _ _ mem _ => mem⟩
    have prepared : Files.DeliveryReady c.kernel := src ▸
      (privconst% ProvableZdr.Gate.Proof.Machine.ChildResume ProvableZdr.Gate.Proof.Resume.started_ready) row ready
    have sock : OnlyVsockSockets c.kernel := src ▸ socks
    have mStart : Present q c.kernel := by
      rw [src]
      exact Keeps.setTask q _ _ _ m
    have ok := (privconst% ProvableZdr.Gate.Proof.Machine.Fields.MasksResume ProvableZdr.Gate.Proof.MaskSteps.release_ok)
      gate pick prepared sock ran
    let final := {committed with current := Resume.restoredSelection k committed out}
    have moved : Resume.ReleaseOk wait.references final :=
      (privconst% ProvableZdr.Gate.Proof.Machine.ChildResume ProvableZdr.Gate.Proof.Resume.ReleaseOk.moved) ok
        (by cases rec <;> rfl) (by cases rec <;> rfl)
    have license : Resume.ReleaseOk (wait.releaseOrder final.openFileHeld) final := by
      rcases moved with vsock | plain
      · exact .inl vsock
      · exact .inr (fun f mem => plain f
          ((privconst% ProvableZdr.Gate.Proof.Machine.ChildResume ProvableZdr.Gate.Proof.Resume.releaseOrder_sub) gate _ mem))
    have quiet := Resume.releaseMany license release
    rcases body_keeps gate pick mStart (src ▸ start) prepared ran with kept | ⟨isChild, reaped⟩
    · left
      have recorded : Present q committed := by
        cases rec with
        | returns tid' task' value current hit => exact Keeps.setTask q _ _ _ kept
        | blocked | exits => exact kept
      exact Keeps.of_quiet quiet recorded
    · right
      obtain ⟨v, rfl, which⟩ := reaped.value
      have atStart : c.kernel.task? tid = some {t with phase := .syscall e} := by
        rw [src]
        unfold Resume.started
        rw [task?_setTask, ite_eq_left_iff.mpr (fun h => (h rfl).elim)]
      have curStart : c.kernel.current = some tid := by
        rw [src]
        rfl
      have atMid := reaped.tasks tid _ atStart (by intro en w eq; cases eq)
      cases rec with
      | returns tid' task' value current hit =>
        have same : tid' = tid := Option.some.inj (current.symm.trans (reaped.current.trans curStart))
        subst same
        cases Option.some.inj (hit.symm.trans atMid)
        refine ⟨isChild, ?_, ?_⟩
        · obtain ⟨caller, p, cur, got, parent⟩ := reaped.parent
          have who : caller = {t with phase := .syscall e} := by
            unfold KernelData.currentTask? at cur
            rw [curStart] at cur
            exact Option.some.inj (cur.symm.trans atStart)
          subst who
          refine ⟨p, ?_, ?_⟩
          · rw [src] at got
            exact got
          · unfold KernelData.parentProcess? at parent
            cases hp : p.parentThread with
            | none => rw [hp] at parent; cases parent
            | some x =>
              rw [hp] at parent
              simp only [Option.bind_some] at parent ⊢
              rw [src, started_process row] at parent
              exact parent
        · have restart : Errno.restartCode? v = none := by
            rcases which with rfl | rfl
            · exact restart_efault
            · exact restart_small small
          refine ⟨Resume.returnedTask {t with phase := .syscall e} e wait v, v, ?_, ?_, which⟩
          · have := task?_setTask mid.kernel tid' tid' (Resume.returnedTask {t with phase := .syscall e} e wait v)
            rw [if_pos rfl] at this
            simpa only [KernelData.task?, quiet.tasks] using this
          · simp only [Resume.returnedTask, restart]

/-- A resume keeps process `q`, or the resumed task was blocked in `wait4` and reaped `q`. -/
theorem resume {s u : KernelState} {es tid answers} {q : ProcessId} (mi : MachineInv s)
    (m : Present q s.external) (small : q.val < pidMaxLimit)
    (step : Engine.step P s (.resume tid answers) = .next u es) :
    Present q u.external ∨ ∃ task entry wait, s.external.task? tid = some task ∧
      task.phase = .blocked entry wait ∧ ParkedReap q s.external tid task entry wait u.external := by
  obtain ⟨r, ran, rfl⟩ := Resume.resume_cases step
  obtain ⟨_, facts⟩ := mi.procs
  have ready := Files.DeliveryReady.of_process mi.pid1.pid1Process mi.defaultActions
  have masks := MaskSteps.Rows.of_fields mi.masks
  obtain ⟨v, last, body, kernel⟩ := Resume.run_value ran
  change Present q r.kernel ∨ ∃ task entry wait, s.external.task? tid = some task ∧
    task.phase = .blocked entry wait ∧ ParkedReap q s.external tid task entry wait r.kernel
  rw [kernel]
  unfold Syscalls.resume at body
  refine Installs.retry_fields (P := fun g => Quiet s.external g ∧ OnlyVsockSockets g)
    (Q := fun g => Present q g ∨ ∃ task entry wait, s.external.task? tid = some task ∧
      task.phase = .blocked entry wait ∧ ParkedReap q s.external tid task entry wait g)
    (fun g id start count perm kind held => ?_) (fun {ctx _ _} held run => ?_) ⟨.refl _, mi.sockets⟩ body
  · refine ⟨held.1.trans (Quiet.grow g id start count perm kind), ?_⟩
    unfold StackGrowth.grow
    split <;> exact held.2
  · unfold withDriverReleaseOnCompletion at run
    have tail := Transfers.run_get_bind run
    split at tail
    rotate_left
    · cases tail
    obtain ⟨value, mid, act, tail⟩ := run_bind_ok tail
    have rows := masks.tables held.1.tasks held.1.processes
    have safe := (Handled.of_quiet held.1).ready ready
    have waits := facts.waits.of_tasks held.1.tasks
    obtain ⟨t, e, w, found, phase, _, _, trace⟩ := Resume.resumeStep_trace safe held.2 (waits tid) act
    have foundS : s.external.task? tid = some t := by
      simpa only [KernelData.task?, held.1.tasks] using found
    have done_ := traced (Keeps.of_quiet held.1 m) rows safe held.2 found phase
      (waits tid _ _ _ found phase) small trace
    have done' : Present q mid.kernel ∨ ∃ task entry wait, s.external.task? tid = some task ∧
        task.phase = .blocked entry wait ∧ ParkedReap q s.external tid task entry wait mid.kernel :=
      done_.imp id (fun pr => ⟨t, e, w, foundS, phase, pr.before held.1⟩)
    have tail := Transfers.run_get_bind tail
    split at tail
    · obtain ⟨_, c, sweep, fin⟩ := run_bind_ok tail
      cases fin
      have f := Resume.Quiets.driver _ sweep
      exact done'.imp (Keeps.of_quiet f) (fun ⟨a, b, c, d, e, pr⟩ => ⟨a, b, c, d, e, pr.after f⟩)
    · cases tail
      exact done'

end ProvableZdr.Gate.Proof.Sub.MTruncate.Survive
