import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.ParentEditPaid
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.ParentActive
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.ResumeChild
import ProvableZdr.Gate.Proof.Machine.Fields.Procs
import ProvableZdr.Gate.Contracts.Reply.QuietKernel

/-!
# PID 1's resumes

PID 1's release sleep ends in an edit of PID 1's row and the clock
(`Contracts.Reply.release_sleep_kernel`). Its call is `clock_nanosleep`, so the monitor keeps
every row and the active index (`observe_rows`, `observe_active`), and the next source of the
current engine survives the edit (`editSource`, `editPaid`).
-/

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay
open Spec Spec.Gate ProvableZdr.Gate.FrameProofs LinuxUser LinuxUserProofs

set_option quotPrecheck false in
local notation "SentKill" => privconst% ProvableZdr.Spec.Gate.Projection ProvableZdr.Spec.Gate.killCall
set_option quotPrecheck false in
local notation "Delivery" => privconst% ProvableZdr.Spec.Gate.Projection ProvableZdr.Spec.Gate.deliveredKill

/-- The call of a PID-1 resume is PID 1's blocked entry. -/
theorem pid1Call {s u : KernelState} {answers es} {task : Task} {entry : SyscallEntry} {wait : Wait}
    (found : s.external.task? pid1 = some task) (phase : task.phase = .blocked entry wait) {c : Call}
    (hc : (Edge.mk s (.resume pid1 answers) u es).call = some c) :
    c.tid = pid1 ∧ c.nr = (Engine.syscallNumber entry.context).toNat := by
  obtain ⟨who,task',entry',w',found',phase',nr,_⟩ := Contracts.Attempt.call_resume (e := ⟨s,.resume pid1 answers,u,es⟩) rfl hc
  change s.external.task? pid1 = some task' at found'
  cases Option.some.inj (found.symm.trans found')
  rw [phase] at phase'
  cases phase'
  exact ⟨who,nr⟩

/-- A PID-1 resume has a call. -/
theorem pid1Call_some {s u : KernelState} {answers es} {task : Task} {entry : SyscallEntry} {wait : Wait}
    (found : s.external.task? pid1 = some task) (phase : task.phase = .blocked entry wait) :
    ∃ c, (Edge.mk s (.resume pid1 answers) u es).call = some c := by
  cases seen : (Edge.mk s (.resume pid1 answers) u es).call with
  | some c => exact ⟨c,rfl⟩
  | none => simp [Edge.call,found,phase] at seen

/-- A PID-1 resume that only replaces PID 1's row by a live row with the same address space and
descriptor table, and moves the clock, retains the engine replay, provided its call neither writes,
forks, kills nor execs, and keeps the outstanding child. -/
theorem pid1EditStep {h s w answers u es} {task p : Task} {entry : SyscallEntry} {wait : Wait} {τ}
    (inv : Invariant installed h s w) (src : SourceFacts h s)
    (found : s.external.task? pid1 = some task) (blocked : task.phase = .blocked entry wait)
    (step : Engine.step P s (.resume pid1 answers) = .next u es)
    (shape : u = {s with external := {s.external with tasks := s.external.tasks.insert pid1 p, time := τ}})
    (empty : es = [])
    (space : p.space = task.space) (table : p.fileTable = task.fileTable) (liveP' : p.exitWork = none)
    (number : (Engine.syscallNumber entry.context).toNat ≠ 1 ∧ (Engine.syscallNumber entry.context).toNat ≠ 57 ∧
      (Engine.syscallNumber entry.context).toNat ≠ 62 ∧ (Engine.syscallNumber entry.context).toNat ≠ 293)
    (outSame : outstandingChild (h ++ [⟨s,.resume pid1 answers,u,es⟩]) = outstandingChild h) :
    EngineReplay (h ++ [⟨s,.resume pid1 answers,u,es⟩]) u := by
  have mi := src.machine
  have stop := src.extra.stop
  have off := pid1_resume_off_cpu found blocked step
  have facts := Fields.Procs.step_resume inv mi step
  have liveP : task.exitWork = none := by simp [Task.exitWork,blocked]
  subst shape
  subst empty
  have windows := Launch.strictWindowInv_monAt installed h (fun k hk => Launch.send82Quiet_of_invariant inv k (Nat.le_of_lt hk))
  obtain ⟨c,hc⟩ := pid1Call_some
    (u := {s with external := {s.external with tasks := s.external.tasks.insert pid1 p, time := τ}})
    (answers := answers) (es := []) found blocked
  obtain ⟨who,nr⟩ := pid1Call found blocked hc
  have onlyCall {c' : Call} (hc' : (Edge.mk s (.resume pid1 answers)
      {s with external := {s.external with tasks := s.external.tasks.insert pid1 p, time := τ}} []).call = some c') :
      c'.nr ≠ 1 ∧ c'.nr ≠ 57 ∧ c'.nr ≠ 62 ∧ c'.nr ≠ 293 := by
    rw [hc] at hc'; cases hc'; rw [nr]; exact number
  have rowOther (id : Tid) (ne : id ≠ pid1) :
      ({s.external with tasks := s.external.tasks.insert pid1 p, time := τ} : KernelData).task? id =
        s.external.task? id := by
    rw [task?_edit]; simp [Ne.symm ne]
  apply retainedRowsStepWith inv src.extra.replay
  · exact observe_rows _ _ (fun i q act idx => (windows.win.open_iff i q idx).mpr act)
      (fun c' hc' _ => ⟨(onlyCall hc').2.2.2,(onlyCall hc').2.1⟩)
  · intro tid out
    rw [outSame] at out
    exact out
  · intro tid t i _ _ _ _ act
    exact observe_active _ _ i act (fun c' hc' => (onlyCall hc').1)
  · intro tid t _ _ _ _ out
    rw [outSame]
    exact out
  · intro tid child _ win
    apply ignoredCut win
    · change Option.any _ _ = false
      rw [hc]
      simp [(onlyCall hc).2.2.1]
    · exact noDeliveryOfRows rfl (rowOther tid child) rfl
  · intro tid
    simp [executed,Id.run] <;> rfl
  · intro tid t child row live image
    have same := rowOther tid child
    have row' : s.external.task? tid = some t := same.symm.trans row
    refine ⟨t,row',live,?_,unkilled_congr rfl,fun _ ctx ph => ⟨ctx,ph⟩⟩
    have exe : childExecutable
        {s with external := {s.external with tasks := s.external.tasks.insert pid1 p, time := τ}} tid =
        childExecutable s tid := by
      unfold childExecutable
      exact congrArg (fun o => (o.bind (fun t => s.external.space? t.space)).bind (·.executable)) same
    exact exe ▸ image
  · intro tid lo picked
    simp only [ChildSink.selected,beq_iff_eq] at picked
    subst tid
    exact absurd lo (Nat.lt_irrefl 1)
  · intro i q run joint b req weights loaded past solo rec cur launch pre source
    have lo := ((inv.endpoint.refined.attempts.processes i q rec.attempt).child run.tid rec.channels.1).1
    have other : run.tid ≠ pid1 := by intro eq; rw [eq] at lo; exact Nat.lt_irrefl 1 lo
    have keep : appendSelected run ⟨s,.resume pid1 answers,
        {s with external := {s.external with tasks := s.external.tasks.insert pid1 p, time := τ}},[]⟩ = run := by
      simp [appendSelected,ChildSink.selected,Ne.symm other]
    rw [keep]
    refine ⟨past,solo,pre,?_⟩
    exact editSource source (rowOther run.tid other) (fun t e' cur row => (resume_current_phase step cur row).1 e')
      (editPaid inv mi stop source other found liveP liveP' space table off facts)

/-- The end of PID 1's release sleep retains the engine replay. -/
theorem pid1SleepStep {h s w answers u es} {task : Task} {entry : SyscallEntry} {timer : Sleep}
    (inv : Invariant installed h s w) (src : SourceFacts h s)
    (found : s.external.task? pid1 = some task) (blocked : task.phase = .blocked entry (.sleep timer))
    (step : Engine.step P s (.resume pid1 answers) = .next u es) :
    EngineReplay (h ++ [⟨s,.resume pid1 answers,u,es⟩]) u := by
  have off := pid1_resume_off_cpu found blocked step
  have number : Engine.syscallNumber entry.context = 230 := (src.extra.stop.pid1WaitArgs found blocked).1
  obtain ⟨time,kernel,empty⟩ := Contracts.Reply.release_sleep_kernel inv rfl found blocked off step
  obtain ⟨r,_,hu⟩ := Resume.resume_cases step
  have shape : u = {s with external := {s.external with
      tasks := s.external.tasks.insert pid1 {task with phase := .parked (entry.complete 0)}, time := time}} := by
    have same : r.kernel = u.external := by rw [hu]
    rw [hu]
    congr 1
    exact same.trans kernel
  obtain ⟨c,hc⟩ := pid1Call_some (u := u) (answers := answers) (es := es) found blocked
  obtain ⟨who,nr⟩ := pid1Call found blocked hc
  have nr230 : c.nr = 230 := by rw [nr,number]; rfl
  refine pid1EditStep inv src found blocked step shape empty rfl rfl (by simp [Task.exitWork])
    (by rw [number]; decide) ?_
  rw [outstandingChild_snoc]
  unfold childAfter
  rw [hc]
  simp [who,nr230]

/-- Only a fork result sets the outstanding child; every other PID-1 call keeps or clears it. -/
theorem childAfter_back {child : Option Tid} {e : Edge} {c : Call} (hc : e.call = some c) (nr : c.nr ≠ 57)
    {tid : Tid} (out : childAfter child e = some tid) : child = some tid := by
  unfold childAfter at out
  rw [hc] at out
  dsimp only at out
  split at out
  · exact out
  · revert out
    split
    · rename_i h _
      exact absurd h nr
    · cases child with
      | none => simp
      | some t =>
        dsimp only
        split <;> simp
    · exact id

/-- A task without a row is not alive, so the edge delivers no kill to it. -/
theorem noDeliveryOfAbsent {e : Edge} {tid : Tid} (gone : e.before.external.task? tid = none) :
    Delivery tid e = false := by
  rw [Contracts.Attempt.deliveredKill_def,Contracts.Attempt.stillAlive_def]
  simp [gone]

/-- A PID-1 resume while PID 1 is the only task retains the engine replay: no engine row exists
before or after, and every current record's next source is absent. -/
theorem pid1AloneStep {h s w answers u es} {task : Task} {entry : SyscallEntry} {wait : Wait}
    (inv : Invariant installed h s w) (src : SourceFacts h s)
    (alone : ∀ tid, tid ≠ pid1 → s.external.task? tid = none)
    (found : s.external.task? pid1 = some task) (blocked : task.phase = .blocked entry wait)
    (number : (Engine.syscallNumber entry.context).toNat ≠ 57 ∧ (Engine.syscallNumber entry.context).toNat ≠ 62 ∧
      (Engine.syscallNumber entry.context).toNat ≠ 293)
    (step : Engine.step P s (.resume pid1 answers) = .next u es) :
    EngineReplay (h ++ [⟨s,.resume pid1 answers,u,es⟩]) u := by
  have mi := src.machine
  obtain ⟨_,_,_,_,_,_,_,_,_,resumed,_,_⟩ := (KernelFrame.resume mi step).trace
  have absent (id : Tid) (ne : id ≠ pid1) : u.external.task? id = none := by
    cases row : u.external.task? id with
    | none => rfl
    | some t =>
      obtain ⟨old,prior,_⟩ := resumed.others id t ne row
      rw [alone id ne] at prior
      cases prior
  obtain ⟨_,factsU⟩ := Fields.Procs.step_resume inv mi step
  have windows := Launch.strictWindowInv_monAt installed h (fun k hk => Launch.send82Quiet_of_invariant inv k (Nat.le_of_lt hk))
  obtain ⟨c,hc⟩ := pid1Call_some (u := u) (answers := answers) (es := es) found blocked
  obtain ⟨who,nr⟩ := pid1Call found blocked hc
  have onlyCall {c' : Call} (hc' : (Edge.mk s (.resume pid1 answers) u es).call = some c') :
      c'.nr ≠ 57 ∧ c'.nr ≠ 62 ∧ c'.nr ≠ 293 := by
    rw [hc] at hc'; cases hc'; rw [nr]; exact number
  apply retainedRowsStepWith inv src.extra.replay
  · exact observe_rows _ _ (fun i q act idx => (windows.win.open_iff i q idx).mpr act)
      (fun c' hc' _ => ⟨(onlyCall hc').2.2,(onlyCall hc').1⟩)
  · intro tid out
    rw [outstandingChild_snoc] at out
    exact childAfter_back hc (onlyCall hc).1 out
  · intro tid t i ne row
    rw [absent tid ne] at row
    cases row
  · intro tid t ne row
    rw [absent tid ne] at row
    cases row
  · intro tid ne _ win
    apply ignoredCut win
    · change Option.any _ _ = false
      rw [hc]
      simp [(onlyCall hc).2.1]
    · exact noDeliveryOfAbsent (alone tid ne)
  · intro tid
    simp [executed,Id.run] <;> rfl
  · intro tid t ne row
    rw [absent tid ne] at row
    cases row
  · intro tid lo picked
    simp only [ChildSink.selected,beq_iff_eq] at picked
    subst tid
    exact absurd lo (Nat.lt_irrefl 1)
  · intro i q run joint b req weights loaded past solo rec cur launch pre source
    have lo := ((inv.endpoint.refined.attempts.processes i q rec.attempt).child run.tid rec.channels.1).1
    have other : run.tid ≠ pid1 := by intro eq; rw [eq] at lo; exact Nat.lt_irrefl 1 lo
    have keep : appendSelected run ⟨s,.resume pid1 answers,u,es⟩ = run := by
      simp [appendSelected,ChildSink.selected,Ne.symm other]
    rw [keep]
    exact ⟨past,solo,pre,absentSource (absent run.tid other) factsU.noNotification⟩

/-- S1. While another task exists, PID 1 blocks only in its release sleep or
in its `wait4` of the child. -/
def Pid1ChildWaits : Prop :=
  ∀ {h s w tid t task entry wait}, Invariant installed h s w → SourceFacts h s → tid ≠ pid1 →
    s.external.task? tid = some t → s.external.task? pid1 = some task → task.phase = .blocked entry wait →
    (∃ sl, wait = .sleep sl) ∨ ∃ tg a us, wait = .child tg a us

/-- S3 (`KernelStop.pid1_blocked_number`). The issuing number of a blocked PID-1 wait. -/
def Pid1BlockedNumber : Prop :=
  ∀ {h s t entry wait}, KernelStop h s → s.external.task? pid1 = some t → t.phase = .blocked entry wait →
    Engine.syscallNumber entry.context ∈ ([0, 1, 20, 34, 42, 61, 230] : List (BitVec 64))

/-- S2. PID 1's `wait4` resumes while a child task exists. -/
def Pid1Wait4Resume : Prop :=
  ∀ {h s w answers u es task entry tg a us}, Invariant installed h s w → SourceFacts h s →
    (∃ tid t, tid ≠ pid1 ∧ s.external.task? tid = some t) →
    s.external.task? pid1 = some task → task.phase = .blocked entry (.child tg a us) →
    Engine.step P s (.resume pid1 answers) = .next u es →
    EngineReplay (h ++ [⟨s,.resume pid1 answers,u,es⟩]) u

/-- `AdvancePid1Resume` from the waits PID 1 can be resumed from. -/
theorem advancePid1ResumeOf (waits : Pid1ChildWaits) (numbers : Pid1BlockedNumber) (wait4 : Pid1Wait4Resume) :
    AdvancePid1Resume := by
  intro h s w answers u es inv src step
  obtain ⟨_,_,task,entry,wait,_,_,found,phase,_,_,_⟩ := (KernelFrame.resume src.machine step).trace
  by_cases other : ∃ tid t, tid ≠ pid1 ∧ s.external.task? tid = some t
  · obtain ⟨tid,t,ne,row⟩ := other
    rcases waits inv src ne row found phase with ⟨sl,rfl⟩ | ⟨tg,a,us,rfl⟩
    · exact pid1SleepStep inv src found phase step
    · exact wait4 inv src ⟨tid,t,ne,row⟩ found phase step
  · have alone : ∀ tid, tid ≠ pid1 → s.external.task? tid = none := by
      intro tid ne
      cases row : s.external.task? tid with
      | none => rfl
      | some t => exact (other ⟨tid,t,ne,row⟩).elim
    have number := numbers src.extra.stop found phase
    refine pid1AloneStep inv src alone found phase ?_ step
    simp only [List.mem_cons,List.not_mem_nil,or_false] at number
    rcases number with n | n | n | n | n | n | n <;> simp [n]

/-- `AdvanceResume` from the PID-1 waits. -/
theorem advanceResumeWiredFromSource (frame : SourceImageFrame) (waits : Pid1ChildWaits) (numbers : Pid1BlockedNumber)
    (wait4 : Pid1Wait4Resume) : AdvanceResume :=
  advanceResumeOfFromSource frame (advancePid1ResumeOf waits numbers wait4)

end ProvableZdr.Gate.Proof.Extra.EngineReplay
