import ProvableZdr.Gate.Proof.Machine.Extra

/-! # One edge of the child's attempt after its fork (`KillStep`)

The per-edge obligation `ExecLive.lean` walks along a child's attempt. A child is *marked* when,
unless absent or exiting, it has its shared-signal wake set and a SIGKILL queued in its group: its
next delivery takes the SIGKILL. `KillStep e t` says the edge keeps a marked child marked, marks
the child where its group exit is committed, and marks it at PID 1's `kill` of the live child.
`KillFrame` asks it of every accepted edge from a held source whose child is a present
gate copy. -/

namespace ProvableZdr.Gate.Proof.KfSigkill
open Spec Spec.Gate LinuxUser LinuxUserProofs

set_option quotPrecheck false
local notation "KillCall" => privconst% ProvableZdr.Spec.Gate.Projection ProvableZdr.Spec.Gate.killCall
local notation "Alive" => privconst% ProvableZdr.Spec.Gate.Projection ProvableZdr.Spec.Gate.stillAlive

/-- The committed exit status of `t`'s thread group, if any. -/
def groupExitOf (k : KernelData) (t : Tid) : Option ExitStatus :=
  (k.process? t.toProcessId).bind Process.groupExit

/-- Task `t`, unless absent or exiting, has its shared-signal wake set and a SIGKILL queued in
its group. -/
def Marked (k : KernelData) (t : Tid) : Prop :=
  ∀ task, k.task? t = some task → task.exitWork = none →
    task.sharedSignalWake = true ∧
      ∃ p, k.process? task.process = some p ∧ ∃ i ∈ p.sharedPending, i.number = Signal.SIGKILL

/-- One edge of the child's attempt after its fork. -/
structure KillStep (e : Edge) (t : Tid) : Prop where
  /-- A marked child stays marked (delivery of the queued SIGKILL makes it exit). -/
  marked : Marked e.before.external t → Marked e.after.external t
  /-- A group exit committed on this edge leaves the child exiting, or marked. -/
  commit : groupExitOf e.before.external t = none → (groupExitOf e.after.external t).isSome = true →
    Marked e.after.external t
  /-- PID 1's `kill` of the live child marks it. -/
  kill : KillCall t e = true → Alive t e.before = true → Marked e.after.external t

/-- SIGKILL keeps its default disposition in every group. Boot and exec never ignore an
unblockable signal (`Process.afterExec`), `rt_sigaction` refuses to change one, and fork copies the
parent's table; no other step writes a disposition. -/
def SigkillDfl (k : KernelData) : Prop :=
  ∀ pid p, k.process? pid = some p → (p.action Signal.SIGKILL).handler = Signal.SIG_DFL

/-- Boot leaves SIGKILL at its default disposition. -/
def SigkillDflBoot : Prop :=
  ∀ {b s}, sBoot installed gateElf b = some s → SigkillDfl s.external

/-- Every accepted step from a reached source keeps `SigkillDfl` (the analogue of
`Fields.DefaultActions.step_*`). -/
def SigkillDflStep : Prop :=
  ∀ {h s w d u es}, Invariant installed h s w → MachineInv s → SigkillDfl s.external →
    Engine.step P s d = .next u es → SigkillDfl u.external

/-- Every accepted edge from a held source whose child `tid` is a present gate copy is a
`KillStep` for it. Proved as `killFrame` (`ExecLiveAssembly.lean`). -/
def KillFrame : Prop :=
  ∀ {h s w d u es tid}, Invariant installed h s w → Held h s → (∀ e ∈ h, MachineInv e.before) →
    SigkillDfl s.external → tid ≠ pid1 →
    (s.external.task? tid).isSome = true → childExecutable s tid ≠ some 4 →
    Engine.step P s d = .next u es → KillStep ⟨s,d,u,es⟩ tid


/-- A frame that keeps every task's and process's signal view keeps a marked child marked. -/
theorem Marked.of_setter {k u : KernelData} {t : Tid} (frame : SetterFrame k u) (old : Marked k t) :
    Marked u t := by
  intro task found live
  have same := frame.tasks t
  cases prev : k.task? t with
  | none => simp [found, prev] at same
  | some before =>
    have view : taskSignalView task = taskSignalView before := by simpa [found, prev] using same
    have proc : task.process = before.process := congrArg (fun v => v.1) view
    have work : task.exitWork = before.exitWork := congrArg (fun v => v.2.1) view
    have wake : task.sharedSignalWake = before.sharedSignalWake := congrArg (fun v => v.2.2.2.1) view
    obtain ⟨w, p, at_, i, mem, kill⟩ := old before prev (work ▸ live)
    refine ⟨wake.trans w, ?_⟩
    have pv := frame.processes before.process
    rw [at_] at pv
    cases now : u.process? before.process with
    | none => simp [now] at pv
    | some q =>
      have qv : processSignalView q = processSignalView p := by simpa [now] using pv
      have queue : q.sharedPending = p.sharedPending := congrArg (fun v => v.1) qv
      exact ⟨q, proc ▸ now, i, queue ▸ mem, kill⟩

/-- Such a frame keeps the committed group exit of every group. -/
theorem groupExitOf_of_setter {k u : KernelData} (frame : SetterFrame k u) (t : Tid) :
    groupExitOf u t = groupExitOf k t := by
  have pv := frame.processes t.toProcessId
  unfold groupExitOf
  cases hu : u.process? t.toProcessId <;> cases hk : k.process? t.toProcessId <;> simp_all
  rename_i a b
  exact congrArg (fun v => v.2.1) pv

/-- A frame that keeps every signal view is a kill step for an edge with no PID-1 `kill`. -/
theorem KillStep.of_setter {e : Edge} {t : Tid} (frame : SetterFrame e.before.external e.after.external)
    (noKill : KillCall t e = false) : KillStep e t where
  marked := Marked.of_setter frame
  commit before after := by
    rw [groupExitOf_of_setter frame, before] at after
    cases after
  kill hit := by rw [noKill] at hit; cases hit


/-- `KillStep` without the kill clause, between two kernels: a marked child stays marked and a
group exit committed in between marks the child. It composes, so a step can be walked one update
at a time. -/
structure KillKeep (k u : KernelData) (t : Tid) : Prop where
  marked : Marked k t → Marked u t
  commit : groupExitOf k t = none → (groupExitOf u t).isSome = true → Marked u t

theorem KillKeep.refl (k : KernelData) (t : Tid) : KillKeep k k t :=
  ⟨id, fun none_ some_ => by rw [none_] at some_; cases some_⟩

theorem KillKeep.trans {k m u : KernelData} {t : Tid} (a : KillKeep k m t) (b : KillKeep m u t) :
    KillKeep k u t where
  marked old := b.marked (a.marked old)
  commit none_ some_ := by
    cases mid : groupExitOf m t with
    | none => exact b.commit mid some_
    | some _ => exact b.marked (a.commit none_ (by simp [mid]))

theorem KillKeep.of_setter {k u : KernelData} {t : Tid} (frame : SetterFrame k u) : KillKeep k u t where
  marked := Marked.of_setter frame
  commit before after := by
    rw [groupExitOf_of_setter frame, before] at after
    cases after

/-- A kill step from its two kernels, on an edge that is not PID 1's `kill` of `t`. -/
theorem KillStep.of_keep {e : Edge} {t : Tid} (keep : KillKeep e.before.external e.after.external t)
    (noKill : KillCall t e = false) : KillStep e t where
  marked := keep.marked
  commit := keep.commit
  kill hit := by rw [noKill] at hit; cases hit

end ProvableZdr.Gate.Proof.KfSigkill
