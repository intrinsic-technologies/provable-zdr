import ProvableZdr.Gate.Proof.Sub.PhaseWindows.ChildRowsIo

/-!
# PID 1's exact phase across the retry of a child's blocked call (`ChildRetryPhase`)

The outer retry walk is adapted from `RetryWalk.releaseOne`, `releaseMany`, `traced`,
`completed` and `preserve` (`Sub/KfFields/RetryWalk.lean`), specialised from a whole-retry
property class to PID 1's exact phase:

* before the selection, `RetryPre` carries the phase, the delivery and storage facts and the
  parent census (`Procs.ChildParents`, `Procs.InitParent`);
* the wait body runs under `ExactOff` (`ChildRowsIo.lean`) from the selection of the retried
  child, through the copied `ExactWalk.chosen`; its `wait4` case needs the caller's group to have
  no children, which the parent census gives for a child (every group but namespace init's has
  PID 1 as parent);
* after the body the selection is restored (possibly to PID 1) and the wait's files released,
  which keep the task table (`Released`).
-/

namespace ProvableZdr.Gate.Proof.Sub.PhaseWindows
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls KernelFrame Walk
open Sub.KfFields.ParentRaw (PhaseEq)

/-- What the retry carries after its wait body. -/
abbrev Released (origin k : KernelData) : Prop := PhaseEq origin k ∧ VM.NoKvm k ∧ OnlyVsockSockets k

/-- Adapted from `RetryWalk.releaseOne` (Sub/KfFields/RetryWalk.lean:494-499), for `Released`. -/
theorem releaseOne_exact {origin k u : KernelData} {file es} (h : Released origin k)
    (ran : k.releaseOpenFileCheckedE file = .ok (u,es)) : Released origin u := by
  have frame := release_checked_storage h.2.1 h.2.2 ran
  exact ⟨h.1.trans (.of_tasks frame.tasks), frame.free, frame.sockets⟩

/-- Adapted from `RetryWalk.releaseMany` (Sub/KfFields/RetryWalk.lean:501-518), for `Released`. -/
theorem releaseMany_exact {origin k u : KernelData} {files es} (h : Released origin k)
    (ran : k.releaseOpenFilesChecked files = .ok (u,es)) : Released origin u := by
  obtain ⟨fold, -⟩ := KernelData.releaseOpenFilesChecked_ok ran
  exact KernelData.releaseFold_rec (Released origin) h (fun g file v held gap e => by
    subst e
    exact releaseOne_exact (es := KernelData.releaseOutputs g (g.releaseOpenFile file)) held
      (by rw [KernelData.releaseOpenFileCheckedE_of_gap gap]; rfl)) fold

/-- What the retry carries before the selection of the retried task. -/
structure RetryPre (origin k : KernelData) : Prop where
  same : PhaseEq origin k
  ready : Files.DeliveryReady k
  free : VM.NoKvm k
  sockets : OnlyVsockSockets k
  parents : Procs.ChildParents k
  initParent : Procs.InitParent k

/-- Adapted from `RetryWalk.traced` (Sub/KfFields/RetryWalk.lean:520-541): a child's retry keeps PID 1's
phase exactly. -/
theorem traced_exact {origin k u : KernelData} {tid t e w} (h : RetryPre origin k) (gate : GateWait w)
    (row : k.task? tid = some t) (child : tid ≠ pid1) (off : t.process ≠ .namespaceInit)
    (trace : Resume.RetryTrace k u tid t e w) : Released origin u := by
  cases trace with
  | @intro op c mid out committed es pick src ran rec release =>
    have sel : ExactWalk.State (ExactOff origin) {k with current := some tid} :=
      ⟨⟨h.same, fun eq => child (Option.some.inj eq)⟩, ⟨h.ready.root, h.ready.init, h.ready.actions⟩,
        ⟨h.free.files, h.free.vms⟩, h.sockets⟩
    have initial : ExactWalk.State (ExactOff origin) c.kernel := by
      rw [src]; exact ExactWalk.started sel row
    have parents : Procs.ChildParents c.kernel := by
      rw [src]; intro pid g found other; exact h.parents pid g found other
    have initParent : Procs.InitParent c.kernel := by
      rw [src]; intro g found; exact h.initParent g found
    have callerOff : ∀ t', c.kernel.currentTask? = some t' → t'.process ≠ .namespaceInit := by
      rw [src]
      intro t' cur
      have now : (Resume.started k tid t e).currentTask? = some {t with phase := .syscall e} := by
        simp [KernelData.currentTask?, Resume.started, task?_setTask]
      rw [now] at cur
      cases cur
      exact off
    have acted := ExactWalk.chosen gate pick initial parents initParent callerOff ran
    have done_ := ExactWalk.recorded acted rec
    exact releaseMany_exact (k := {committed with current := Resume.restoredSelection k committed out})
      ⟨done_.1.same, ⟨done_.2.2.1.files, done_.2.2.1.vms⟩, done_.2.2.2⟩ release

/-- Adapted from `RetryWalk.completed` (Sub/KfFields/RetryWalk.lean:543-562), for PID 1's exact phase. -/
theorem completed_exact {origin : KernelData} {tid : Tid} {c last : Context} {v} (h : RetryPre origin c.kernel)
    (child : tid ≠ pid1) (off : ∀ t, c.kernel.task? tid = some t → t.process ≠ .namespaceInit)
    (waits : ∀ t e w, c.kernel.task? tid = some t → t.phase = .blocked e w → GateWait w)
    (ran : (withDriverReleaseOnCompletion tid (resumeStep tid)).run c = .ok (v,last)) :
    PhaseEq origin last.kernel := by
  unfold withDriverReleaseOnCompletion at ran
  have tail := Transfers.run_get_bind ran
  split at tail
  rotate_left
  · cases tail
  obtain ⟨value,mid,act,tail⟩ := run_bind_ok tail
  obtain ⟨t,e,w,found,phase,_,_,trace⟩ := Resume.resumeStep_trace h.ready h.sockets waits act
  have done_ := traced_exact h (waits _ _ _ found phase) found child (off t found) trace
  have tail := Transfers.run_get_bind tail
  split at tail
  · obtain ⟨_,next,sweep,fin⟩ := run_bind_ok tail
    cases fin
    change Kvm.releaseUnheld _ mid = .ok (_,_) at sweep
    rw [VM.releaseUnheld_run_of_allKvmReferenced _ _ done_.2.1.allKvmReferenced] at sweep
    cases sweep; exact done_.1
  · cases tail; exact done_.1

/-- Adapted from `RetryWalk.preserve` (Sub/KfFields/RetryWalk.lean:565-580): the retry of a child's
blocked call keeps PID 1's phase exactly. -/
theorem retry_exact {s u : KernelState} {tid answers es} (mi : MachineInv s) (child : tid ≠ pid1)
    (step : Engine.step P s (.resume tid answers) = .next u es) : PhaseEq s.external u.external := by
  obtain ⟨r, ran, rfl⟩ := Resume.resume_cases step
  change PhaseEq s.external r.kernel
  obtain ⟨_,last,body,kernel⟩ := Resume.run_value ran
  rw [kernel]
  obtain ⟨_, facts⟩ := mi.procs
  unfold Syscalls.resume at body
  apply stack_retries (Q := fun _ k => PhaseEq s.external k) _ body
  intro c last value grows action
  have ctx := grows.induct_state (A := RetryPre s.external)
    ⟨rfl, Files.DeliveryReady.of_process mi.pid1.pid1Process mi.defaultActions, mi.pid1.noKvm, mi.sockets,
      facts.parents, facts.initParent⟩ (by
      intro k id start count region upper h
      unfold StackGrowth.grow; split <;>
        exact ⟨h.same, ⟨h.ready.root,h.ready.init,h.ready.actions⟩,⟨h.free.files,h.free.vms⟩,h.sockets,
          h.parents, h.initParent⟩)
  have off : ∀ t, c.kernel.task? tid = some t → t.process ≠ .namespaceInit := by
    intro t found
    have found0 : s.external.task? tid = some t := by
      first
        | simpa only [KernelData.task?, grows.quiet.tasks] using found
        | simpa only [KernelData.task?, ← grows.quiet.tasks] using found
    rw [facts.leaders tid t found0]
    intro eq
    exact child (congrArg ProcessId.leaderTid eq)
  exact completed_exact ctx child off ((facts.waits.of_tasks grows.quiet.tasks) tid) action

/-- `ChildRetryPhase` is closed. -/
theorem childRetryPhase : ChildRetryPhase := fun _ mi child step => retry_exact mi child step

/-- `ChildRowsPhase` from namespace init's empty signal table alone. -/
theorem childRowsPhase_of_init
    (initEmpty : ∀ {h : List Edge} {s : KernelState} {w : Cursor}, Invariant installed h s w →
      Sub.MTruncate.Survive.InitActionsEmpty s.external) : ChildRowsPhase :=
  childRowsPhase_of_retry initEmpty childRetryPhase

end ProvableZdr.Gate.Proof.Sub.PhaseWindows
