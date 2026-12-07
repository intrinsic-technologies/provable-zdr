import ProvableZdr.Gate.Proof.Machine.Fields.ProcsRetryRows
import ProvableZdr.Gate.Proof.Machine.Fields.ProcsRetryReap
import ProvableZdr.Gate.Proof.Machine.ProcessWaitScan

namespace ProvableZdr.Gate.Proof.Procs.Retry
open Spec Spec.Gate LinuxUser LinuxUser.Syscalls LinuxUserProofs Transfers

/-- These are the fields of a retry body that can return or re-block without
terminating the caller. The scheduler selection is temporarily borrowed by the caller. -/
structure State (sel : Option Tid) (tid : Tid) (child : Option Tid) (k : KernelData) : Prop where
  facts : Facts {k with current := sel} child
  active : k.current = some tid
  free : VM.NoKvm k

theorem state_started {k : KernelData} {tid task entry wait child}
    (old : Facts k child) (free : VM.NoKvm k) (row : k.task? tid = some task)
    (phase : task.phase = .blocked entry wait) (off : k.current ≠ some tid) :
    State k.current tid child (Resume.started k tid task entry) :=
  ⟨started_facts old row phase off, rfl, ⟨free.files, free.vms⟩⟩

/-- The resumed task of a started kernel is selected, not exiting and not in `exec`. -/
private theorem started_live {g : KernelData} {tid task entry} :
    (∀ t, (Resume.started g tid task entry).currentTask? = some t → t.exitWork = none) ∧
      ∀ t, (Resume.started g tid task entry).task? tid = some t → t.phase ≠ .exec := by
  have row : (Resume.started g tid task entry).task? tid = some {task with phase := .syscall entry} := by
    simp [Resume.started, task?_setTask]
  refine ⟨fun t got => ?_, fun t got => ?_⟩
  · have cur : (Resume.started g tid task entry).current = some tid := rfl
    rw [KernelData.currentTask?, cur, Option.bind_some, row] at got
    cases got
    rfl
  · rw [row] at got
    cases got
    intro bad
    cases bad

private theorem wait_record {k u mid committed : KernelData} {tid entry target status usage out es child}
    (st : State k.current tid child mid) (off : k.current ≠ some tid)
    (rec : Resume.Recorded (.child target status usage) entry mid out committed)
    (normal : (∃ value, out = .returns value) ∨ out = .blocked)
    (live : ∀ value, out = .returns value →
      (∀ t, mid.currentTask? = some t → t.exitWork = none) ∧
        ∀ t, mid.task? tid = some t → t.phase ≠ .exec)
    (released : (let final := {committed with current := Resume.restoredSelection k committed out}
      final.releaseOpenFilesChecked ((Wait.child target status usage).releaseOrder final.openFileHeld)) =
        .ok (u, es)) : Facts u child ∧ VM.NoKvm u := by
  rcases normal with ⟨v, rfl⟩ | rfl
  · obtain ⟨alive, notExec⟩ := live v rfl
    cases released
    refine ⟨record_return st.facts off st.active rec alive notExec, ?_⟩
    cases rec
    exact ⟨st.free.files, st.free.vms⟩
  · cases rec
    cases released
    exact ⟨st.facts, ⟨st.free.files, st.free.vms⟩⟩

private theorem stale_run {ctx mid : Context} {status usage value}
    (ran : (Wait4.resume .stalePid status usage).run ctx = .ok (value, mid)) :
    value = .returns Errno.ECHILD.result ∧ mid.kernel = ctx.kernel := by
  unfold Wait4.resume at ran
  rw [Contracts.Attempt.doWait_def] at ran
  obtain ⟨_, c, got, tail⟩ := run_bind_ok (a := getCurrentTask) ran
  obtain ⟨rfl, _⟩ := Contracts.Attempt.getCurrentTask_run got
  have tail := run_get_bind tail
  cases tail
  exact ⟨rfl, rfl⟩

private theorem State.memory {k u : KernelData} {sel tid child} (st : State sel tid child k)
    (frame : MemoryFrame k u) : State sel tid child u := by
  cases frame with
  | update spaces backing time keys =>
    exact ⟨(MemoryFrame.update (k := {k with current := sel}) spaces backing time keys).holds st.facts,
      st.active, ⟨st.free.files, st.free.vms⟩⟩

/-- A memory frame keeps the pending execs. -/
private theorem memory_execs {k u : KernelData} (frame : MemoryFrame k u) :
    u.pendingExecs = k.pendingExecs := by
  cases frame
  rfl

private theorem wait_body {ctx last : Context} {target status usage out sel tid child task entry}
    (h : HandlerState child {ctx.kernel with current := sel})
    (active : ctx.kernel.current = some tid) (off : sel ≠ some tid)
    (hit : ctx.kernel.task? tid = some task) (calling : task.phase = .syscall entry)
    (ran : (Wait4.resume target status usage).run ctx = .ok (out, last)) :
    ((∃ value, out = .returns value) ∨ out = .blocked) ∧ State sel tid child last.kernel ∧
      last.kernel.pendingExecs = ctx.kernel.pendingExecs := by
  have st : State sel tid child ctx.kernel := ⟨h.facts, active, ⟨h.noKvm.files, h.noKvm.vms⟩⟩
  cases WaitCall.scan ran with
  | unchanged v same => exact ⟨.inl ⟨_, rfl⟩, same ▸ st, by rw [same]⟩
  | parked blockRun =>
    obtain ⟨rfl, ok, cur⟩ := reblock (reason := .child target status usage) st.facts off active rfl trivial blockRun
    obtain ⟨_, _, _, _, _, _, _, kernel⟩ := Contracts.Attempt.block_run_frame blockRun
    exact ⟨.inr rfl, ⟨ok, cur, kernel ▸ ⟨st.free.files, st.free.vms⟩⟩, by rw [kernel]; rfl⟩
  | reaped v caller id g account callerRow found parent died copies =>
    have eq : caller = task := Option.some.inj (callerRow.symm.trans (by
      simpa only [KernelData.currentTask?, active, Option.bind_some] using hit))
    subst caller
    have other := WaitCall.nonInit (k := ctx.kernel) h.facts.initParent found parent
    have reaped := reap_account h hit calling found died other account
    refine ⟨.inl ⟨_, rfl⟩, State.memory ?_ copies, (memory_execs copies).trans rfl⟩
    exact ⟨reaped, active, ⟨st.free.files, st.free.vms⟩⟩

/-- Any accepted wait4 retry preserves the process field, including a successful
reap followed by a status fault or a short resource-usage copy. -/
theorem resume_wait4 {k : KernelData} {tid task entry target status usage answers cpu r child}
    (old : Facts k child) (free : VM.NoKvm k) (ready : Files.DeliveryReady k)
    (empty : k.pendingExecs.isEmpty = true) (sockets : OnlyVsockSockets k)
    (found : k.task? tid = some task) (blocked : task.phase = .blocked entry (.child target status usage))
    (ran : Syscalls.run k answers (resume tid) cpu = .ok r) : Facts r.kernel child := by
  apply of_trace old free ready sockets found blocked _ ran
  rintro g u prior noKvm safe vsock row off execs trace
  cases trace with
  | @intro body c mid out committed es chosen source acted rec released =>
    have st := state_started prior noKvm row blocked off
    have cur : c.kernel.current = some tid := source ▸ rfl
    have hit : c.kernel.task? tid = some {task with phase := .syscall entry} := by
      rw [source]; simp [Resume.started, task?_setTask]
    cases chosen with
    | signal selected => cases selected
    | interrupt selected =>
      cases selected
      cases acted
      exact wait_record (source ▸ st) off rec (.inl ⟨_, rfl⟩)
        (fun _ _ => by rw [source]; exact started_live) released
    | retry selected =>
      cases selected
      have working : HandlerState child {c.kernel with current := g.current} := by
        rw [source]
        refine ⟨st.facts, ⟨noKvm.files, noKvm.vms⟩, ⟨safe.root, ?_, safe.actions⟩, execs ▸ empty⟩
        change ((Resume.started g tid task entry).task? pid1).map Task.process = _
        simp only [Resume.started, task?_setTask]
        split
        · subst tid
          have init := safe.init
          rw [row] at init
          exact init
        · exact safe.init
      obtain ⟨normal, after, execsKept⟩ := wait_body working cur off hit rfl acted
      have live : ∀ value, out = .returns value →
          (∀ t, mid.kernel.currentTask? = some t → t.exitWork = none) ∧
            ∀ t, mid.kernel.task? tid = some t → t.phase ≠ .exec := by
        rintro value rfl
        refine ⟨LinuxLemmas.ResumeCurrent.returns_live (tid := tid) (task := task) (entry := entry)
          (wait := .child target status usage) trivial
          (.inr (.inl rfl)) (by rw [source]; exact started_live.1) acted, fun t got => ?_⟩
        have emptyMid : mid.kernel.pendingExecs.isEmpty = true := by
          rw [execsKept]
          exact working.empty
        exact Facts.noExec_of_empty after.facts emptyMid got
      exact wait_record after off rec normal live released

end ProvableZdr.Gate.Proof.Procs.Retry
