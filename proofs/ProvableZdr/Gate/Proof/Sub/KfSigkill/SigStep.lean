import ProvableZdr.Gate.Proof.ProcFrames
import ProvableZdr.Gate.Contracts.Coverage.BlockedWait

/-! # Signals queued to other tasks, across one kernel step

`SigStep owner k u` relates two kernels of one step taken on behalf of `owner` (the caller of a
reply, or the task a resume, schedule or run decision acts for). For tasks other than PID 1:
- each pending signal at `u` was pending at `k`, or is a SIGKILL whose group has committed its
  exit, or is a signal other than SIGKILL queued on the owner itself (its SIGPIPE, or the
  SIGXFSZ of a write at the file-size limit). A new SIGKILL entry is exactly
  `Signal.Info.unqueued Signal.SIGKILL`, the only entry `SendSignal.queueEntry` gives SIGKILL;
- the same holds for shared queues and the shared-signal wake.
- Every task other than the owner keeps its mask and every wait it is in, except that reaping a
  child turns a wait for that child into a wait for a stale PID (`WaitBefore`).
- A committed group exit keeps its status while its group exists, and tasks keep their process
  and group.
- `Ranged` (every signal number in 1..127 and every exit status in `StatusRange`) is preserved.

It is closed under composition (`SigStep.trans`), so a handler is walked one update at a time
through `SigStep.Action`. -/

namespace ProvableZdr.Gate.Proof.KfSigkill
open Spec Spec.Gate LinuxUser LinuxUser.Syscalls LinuxUserProofs

/-- A signal number Linux can queue. -/
def SignalRange (n : Nat) : Prop := 0 < n ∧ n < 128

/-- Every queued signal number and every recorded exit status of a kernel is in range. -/
structure Ranged (k : KernelData) : Prop where
  pending : ∀ q t, k.task? q = some t → ∀ i ∈ t.pendingSignals, SignalRange i.number
  work : ∀ q t w, k.task? q = some t → t.exitWork = some w → Contracts.Attempt.StatusRange w.status
  shared : ∀ pid p, k.process? pid = some p → ∀ i ∈ p.sharedPending, SignalRange i.number
  group : ∀ pid p st, k.process? pid = some p → p.groupExit = some st → Contracts.Attempt.StatusRange st
  leader : ∀ pid p st, k.process? pid = some p → p.leaderExitStatus = some st →
    Contracts.Attempt.StatusRange st

/-- The group `pid` has committed its exit status. -/
def KilledAt (k : KernelData) (pid : ProcessId) : Prop :=
  ∃ st, (k.process? pid).bind Process.groupExit = some st

/-- A wait of `q` at a later kernel, read back at `k`: the same wait, or a wait for one child
that reaping (`KernelData.reapProcess`) has since turned into a wait for a stale PID. -/
def WaitBefore (k : KernelData) (q : Tid) (e : SyscallEntry) (w : Wait) : Prop :=
  Coverage.WaitingAt k q e w ∨ ∃ c status usage, w = .child .stalePid status usage ∧
    Coverage.WaitingAt k q e (.child (.pid c) status usage)

theorem WaitBefore.back {k m : KernelData} {q : Tid} {e : SyscallEntry} {w : Wait}
    (step : ∀ w, Coverage.WaitingAt m q e w → WaitBefore k q e w) (h : WaitBefore m q e w) :
    WaitBefore k q e w := by
  rcases h with h | ⟨c, st, us, rfl, h⟩
  · exact step _ h
  · rcases step _ h with h' | ⟨c', st', us', eq, _⟩
    · exact .inr ⟨c, st, us, rfl, h'⟩
    · cases eq

/-- The signal fields of every task other than PID 1 across one step on behalf of `owner`. -/
structure SigStep (owner : Tid) (k u : KernelData) : Prop where
  pending : ∀ q t, q ≠ pid1 → u.task? q = some t → ∀ i ∈ t.pendingSignals,
    (∃ old, k.task? q = some old ∧ i ∈ old.pendingSignals) ∨
    (i = Signal.Info.unqueued Signal.SIGKILL ∧ KilledAt u t.process) ∨ (q = owner ∧ i.number ≠ Signal.SIGKILL)
  shared : ∀ pid p, pid ≠ .namespaceInit → u.process? pid = some p → ∀ i ∈ p.sharedPending,
    (∃ old, k.process? pid = some old ∧ i ∈ old.sharedPending) ∨
    (i = Signal.Info.unqueued Signal.SIGKILL ∧ KilledAt u pid)
  wake : ∀ q t, q ≠ pid1 → u.task? q = some t → t.sharedSignalWake = true →
    (∃ old, k.task? q = some old ∧ old.sharedSignalWake = true) ∨ KilledAt u t.process ∨ q = owner
  mask : ∀ q t old, q ≠ owner → u.task? q = some t → k.task? q = some old →
    t.blockedSignals = old.blockedSignals
  waits : ∀ q e w, q ≠ owner → Coverage.WaitingAt u q e w → WaitBefore k q e w
  /-- A committed group exit keeps its status while the group exists. -/
  decided : ∀ pid st, (k.process? pid).bind Process.groupExit = some st →
    (u.process? pid).isSome → (u.process? pid).bind Process.groupExit = some st
  process : ∀ q t old, u.task? q = some t → k.task? q = some old → t.process = old.process
  /-- A surviving task keeps its group, if the group existed. -/
  group : ∀ q t old, u.task? q = some t → k.task? q = some old →
    (k.process? old.process).isSome → (u.process? t.process).isSome
  /-- Exit work is never dropped from a surviving task. -/
  exiting : ∀ q t old, u.task? q = some t → k.task? q = some old →
    old.exitWork.isSome = true → t.exitWork.isSome = true
  ranged : Ranged k → Ranged u
  /-- No task or group is created (fork edges are stated separately). -/
  back : ∀ q, (u.task? q).isSome → (k.task? q).isSome
  backGroup : ∀ pid, (u.process? pid).isSome → (k.process? pid).isSome

/-- `SigStep` without its range part. Composite steps build the frame part and the range part
separately, so a range fact needed by a later update can come from the start kernel. -/
structure SigCore (owner : Tid) (k u : KernelData) : Prop where
  pending : ∀ q t, q ≠ pid1 → u.task? q = some t → ∀ i ∈ t.pendingSignals,
    (∃ old, k.task? q = some old ∧ i ∈ old.pendingSignals) ∨
    (i = Signal.Info.unqueued Signal.SIGKILL ∧ KilledAt u t.process) ∨ (q = owner ∧ i.number ≠ Signal.SIGKILL)
  shared : ∀ pid p, pid ≠ .namespaceInit → u.process? pid = some p → ∀ i ∈ p.sharedPending,
    (∃ old, k.process? pid = some old ∧ i ∈ old.sharedPending) ∨
    (i = Signal.Info.unqueued Signal.SIGKILL ∧ KilledAt u pid)
  wake : ∀ q t, q ≠ pid1 → u.task? q = some t → t.sharedSignalWake = true →
    (∃ old, k.task? q = some old ∧ old.sharedSignalWake = true) ∨ KilledAt u t.process ∨ q = owner
  mask : ∀ q t old, q ≠ owner → u.task? q = some t → k.task? q = some old →
    t.blockedSignals = old.blockedSignals
  waits : ∀ q e w, q ≠ owner → Coverage.WaitingAt u q e w → WaitBefore k q e w
  decided : ∀ pid st, (k.process? pid).bind Process.groupExit = some st →
    (u.process? pid).isSome → (u.process? pid).bind Process.groupExit = some st
  process : ∀ q t old, u.task? q = some t → k.task? q = some old → t.process = old.process
  group : ∀ q t old, u.task? q = some t → k.task? q = some old →
    (k.process? old.process).isSome → (u.process? t.process).isSome
  /-- Exit work is never dropped from a surviving task. -/
  exiting : ∀ q t old, u.task? q = some t → k.task? q = some old →
    old.exitWork.isSome = true → t.exitWork.isSome = true
  back : ∀ q, (u.task? q).isSome → (k.task? q).isSome
  backGroup : ∀ pid, (u.process? pid).isSome → (k.process? pid).isSome

theorem SigStep.core {owner : Tid} {k u : KernelData} (h : SigStep owner k u) : SigCore owner k u :=
  ⟨h.pending, h.shared, h.wake, h.mask, h.waits, h.decided, h.process, h.group, h.exiting, h.back,
    h.backGroup⟩

theorem SigStep.ofCore {owner : Tid} {k u : KernelData} (c : SigCore owner k u) (r : Ranged k → Ranged u) :
    SigStep owner k u :=
  ⟨c.pending, c.shared, c.wake, c.mask, c.waits, c.decided, c.process, c.group, c.exiting, r, c.back,
    c.backGroup⟩


namespace SigStep

theorem killed_present {k : KernelData} {pid : ProcessId} (h : KilledAt k pid) : (k.process? pid).isSome := by
  obtain ⟨c, hc⟩ := h
  cases hp : k.process? pid with
  | none => simp [hp] at hc
  | some _ => rfl

theorem refl (owner : Tid) (k : KernelData) : SigStep owner k k where
  pending q t _ found i mem := .inl ⟨t, found, mem⟩
  shared pid p _ found i mem := .inl ⟨p, found, mem⟩
  wake q t _ found w := .inl ⟨t, found, w⟩
  mask q t old _ found was := by rw [found] at was; cases was; rfl
  waits _ _ _ _ h := .inl h
  decided _ _ h _ := h
  process q t old found was := by rw [found] at was; cases was; rfl
  group q t old found was h := by rw [found] at was; cases was; exact h
  exiting q t old found was h := by rw [found] at was; cases was; exact h
  ranged := id
  back _ h := h
  backGroup _ h := h

/-- A committed SIGKILL at the middle kernel stays committed for a task surviving to the end. -/
theorem killed_forward {owner : Tid} {a b : KernelData} (ab : SigStep owner a b) {q : Tid} {t mid : Task}
    (found : b.task? q = some t) (was : a.task? q = some mid) (h : KilledAt a mid.process) :
    KilledAt b t.process := by
  have proc := ab.process q t mid found was
  have present := ab.group q t mid found was (killed_present h)
  obtain ⟨c, hc⟩ := h
  rw [proc] at present ⊢
  exact ⟨c, ab.decided _ c hc present⟩

theorem trans {owner : Tid} {a b c : KernelData} (ab : SigStep owner a b) (bc : SigStep owner b c) :
    SigStep owner a c where
  pending q t ne found i mem := by
    rcases bc.pending q t ne found i mem with ⟨mid, was, m⟩ | kill | pipe
    · rcases ab.pending q mid ne was i m with old | ⟨n, k⟩ | pipe
      · exact .inl old
      · exact .inr (.inl ⟨n, bc.killed_forward found was k⟩)
      · exact .inr (.inr pipe)
    · exact .inr (.inl kill)
    · exact .inr (.inr pipe)
  shared pid p ne found i mem := by
    rcases bc.shared pid p ne found i mem with ⟨mid, was, m⟩ | kill
    · rcases ab.shared pid mid ne was i m with old | ⟨n, cc, k⟩
      · exact .inl old
      · refine .inr ⟨n, cc, bc.decided pid cc k (by simp [found])⟩
    · exact .inr kill
  wake q t ne found w := by
    rcases bc.wake q t ne found w with ⟨mid, was, m⟩ | kill | own
    · rcases ab.wake q mid ne was m with old | k | own
      · exact .inl old
      · exact .inr (.inl (bc.killed_forward found was k))
      · exact .inr (.inr own)
    · exact .inr (.inl kill)
    · exact .inr (.inr own)
  mask q t old ne found was := by
    obtain ⟨m, mid⟩ := Option.isSome_iff_exists.mp (bc.back q (by simp [found]))
    exact (bc.mask q t m ne found mid).trans (ab.mask q m old ne mid was)
  waits q e w ne h := WaitBefore.back (fun w' h' => ab.waits q e w' ne h') (bc.waits q e w ne h)
  decided pid cc h present :=
    bc.decided pid cc (ab.decided pid cc h (bc.backGroup pid present)) present
  process q t old found was := by
    obtain ⟨m, mid⟩ := Option.isSome_iff_exists.mp (bc.back q (by simp [found]))
    exact (bc.process q t m found mid).trans (ab.process q m old mid was)
  group q t old found was h := by
    obtain ⟨m, mid⟩ := Option.isSome_iff_exists.mp (bc.back q (by simp [found]))
    exact bc.group q t m found mid (ab.group q m old mid was h)
  exiting q t old found was h := by
    obtain ⟨m, mid⟩ := Option.isSome_iff_exists.mp (bc.back q (by simp [found]))
    exact bc.exiting q t m found mid (ab.exiting q m old mid was h)
  ranged := fun r => bc.ranged (ab.ranged r)
  back q h := ab.back q (bc.back q h)
  backGroup pid h := ab.backGroup pid (bc.backGroup pid h)

end SigStep

theorem SigCore.refl (owner : Tid) (k : KernelData) : SigCore owner k k := (SigStep.refl owner k).core

theorem SigCore.killed_forward {owner : Tid} {a b : KernelData} (ab : SigCore owner a b) {q : Tid} {t mid : Task}
    (found : b.task? q = some t) (was : a.task? q = some mid) (h : KilledAt a mid.process) :
    KilledAt b t.process := by
  have proc := ab.process q t mid found was
  have present := ab.group q t mid found was (SigStep.killed_present h)
  obtain ⟨c, hc⟩ := h
  rw [proc] at present ⊢
  exact ⟨c, ab.decided _ c hc present⟩

theorem SigCore.trans {owner : Tid} {a b c : KernelData} (ab : SigCore owner a b) (bc : SigCore owner b c) :
    SigCore owner a c where
  pending q t ne found i mem := by
    rcases bc.pending q t ne found i mem with ⟨mid, was, m⟩ | kill | pipe
    · rcases ab.pending q mid ne was i m with old | ⟨n, k⟩ | pipe
      · exact .inl old
      · exact .inr (.inl ⟨n, bc.killed_forward found was k⟩)
      · exact .inr (.inr pipe)
    · exact .inr (.inl kill)
    · exact .inr (.inr pipe)
  shared pid p ne found i mem := by
    rcases bc.shared pid p ne found i mem with ⟨mid, was, m⟩ | kill
    · rcases ab.shared pid mid ne was i m with old | ⟨n, cc, k⟩
      · exact .inl old
      · refine .inr ⟨n, cc, bc.decided pid cc k (by simp [found])⟩
    · exact .inr kill
  wake q t ne found w := by
    rcases bc.wake q t ne found w with ⟨mid, was, m⟩ | kill | own
    · rcases ab.wake q mid ne was m with old | k | own
      · exact .inl old
      · exact .inr (.inl (bc.killed_forward found was k))
      · exact .inr (.inr own)
    · exact .inr (.inl kill)
    · exact .inr (.inr own)
  mask q t old ne found was := by
    obtain ⟨m, mid⟩ := Option.isSome_iff_exists.mp (bc.back q (by simp [found]))
    exact (bc.mask q t m ne found mid).trans (ab.mask q m old ne mid was)
  waits q e w ne h := WaitBefore.back (fun w' h' => ab.waits q e w' ne h') (bc.waits q e w ne h)
  decided pid cc h present :=
    bc.decided pid cc (ab.decided pid cc h (bc.backGroup pid present)) present
  process q t old found was := by
    obtain ⟨m, mid⟩ := Option.isSome_iff_exists.mp (bc.back q (by simp [found]))
    exact (bc.process q t m found mid).trans (ab.process q m old mid was)
  group q t old found was h := by
    obtain ⟨m, mid⟩ := Option.isSome_iff_exists.mp (bc.back q (by simp [found]))
    exact bc.group q t m found mid (ab.group q m old mid was h)
  exiting q t old found was h := by
    obtain ⟨m, mid⟩ := Option.isSome_iff_exists.mp (bc.back q (by simp [found]))
    exact bc.exiting q t m found mid (ab.exiting q m old mid was h)
  back q h := ab.back q (bc.back q h)
  backGroup pid h := ab.backGroup pid (bc.backGroup pid h)


namespace SigStep

theorem view_back {k u : KernelData} (fr : SetterFrame k u) {q : Tid} {t : Task} (found : u.task? q = some t) :
    ∃ old, k.task? q = some old ∧ t.process = old.process ∧ t.exitWork = old.exitWork ∧
      t.pendingSignals = old.pendingSignals ∧ t.sharedSignalWake = old.sharedSignalWake ∧
      t.blockedSignals = old.blockedSignals := by
  have same := fr.tasks q
  cases prev : k.task? q with
  | none => simp [found, prev] at same
  | some old =>
    have eq : taskSignalView t = taskSignalView old := by simpa [found, prev] using same
    simp only [taskSignalView, Prod.mk.injEq] at eq
    exact ⟨old, rfl, eq⟩

/-- A step keeping every task and group signal view, and every wait, is a `SigStep`. -/
theorem of_setter {owner : Tid} {k u : KernelData} (fr : SetterFrame k u) (waits : Coverage.WaitsKept k u) :
    SigStep owner k u := by
  have presentG (pid) : (u.process? pid).isSome = (k.process? pid).isSome := by
    have := congrArg Option.isSome (fr.processes pid); simpa only [Option.isSome_map] using this
  have presentT (q) : (u.task? q).isSome = (k.task? q).isSome := by
    have := congrArg Option.isSome (fr.tasks q); simpa only [Option.isSome_map] using this
  refine ⟨?_, ?_, ?_, ?_, fun q e w _ h => .inl (waits q e w h), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro q t _ found i mem
    obtain ⟨old, was, _, _, pend, _, _⟩ := view_back fr found
    exact .inl ⟨old, was, pend ▸ mem⟩
  · intro pid p _ found i mem
    obtain ⟨old, was, sh, _, _⟩ := fr.retained found
    exact .inl ⟨old, was, sh ▸ mem⟩
  · intro q t _ found wk
    obtain ⟨old, was, _, _, _, w, _⟩ := view_back fr found
    exact .inl ⟨old, was, w ▸ wk⟩
  · intro q t old _ found was
    obtain ⟨old', was', _, _, _, _, b⟩ := view_back fr found
    rw [was] at was'; cases was'; exact b
  · intro pid c h present
    obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp present
    obtain ⟨old, was, _, g, _⟩ := fr.retained hp
    simpa only [hp, was, Option.bind_some, g] using h
  · intro q t old found was
    obtain ⟨old', was', pr, _⟩ := view_back fr found
    rw [was] at was'; cases was'; exact pr
  · intro q t old found was h
    obtain ⟨old', was', pr, _⟩ := view_back fr found
    rw [was] at was'; cases was'
    rw [pr, presentG]; exact h
  · intro q t old found was h
    obtain ⟨old', was', _, wk, _⟩ := view_back fr found
    rw [was] at was'; cases was'
    rw [wk]; exact h
  · intro r
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro q t found i mem
      obtain ⟨old, was, _, _, pend, _, _⟩ := view_back fr found
      exact r.pending q old was i (pend ▸ mem)
    · intro q t w found work
      obtain ⟨old, was, _, wk, _⟩ := view_back fr found
      exact r.work q old w was (wk ▸ work)
    · intro pid p found i mem
      obtain ⟨old, was, sh, _, _⟩ := fr.retained found
      exact r.shared pid old was i (sh ▸ mem)
    · intro pid p st found g
      obtain ⟨old, was, _, g', _⟩ := fr.retained found
      exact r.group pid old st was (g'.trans g)
    · intro pid p st found l
      obtain ⟨old, was, _, _, l'⟩ := fr.retained found
      exact r.leader pid old st was (l'.trans l)
  · intro q h; rw [← presentT]; exact h
  · intro pid h; rw [← presentG]; exact h

theorem of_tables {owner : Tid} {k u : KernelData} (tasks : u.tasks = k.tasks) (procs : u.processes = k.processes) :
    SigStep owner k u :=
  of_setter (SetterFrame.of_tables tasks procs) (Coverage.WaitsKept.same tasks)

end SigStep

/-- Every successful run of `op` is a `SigStep` on behalf of `owner`. -/
def Action (owner : Tid) {α : Type} (op : SysM α) : Prop :=
  ∀ {ctx next v}, op.run ctx = .ok (v, next) → SigStep owner ctx.kernel next.kernel

namespace Action

theorem bind {owner : Tid} {α β : Type} {a : SysM α} {f : α → SysM β}
    (first : Action owner a) (rest : ∀ x, Action owner (f x)) : Action owner (a >>= f) := by
  intro ctx last value ran
  obtain ⟨x, mid, left, right⟩ := Contracts.Attempt.run_bind_ok ran
  exact (first left).trans (rest x right)

theorem ret {owner : Tid} {α} (x : α) : Action owner (pure x) := by
  rintro _ _ _ ⟨⟩; exact .refl _ _

theorem stop {owner : Tid} {α} (err : Stop) : Action owner (throw err : SysM α) := by
  rintro _ _ _ ⟨⟩

theorem getState {owner : Tid} : Action owner (get : SysM Context) := by
  rintro _ _ _ ⟨⟩; exact .refl _ _

theorem answer {owner : Tid} : Action owner readAnswer := by
  rintro ⟨k, answers, events, failed, cpu⟩ _ _ ran
  cases answers <;> cases ran; exact .refl _ _

end Action

/-- One step of a walk over a `SigStep.Action` goal. -/
macro "sig_step" : tactic => `(tactic| (try dsimp only) <;> first
  | with_reducible exact Action.getState
  | with_reducible exact Action.answer
  | with_reducible apply Action.ret
  | with_reducible apply Action.stop
  | with_reducible refine Action.bind ?_ (fun _ => ?_)
  | split)

theorem Action.current {owner : Tid} : Action owner getCurrent := by unfold getCurrent; repeat' sig_step
theorem Action.task {owner : Tid} : Action owner getCurrentTask := by unfold getCurrentTask; repeat' sig_step
theorem Action.errors {owner : Tid} (es) : Action owner (readErrorAnswer? es) := by
  unfold readErrorAnswer?; repeat' sig_step

namespace SigStep

theorem pipe_range : SignalRange Signal.SIGPIPE := by simp [SignalRange, Signal.SIGPIPE]
theorem kill_range : SignalRange Signal.SIGKILL := by simp [SignalRange, Signal.SIGKILL]

/-- The owner's own task changes: its process is kept, it gains at most SIGPIPE, and any exit work
it takes has a status in range. -/
theorem setOwner {owner : Tid} {k : KernelData} {t : Task} (hit : k.task? owner = some t) (next : Task)
    (proc : next.process = t.process)
    (pend : ∀ i ∈ next.pendingSignals, i ∈ t.pendingSignals ∨ i.number = Signal.SIGPIPE)
    (work : Ranged k → ∀ w, next.exitWork = some w → Contracts.Attempt.StatusRange w.status)
    (exit : t.exitWork.isSome = true → next.exitWork.isSome = true) :
    SigStep owner k (k.setTask owner next) := by
  have look (q) : (k.setTask owner next).task? q = if owner = q then some next else k.task? q :=
    task?_setTask k owner q next
  have procs : (k.setTask owner next).process? = k.process? := rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro q t' _ found i mem
    rw [look] at found
    split at found
    · subst q; cases found
      rcases pend i mem with old | pipe
      · exact .inl ⟨t, hit, old⟩
      · exact .inr (.inr ⟨rfl, by rw [pipe]; decide⟩)
    · exact .inl ⟨t', found, mem⟩
  · intro pid p _ found i mem
    rw [procs] at found
    exact .inl ⟨p, found, mem⟩
  · intro q t' _ found wk
    rw [look] at found
    split at found
    · exact .inr (.inr (Eq.symm ‹owner = q›))
    · exact .inl ⟨t', found, wk⟩
  · intro q t' old ne found was
    rw [look, if_neg (Ne.symm ne)] at found
    rw [found] at was; cases was; rfl
  · rintro q e w ne ⟨task, got, blocked⟩
    rw [look, if_neg (Ne.symm ne)] at got
    exact .inl ⟨task, got, blocked⟩
  · intro pid c h _
    rw [procs]; exact h
  · intro q t' old found was
    rw [look] at found
    split at found
    · subst q; cases found; rw [hit] at was; cases was; exact proc
    · rw [found] at was; cases was; rfl
  · intro q t' old found was h
    rw [procs]
    rw [look] at found
    split at found
    · subst q; cases found; rw [hit] at was; cases was; rw [proc]; exact h
    · rw [found] at was; cases was; exact h
  · intro q t' old found was h
    rw [look] at found
    split at found
    · subst q; cases found; rw [hit] at was; cases was; exact exit h
    · rw [found] at was; cases was; exact h
  · intro r
    refine ⟨?_, ?_, fun pid p found => r.shared pid p found, fun pid p st found => r.group pid p st found,
      fun pid p st found => r.leader pid p st found⟩
    · intro q t' found i mem
      rw [look] at found
      split at found
      · cases found
        rcases pend i mem with old | pipe
        · exact r.pending owner t hit i old
        · rw [pipe]; exact pipe_range
      · exact r.pending q t' found i mem
    · intro q t' w found wk
      rw [look] at found
      split at found
      · cases found; exact work r w wk
      · exact r.work q t' w found wk
  · intro q h
    rw [look] at h
    split at h
    · subst q; simp [hit]
    · exact h
  · intro pid h; exact h

/-- A setter frame for one task update keeping the task's signal view. -/
theorem setter_setTask {k : KernelData} {q : Tid} {t : Task} (hit : k.task? q = some t) (next : Task)
    (view : taskSignalView next = taskSignalView t) : SetterFrame k (k.setTask q next) := by
  refine ⟨fun q' => ?_, fun _ => rfl⟩
  rw [task?_setTask]
  split
  · subst q'; simp [hit, view]
  · rfl

theorem setter_modifyTask (k : KernelData) (q : Tid) (f : Task → Task)
    (view : ∀ t, taskSignalView (f t) = taskSignalView t) : SetterFrame k (k.modifyTask q f) := by
  refine ⟨fun q' => ?_, fun _ => rfl⟩
  rw [task?_modifyTask]
  split
  · subst q'; cases k.task? q <;> simp [view]
  · rfl

theorem modifyTask_view {owner : Tid} (k : KernelData) (q : Tid) (f : Task → Task)
    (view : ∀ t, taskSignalView (f t) = taskSignalView t)
    (phase : ∀ t e w, (f t).phase = .blocked e w → t.phase = .blocked e w) :
    SigStep owner k (k.modifyTask q f) :=
  of_setter (setter_modifyTask k q f view) (Coverage.WaitsKept.modifyTask k q f phase)

theorem groupEq {a b : ProcessId} (eq : compare a b = .eq) : a = b := by
  cases a with | mk a =>
    cases b with | mk b =>
      simp only [Ord.compare, instOrdProcessId.ord, Ordering.then_eq] at eq
      exact congrArg ProcessId.mk (Std.LawfulEqCmp.eq_of_compare (cmp := compare) eq)

theorem process?_modifyProcess' (k : KernelData) (pid q : ProcessId) (g : Process → Process) :
    (k.modifyProcess pid g).process? q = if pid = q then (k.process? pid).map g else k.process? q := by
  simp only [KernelData.process?, KernelData.modifyProcess, Std.TreeMap.get?_eq_getElem?,
    Std.TreeMap.getElem?_modify]
  by_cases same : pid = q
  · subst same
    simp
  · have ne : compare pid q ≠ .eq := fun e => same (groupEq e)
    simp [ne, same]

theorem setter_modifyProcess (k : KernelData) (pid : ProcessId) (g : Process → Process)
    (view : ∀ p, processSignalView (g p) = processSignalView p) : SetterFrame k (k.modifyProcess pid g) := by
  refine ⟨fun _ => rfl, fun q => ?_⟩
  rw [process?_modifyProcess']
  split
  · subst q; cases k.process? pid <;> simp [view]
  · rfl

theorem modifyProcess_view {owner : Tid} (k : KernelData) (pid : ProcessId) (g : Process → Process)
    (view : ∀ p, processSignalView (g p) = processSignalView p) :
    SigStep owner k (k.modifyProcess pid g) :=
  of_setter (setter_modifyProcess k pid g view) (Coverage.WaitsKept.same rfl)

end SigStep

namespace SigStep

theorem _root_.ProvableZdr.Gate.Proof.KfSigkill.Ranged.congr {u u' : KernelData} (r : Ranged u)
    (tasks : u'.task? = u.task?) (procs : u'.process? = u.process?) : Ranged u' := by
  obtain ⟨a, b, c, d, e⟩ := r
  exact ⟨by rw [tasks]; exact a, by rw [tasks]; exact b, by rw [procs]; exact c,
    by rw [procs]; exact d, by rw [procs]; exact e⟩

/-- `SigStep` depends on its target only through task and process lookups. -/
theorem congr_right {owner : Tid} {k u u' : KernelData} (h : SigStep owner k u)
    (tasks : u'.task? = u.task?) (procs : u'.process? = u.process?) : SigStep owner k u' := by
  obtain ⟨a, b, c, d, e, f, g, i, x, j, l, m⟩ := h
  have killed (pid) : KilledAt u' pid = KilledAt u pid := by simp only [KilledAt, procs]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [tasks, killed] using a
  · simpa only [procs, killed] using b
  · simpa only [tasks, killed] using c
  · simpa only [tasks] using d
  · simpa only [Coverage.WaitingAt, tasks] using e
  · simpa only [procs] using f
  · simpa only [tasks] using g
  · simpa only [tasks, procs] using i
  · simpa only [tasks] using x
  · exact fun r => (j r).congr tasks procs
  · simpa only [tasks] using l
  · simpa only [procs] using m

/-- A general update of one task `q`: it keeps its process, gains at most the owner's SIGPIPE,
raises its wake flag only when it was raised, its group is committed or it is the owner, and keeps
its mask and waits unless it is the owner. New exit work has a status in range. -/
theorem modifyTask_core {owner : Tid} (k : KernelData) (q : Tid) (f : Task → Task)
    (proc : ∀ t, k.task? q = some t → (f t).process = t.process)
    (pend : ∀ t, k.task? q = some t → ∀ i ∈ (f t).pendingSignals,
      i ∈ t.pendingSignals ∨ (q = owner ∧ i.number = Signal.SIGPIPE))
    (wake : ∀ t, k.task? q = some t → (f t).sharedSignalWake = true →
      t.sharedSignalWake = true ∨ KilledAt k t.process ∨ q = owner)
    (mask : q ≠ owner → ∀ t, k.task? q = some t → (f t).blockedSignals = t.blockedSignals)
    (phase : q ≠ owner → ∀ t, k.task? q = some t → ∀ e w, (f t).phase = .blocked e w →
      t.phase = .blocked e w)
    (exit : ∀ t, k.task? q = some t → t.exitWork.isSome = true → (f t).exitWork.isSome = true) :
    SigCore owner k (k.modifyTask q f) := by
  have look (x) : (k.modifyTask q f).task? x = if q = x then (k.task? q).map f else k.task? x :=
    task?_modifyTask k q x f
  have procs : (k.modifyTask q f).process? = k.process? := rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x t _ found i mem
    rw [look] at found
    split at found
    · subst x
      obtain ⟨old, was, rfl⟩ := Option.map_eq_some_iff.mp found
      rcases pend old was i mem with o | pipe
      · exact .inl ⟨old, was, o⟩
      · exact .inr (.inr ⟨pipe.1, by rw [pipe.2]; decide⟩)
    · exact .inl ⟨t, found, mem⟩
  · intro pid p _ found i mem
    exact .inl ⟨p, found, mem⟩
  · intro x t _ found wk
    rw [look] at found
    split at found
    · subst x
      obtain ⟨old, was, rfl⟩ := Option.map_eq_some_iff.mp found
      rcases wake old was wk with o | kd | own
      · exact .inl ⟨old, was, o⟩
      · exact .inr (.inl (by rw [proc old was]; exact kd))
      · exact .inr (.inr own)
    · exact .inl ⟨t, found, wk⟩
  · intro x t old ne found was
    rw [look] at found
    split at found
    · subst x
      obtain ⟨o, w, rfl⟩ := Option.map_eq_some_iff.mp found
      rw [was] at w; cases w
      exact mask ne old was
    · rw [found] at was; cases was; rfl
  · rintro x e w ne ⟨task, got, blocked⟩
    rw [look] at got
    split at got
    · subst x
      obtain ⟨o, was, rfl⟩ := Option.map_eq_some_iff.mp got
      exact .inl ⟨o, was, phase ne o was e w blocked⟩
    · exact .inl ⟨task, got, blocked⟩
  · intro pid st h _; exact h
  · intro x t old found was
    rw [look] at found
    split at found
    · subst x
      obtain ⟨o, w, rfl⟩ := Option.map_eq_some_iff.mp found
      rw [was] at w; cases w; exact proc old was
    · rw [found] at was; cases was; rfl
  · intro x t old found was h
    rw [procs]
    rw [look] at found
    split at found
    · subst x
      obtain ⟨o, w, rfl⟩ := Option.map_eq_some_iff.mp found
      rw [was] at w; cases w; rw [proc old was]; exact h
    · rw [found] at was; cases was; exact h
  · intro x t old found was h
    rw [look] at found
    split at found
    · subst x
      obtain ⟨o, w, rfl⟩ := Option.map_eq_some_iff.mp found
      rw [was] at w; cases w; exact exit old was h
    · rw [found] at was; cases was; exact h
  · intro x h
    rw [look] at h
    split at h
    · subst x; simpa using h
    · exact h
  · intro pid h; exact h

/-- The range part of a task update: new entries are old or SIGPIPE, and new exit work is in range. -/
theorem modifyTask_ranged (k : KernelData) (q : Tid) (f : Task → Task)
    (pend : ∀ t, k.task? q = some t → ∀ i ∈ (f t).pendingSignals,
      i ∈ t.pendingSignals ∨ i.number = Signal.SIGPIPE)
    (work : ∀ t, k.task? q = some t → ∀ w, (f t).exitWork = some w →
      Contracts.Attempt.StatusRange w.status) (r : Ranged k) : Ranged (k.modifyTask q f) := by
  have look (x) : (k.modifyTask q f).task? x = if q = x then (k.task? q).map f else k.task? x :=
    task?_modifyTask k q x f
  refine ⟨?_, ?_, fun pid p found => r.shared pid p found, fun pid p st found => r.group pid p st found,
    fun pid p st found => r.leader pid p st found⟩
  · intro x t found i mem
    rw [look] at found
    split at found
    · subst x
      obtain ⟨old, was, rfl⟩ := Option.map_eq_some_iff.mp found
      rcases pend old was i mem with o | pipe
      · exact r.pending q old was i o
      · rw [pipe]; exact pipe_range
    · exact r.pending x t found i mem
  · intro x t w found wk
    rw [look] at found
    split at found
    · subst x
      obtain ⟨old, was, rfl⟩ := Option.map_eq_some_iff.mp found
      exact work old was w wk
    · exact r.work x t w found wk

theorem modifyTask_gen {owner : Tid} (k : KernelData) (q : Tid) (f : Task → Task)
    (proc : ∀ t, k.task? q = some t → (f t).process = t.process)
    (pend : ∀ t, k.task? q = some t → ∀ i ∈ (f t).pendingSignals,
      i ∈ t.pendingSignals ∨ (q = owner ∧ i.number = Signal.SIGPIPE))
    (wake : ∀ t, k.task? q = some t → (f t).sharedSignalWake = true →
      t.sharedSignalWake = true ∨ KilledAt k t.process ∨ q = owner)
    (mask : q ≠ owner → ∀ t, k.task? q = some t → (f t).blockedSignals = t.blockedSignals)
    (phase : q ≠ owner → ∀ t, k.task? q = some t → ∀ e w, (f t).phase = .blocked e w →
      t.phase = .blocked e w)
    (work : Ranged k → ∀ t, k.task? q = some t → ∀ w, (f t).exitWork = some w →
      Contracts.Attempt.StatusRange w.status)
    (exit : ∀ t, k.task? q = some t → t.exitWork.isSome = true → (f t).exitWork.isSome = true) :
    SigStep owner k (k.modifyTask q f) :=
  .ofCore (modifyTask_core k q f proc pend wake mask phase exit)
    (fun r => modifyTask_ranged k q f (fun t was i mem => (pend t was i mem).imp_right And.right)
      (work r) r)

/-- `setTask` on a present task, with the conditions of `modifyTask_gen`. -/
theorem setTask_gen {owner : Tid} {k : KernelData} {q : Tid} {t : Task} (hit : k.task? q = some t)
    (next : Task) (proc : next.process = t.process)
    (pend : ∀ i ∈ next.pendingSignals, i ∈ t.pendingSignals ∨ (q = owner ∧ i.number = Signal.SIGPIPE))
    (wake : next.sharedSignalWake = true → t.sharedSignalWake = true ∨ KilledAt k t.process ∨ q = owner)
    (mask : q ≠ owner → next.blockedSignals = t.blockedSignals)
    (phase : q ≠ owner → ∀ e w, next.phase = .blocked e w → t.phase = .blocked e w)
    (work : Ranged k → ∀ w, next.exitWork = some w → Contracts.Attempt.StatusRange w.status)
    (exit : t.exitWork.isSome = true → next.exitWork.isSome = true) :
    SigStep owner k (k.setTask q next) := by
  have eq : (k.setTask q next).task? = (k.modifyTask q (fun _ => next)).task? := by
    funext x
    rw [task?_setTask, task?_modifyTask]
    split
    · subst x; simp [hit]
    · rfl
  have base : SigStep owner k (k.modifyTask q (fun _ => next)) :=
    modifyTask_gen k q (fun _ => next) (fun o was => by rw [hit] at was; cases was; exact proc)
      (fun o was => by rw [hit] at was; cases was; exact pend)
      (fun o was => by rw [hit] at was; cases was; exact wake)
      (fun ne o was => by rw [hit] at was; cases was; exact mask ne)
      (fun ne o was => by rw [hit] at was; cases was; exact phase ne)
      (fun r o was => by rw [hit] at was; cases was; exact work r)
      (fun o was => by rw [hit] at was; cases was; exact exit)
  exact base.congr_right eq rfl

end SigStep

namespace SigStep

/-- A general update of one group: its shared queue gains at most an unqueued SIGKILL with the group committed,
and a committed status is kept. -/
theorem modifyProcess_core {owner : Tid} (k : KernelData) (pid : ProcessId) (g : Process → Process)
    (shared : ∀ p, k.process? pid = some p → ∀ i ∈ (g p).sharedPending,
      i ∈ p.sharedPending ∨ (i = Signal.Info.unqueued Signal.SIGKILL ∧ ∃ st, (g p).groupExit = some st))
    (decided : ∀ p st, k.process? pid = some p → p.groupExit = some st → (g p).groupExit = some st) :
    SigCore owner k (k.modifyProcess pid g) := by
  have look (x) : (k.modifyProcess pid g).process? x = if pid = x then (k.process? pid).map g else k.process? x :=
    process?_modifyProcess' k pid x g
  have tasks : (k.modifyProcess pid g).task? = k.task? := rfl
  have present (x) : ((k.modifyProcess pid g).process? x).isSome = (k.process? x).isSome := by
    rw [look]; split
    · subst x; simp
    · rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x t _ found i mem; rw [tasks] at found; exact .inl ⟨t, found, mem⟩
  · intro x p _ found i mem
    have found' := found
    rw [look] at found
    split at found
    · subst x
      obtain ⟨old, was, rfl⟩ := Option.map_eq_some_iff.mp found
      rcases shared old was i mem with o | ⟨n, st, hs⟩
      · exact .inl ⟨old, was, o⟩
      · exact .inr ⟨n, st, by rw [found']; exact hs⟩
    · exact .inl ⟨p, found, mem⟩
  · intro x t _ found wk; rw [tasks] at found; exact .inl ⟨t, found, wk⟩
  · intro x t old _ found was; rw [tasks] at found; rw [found] at was; cases was; rfl
  · intro x e w _ h; exact .inl h
  · intro x st h pres
    rw [look]
    split
    · subst x
      cases hp : k.process? pid with
      | none => simp [hp] at h
      | some p =>
        simp only [hp, Option.bind_some] at h
        simp only [Option.map_some, Option.bind_some]
        exact decided p st hp h
    · exact h
  · intro x t old found was; rw [tasks] at found; rw [found] at was; cases was; rfl
  · intro x t old found was h; rw [tasks] at found; rw [found] at was; cases was; rw [present]; exact h
  · intro x t old found was h; rw [tasks] at found; rw [found] at was; cases was; exact h
  · intro x h; exact h
  · intro x h; rw [present] at h; exact h

theorem modifyProcess_ranged (k : KernelData) (pid : ProcessId) (g : Process → Process)
    (shared : ∀ p, k.process? pid = some p → ∀ i ∈ (g p).sharedPending,
      i ∈ p.sharedPending ∨ SignalRange i.number)
    (group : ∀ p, k.process? pid = some p → ∀ st, (g p).groupExit = some st →
      p.groupExit = some st ∨ Contracts.Attempt.StatusRange st)
    (leader : ∀ p, k.process? pid = some p → ∀ st, (g p).leaderExitStatus = some st →
      p.leaderExitStatus = some st ∨ Contracts.Attempt.StatusRange st)
    (r : Ranged k) : Ranged (k.modifyProcess pid g) := by
  have look (x) : (k.modifyProcess pid g).process? x = if pid = x then (k.process? pid).map g else k.process? x :=
    process?_modifyProcess' k pid x g
  refine ⟨fun x t found => r.pending x t found, fun x t w found => r.work x t w found, ?_, ?_, ?_⟩
  · intro x p found i mem
    rw [look] at found
    split at found
    · subst x
      obtain ⟨old, was, rfl⟩ := Option.map_eq_some_iff.mp found
      rcases shared old was i mem with o | rg
      · exact r.shared pid old was i o
      · exact rg
    · exact r.shared x p found i mem
  · intro x p st found gs
    rw [look] at found
    split at found
    · subst x
      obtain ⟨old, was, rfl⟩ := Option.map_eq_some_iff.mp found
      rcases group old was st gs with o | rg
      · exact r.group pid old st was o
      · exact rg
    · exact r.group x p st found gs
  · intro x p st found ls
    rw [look] at found
    split at found
    · subst x
      obtain ⟨old, was, rfl⟩ := Option.map_eq_some_iff.mp found
      rcases leader old was st ls with o | rg
      · exact r.leader pid old st was o
      · exact rg
    · exact r.leader x p st found ls

end SigStep

end ProvableZdr.Gate.Proof.KfSigkill
