import ProvableZdr.Gate.Contracts.Attempt.Private
import ProvableZdr.Gate.Proof.FaithfulFacts

/-! The child's side of an attempt, from the frozen projection (SPEC §5.2 steps 4–5, §5.3).

`ChildFacts` lists the kernel and child-code facts about one forked attempt that the request
monitor cannot record. From them and the monitor's own facts, the projection lemmas below build
the child projection, the natural exit and the deadline kill required by `faithful`. -/
namespace ProvableZdr.Gate.Contracts.Attempt
open ProvableZdr.Spec ProvableZdr.Spec.Gate LinuxUser LinuxUserPrelude

set_option quotPrecheck false
/-- The frozen projection's child-edge selector, `Spec.Gate.Projection`'s private `childEdge`. -/
local notation "ChildEdge" => privconst% ProvableZdr.Spec.Gate.Projection ProvableZdr.Spec.Gate.childEdge
/-- The frozen projection's exit filter, `Spec.Gate.Projection`'s private `exits`. -/
local notation "Exits" => privconst% ProvableZdr.Spec.Gate.Projection ProvableZdr.Spec.Gate.exits

expose_eqn ProvableZdr.Spec.Gate.Projection ProvableZdr.Spec.Gate.exits as exits_def

theorem childExits_eq (tid : Tid) (e : Edge) : ProvableZdr.Gate.Proof.childExits tid e = Exits tid e := by
  rw [exits_def]; rfl

/-- The 32-bit wait status that wait4 stores for an exit status (`Wait4.statusWord`). -/
def Reports : ExitStatus → UInt32 → Prop
  | .exited code, st => code < 256 ∧ st.toNat = code * 256
  | .killed sig _, st => 0 < sig ∧ sig < 128 ∧ (st.toNat = sig ∨ st.toNat = sig + 128)

/-- Kernel facts about one forked attempt with child `tid`. -/
structure ChildFacts (tr : Trace) (q : Attempt) (tid : Tid) : Prop where
  /-- With an EOF on the exec-status pipe and no loader death, the child completed exec within the
  attempt, or the gate's deadline SIGKILL reached it while it lived. -/
  started : q.marker = some .empty → ¬LoaderDeathFor tr q →
    (deadlinePrefix tid (attemptEdges tr q)).isSome = true ∨ ∃ e ∈ attemptEdges tr q, executed e tid = true
  /-- The reaped status reports the child's own exit event, on one of its projected edges. -/
  reaped : ∀ st, q.waited = some st → ∃ (k : Nat) (e : Edge) (status : ExitStatus), (attemptEdges tr q)[k]? = some e ∧
    ChildEdge tid e = true ∧ status ∈ Exits tid e ∧ Reports status st
  /-- A SIGKILL status comes from the gate's successful kill, delivered while the child lived. -/
  killed : ∀ st, q.waited = some st → st.toNat % 128 = Signal.SIGKILL →
    q.kill = some 0 ∧ (deadlinePrefix tid (attemptEdges tr q)).isSome = true
  /-- Any other status: no deadline delivery, and the reaped exit follows the child's exec. -/
  natural : ∀ st, q.waited = some st → st.toNat % 128 ≠ Signal.SIGKILL → q.marker = some .empty →
    ¬LoaderDeathFor tr q → deadlinePrefix tid (attemptEdges tr q) = none ∧
    ∃ (k : Nat) (e : Edge) (status : ExitStatus), (attemptEdges tr q)[k]? = some e ∧
      ChildEdge tid e = true ∧ status ∈ Exits tid e ∧ Reports status st ∧
      ∃ j < k, ∃ x, (attemptEdges tr q)[j]? = some x ∧ executed x tid = true


theorem dropWhile_some {α : Type} {p : α → Bool} {l : List α} {x : α} (mem : x ∈ l) (px : p x = false) :
    ∃ y tail, l.dropWhile p = y :: tail := by
  induction l with
  | nil => cases mem
  | cons a rest ih =>
    by_cases pa : p a = true
    · rw [List.dropWhile_cons_of_pos pa]
      rcases List.mem_cons.mp mem with rfl | mem
      · simp [pa] at px
      · exact ih mem
    · exact ⟨a, rest, List.dropWhile_cons_of_neg pa⟩

/-- A forked attempt with both pipes, and an exec or a deadline cut, has the child projection. -/
theorem childProjection_some {tr : Trace} {q : Attempt} {tid : Tid} {source sink : PipeId}
    (child : q.child = some tid) (p0 : q.pipes[0]? = some source) (p1 : q.pipes[1]? = some sink)
    (started : (deadlinePrefix tid (attemptEdges tr q)).isSome = true ∨
      ∃ e ∈ attemptEdges tr q, executed e tid = true) :
    ∃ run, childProjection tr q = some run ∧ run.tid = tid ∧ run.source = source ∧ run.sink = sink := by
  unfold childProjection
  simp only [child, p0, p1, Option.bind_eq_bind, Option.bind_some]
  cases cut : deadlinePrefix tid (attemptEdges tr q) with
  | some pre =>
    simp only [Option.getD_some]
    split
    · exact ⟨_, rfl, rfl, rfl, rfl⟩
    · exact ⟨_, rfl, rfl, rfl, rfl⟩
  | none =>
    rw [cut] at started
    obtain ⟨e, mem, exec⟩ := started.resolve_left (by simp)
    simp only [Option.getD_none]
    obtain ⟨y, tail, eq⟩ := dropWhile_some (p := fun e => !executed e tid) mem (by simp [exec])
    rw [eq]
    exact ⟨_, rfl, rfl, rfl, rfl⟩

theorem dropWhile_tail {α : Type} {p : α → Bool} {l : List α} {y : α} {tail : List α}
    (eq : l.dropWhile p = y :: tail) {j k : Nat} {x e : α} (ej : l[j]? = some x) (px : p x = false)
    (jk : j < k) (ek : l[k]? = some e) : e ∈ tail := by
  induction l generalizing j k with
  | nil => simp at ej
  | cons a rest ih =>
    by_cases pa : p a = true
    · rw [List.dropWhile_cons_of_pos pa] at eq
      cases j with
      | zero => simp at ej; subst ej; simp [pa] at px
      | succ j =>
        cases k with
        | zero => exact absurd jk (Nat.not_lt_zero _)
        | succ k => exact ih (j := j) (k := k) eq (by simpa using ej) (by omega) (by simpa using ek)
    · rw [List.dropWhile_cons_of_neg pa] at eq
      obtain ⟨rfl, rfl⟩ := List.cons.inj eq
      cases k with
      | zero => exact absurd jk (Nat.not_lt_zero _)
      | succ k => exact List.mem_of_getElem? (by simpa using ek)

theorem decode_exited {status : ExitStatus} {st : UInt32} (rep : Reports status st) (zero : st.toNat % 128 = 0) :
    status = .exited (UInt8.ofNat (st.toNat / 256)).toNat := by
  cases status with
  | exited code =>
    obtain ⟨small, eq⟩ := rep
    have : st.toNat / 256 = code := by omega
    rw [this]
    simp [UInt8.toNat_ofNat, Nat.mod_eq_of_lt small]
  | killed sig core =>
    obtain ⟨pos, small, eq⟩ := rep
    omega

theorem decode_killed {status : ExitStatus} {st : UInt32} (rep : Reports status st) (nz : st.toNat % 128 ≠ 0) :
    ∃ core, status = .killed (st.toNat % 128) core := by
  cases status with
  | exited code =>
    obtain ⟨_, eq⟩ := rep
    omega
  | killed sig core =>
    obtain ⟨pos, small, eq⟩ := rep
    refine ⟨core, ?_⟩
    have : st.toNat % 128 = sig := by omega
    rw [this]

/-- `GateContract.natural_wait`, given the child facts. -/
theorem natural_wait_of {tr : Trace} {q : Attempt} {tid : Tid} {run : ChildRun} {st : UInt32}
    (facts : ChildFacts tr q tid) (proj : childProjection tr q = some run) (child : q.child = some run.tid)
    (rt : run.tid = tid) (waited : q.waited = some st) (marker : q.marker = some .empty)
    (survived : ¬LoaderDeathFor tr q) (natural : st.toNat % 128 ≠ Signal.SIGKILL) :
    run.jointStart.isSome = true ∧
    (if st.toNat % 128 = 0 then .exited (UInt8.ofNat (st.toNat / 256)).toNat ∈
        run.steps.flatMap (ProvableZdr.Gate.Proof.childExits run.tid)
     else ∃ core, .killed (st.toNat % 128) core ∈ run.steps.flatMap (ProvableZdr.Gate.Proof.childExits run.tid)) := by
  rw [rt] at child
  obtain ⟨cutNone, k, e, status, ek, ce, ex, rep, j, jk, x, ej, exj⟩ :=
    facts.natural st waited natural marker survived
  obtain ⟨y, tail, eq⟩ := dropWhile_some (p := fun e => !executed e tid)
    (List.mem_of_getElem? ej) (by simp [exj])
  unfold childProjection at proj
  cases h0 : q.pipes[0]? with
  | none => simp [child, h0] at proj
  | some source =>
    cases h1 : q.pipes[1]? with
    | none => simp [child, h0, h1] at proj
    | some sink =>
      simp only [child, h0, h1, cutNone, eq, Option.bind_eq_bind, Option.bind, Option.getD_none, Option.pure_def, Option.some.injEq] at proj
      subst proj
      refine ⟨rfl, ?_⟩
      have inTail : e ∈ tail := dropWhile_tail eq ej (by simp [exj]) jk ek
      have inSteps : e ∈ tail.filter (ChildEdge tid) := List.mem_filter.mpr ⟨inTail, ce⟩
      have found : status ∈ (tail.filter (ChildEdge tid)).flatMap (ProvableZdr.Gate.Proof.childExits tid) :=
        List.mem_flatMap.mpr ⟨e, inSteps, by rw [childExits_eq]; exact ex⟩
      split
      · rename_i zero
        simpa [decode_exited rep zero] using found
      · rename_i nz
        obtain ⟨core, rfl⟩ := decode_killed rep nz
        exact ⟨core, found⟩

/-- `GateContract.deadline_kill`, given the child facts and the monitor's fields. -/
theorem deadline_kill_of {tr : Trace} {q : Attempt} {tid : Tid} {st : UInt32}
    (facts : ChildFacts tr q tid) (child : q.child = some tid) (killSleep : q.killSleep = true)
    (cleanupKilled : q.cleanupKilled = false) (waited : q.waited = some st)
    (killed : st.toNat % 128 = Signal.SIGKILL) : DeadlineKilled tr q tid := by
  obtain ⟨kill, cut⟩ := facts.killed st waited killed
  obtain ⟨k, e, status, ek, _, ex, rep⟩ := facts.reaped st waited
  have nz : st.toNat % 128 ≠ 0 := by rw [killed]; decide
  obtain ⟨core, rfl⟩ := decode_killed rep nz
  refine ⟨child, killSleep, cleanupKilled, kill, cut, ⟨st, waited, killed⟩, core, ?_⟩
  rw [← killed]
  exact List.mem_flatMap.mpr ⟨e, List.mem_of_getElem? ek, ex⟩

end ProvableZdr.Gate.Contracts.Attempt
