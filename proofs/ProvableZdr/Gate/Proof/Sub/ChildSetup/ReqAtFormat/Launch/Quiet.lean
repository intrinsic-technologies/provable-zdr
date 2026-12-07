import ProvableZdr.Gate.Proof.Machine.Extra
import ProvableZdr.Gate.Proof.Sub.Kept.OfSrc
import ProvableZdr.Gate.Proof.Sub.SealSite.CallSite
import ProvableZdr.Gate.Proof.Sub.SealSite.PlainRows
import ProvableZdr.Gate.Proof.Sub.SealSite.ReleaseFold
import ProvableZdr.Gate.Proof.Sub.ChildSetup.ReqAtFormat.Launch.Wire

/-! # Edges on which PID 1 completes no call

Between the REQ/END entry `0x400e89` and the launch header PID 1 completes no system call.

* Monitor level: such an edge keeps a settled session (`Launch/Wire.lean`), and it keeps the
  active attempt unless the session is starting one (`quiet_same`). So "no attempt is active
  unless the session is starting" (`Idle`) is kept along a quiet stretch (`idle_stretch`).
* Machine level: the edges of a row's stay complete no PID-1 call when no measured SYSCALL lies on
  the row (`since_quiet`), from the source facts of the current state. -/

namespace ProvableZdr.Gate.Proof.Sub.ChildSetup.ReqAtFormat
open Spec Spec.Gate LinuxUser LinuxUser.Machine Sub.Kept Sub.SealSite
open ProvableZdr.Gate.Contracts.Attempt (feed_def modifyAttempt_def requestStep_def fileStep_def
  modifyAttempt_active modifyAttempt_session inv_bind_forIn inv_ite inv_pure inv_have inv_have_jp0
  inv_have_jp1)

set_option quotPrecheck false
local notation "Feed" => privconst% ProvableZdr.Spec.Gate.Observation ProvableZdr.Spec.Gate.feed

/-! ### The monitor across a quiet edge -/

/-- The session is `S`, and the active attempt is `A` unless `S` is starting an attempt. -/
def Same (S : Session) (A : Option Nat) (b : Monitor) : Prop :=
  b.session = S ∧ (b.active = A ∨ ∃ k i, S.phase = .starting k i)

theorem acceptBytes_active (a : Monitor) (bs : ByteArray) : (acceptBytes a bs).active = a.active := by
  unfold ProvableZdr.Spec.Gate.acceptBytes
  simp only [Id.run]
  repeat' split
  all_goals first | rfl | exact modifyAttempt_active _ _

/-- An NSM reply that does not move the session keeps the active attempt, unless the session is
starting one. -/
theorem feed_nsm_active (a : Monitor) (raw : ByteArray)
    (nsm : step a.session (.nsm raw) = a.session) :
    (Feed a (.nsm raw)).active = a.active ∨ ∃ k i, a.session.phase = .starting k i := by
  by_cases st : ∃ k i, a.session.phase = .starting k i
  · exact .inr st
  left
  rw [feed_def]
  simp only [Id.run, nsm]
  repeat' split
  all_goals first
    | rfl
    | exact (st ⟨_, _, ‹_›⟩).elim
    | simp_all

theorem Same.feed_nsm {S : Session} {A : Option Nat} {b : Monitor} (old : Same S A b)
    (raw : ByteArray) (nsm : step S (.nsm raw) = S) : Same S A (Feed b (.nsm raw)) := by
  obtain ⟨ses, act⟩ := old
  subst ses
  refine ⟨by rw [feed_session, nsm], ?_⟩
  rcases feed_nsm_active b raw nsm with keep | st
  · rcases act with a | s
    · exact .inl (keep.trans a)
    · exact .inr s
  · exact .inr st

set_option maxHeartbeats 4000000 in
/-- An edge with no completed PID-1 call keeps the session, when NSM replies would not move it,
and the active attempt, unless the session is starting one. -/
theorem observe_quiet_same {model : Model} {a : Monitor} {e : Edge}
    (nsm : ∀ raw, step a.session (.nsm raw) = a.session)
    (res : ∀ c, e.call = some c → c.tid = pid1 → c.result = none) :
    Same a.session a.active (observe model a e) := by
  suffices key : ∀ S A, Same S A a → (∀ raw, step S (.nsm raw) = S) →
      Same S A (observe model a e) from key _ _ ⟨rfl, .inl rfl⟩ nsm
  intro S A h nsmS
  unfold ProvableZdr.Spec.Gate.observe
  unfold Id.run
  repeat inv_have_step
  refine inv_bind_forIn (P := Same S A) _ _ _ _ h ?_ ?_
  · intro op b hb
    try simp only []
    repeat' split
    all_goals first
      | exact hb
      | exact ⟨(acceptBytes_session _ _).trans hb.1, (acceptBytes_active _ _).symm ▸ hb.2⟩
  · intro b hb
    inv_have_step
    split
    inv_have_step
    · intro r b hb
      refine inv_bind_forIn (P := Same S A) _ _ _ _ hb ?_ ?_
      · intro raw b' hb'
        exact hb'.feed_nsm raw (nsmS raw)
      · intro b hb
        repeat' (first
          | inv_have_step
          | inv_ite_step
          | inv_pure_step
          | (intro)
          | (split))
        all_goals first
          | exact hb
          | exact (no_result res ‹_› ‹_› ‹_›).elim
          | (apply_assumption)
    · intro J hJ
      split
      · repeat inv_have_step
        exact hJ _ _ hb
      · exact hJ _ _ hb

theorem monAt_snoc_active (h : List Edge) (e : Edge) :
    (monAt installed (h ++ [e])).active = (observe installed (monAt installed h) e).active := by
  simp only [monAt, monitor, List.foldl_append, List.foldl_cons, List.foldl_nil]

/-- No attempt is active unless the session is starting one. -/
def Idle (a : Monitor) : Prop := a.active = none ∨ ∃ k i, a.session.phase = .starting k i

/-- A quiet edge keeps a settled session, and keeps `Idle`. -/
theorem quiet_same {h : List Edge} {y : Edge} (settled : Settled (monAt installed h).session.phase)
    (idle : Idle (monAt installed h)) (quiet : QuietEdge y) :
    (monAt installed (h ++ [y])).session = (monAt installed h).session ∧
      Idle (monAt installed (h ++ [y])) := by
  obtain ⟨ses, act⟩ := observe_quiet_same (model := installed) (settled_nsm settled) quiet
  have session : (monAt installed (h ++ [y])).session = (monAt installed h).session := by
    rw [monAt_snoc_session]; exact ses
  refine ⟨session, ?_⟩
  rcases idle with none | st
  · rcases act with keep | st
    · exact .inl (by rw [monAt_snoc_active, keep]; exact none)
    · exact .inr (by rw [session]; exact st)
  · exact .inr (by rw [session]; exact st)

/-- Quiet edges keep a settled session, and keep `Idle`. -/
theorem idle_stretch : ∀ (B : List Edge) {h : List Edge},
    Settled (monAt installed h).session.phase → Idle (monAt installed h) →
    (∀ y ∈ B, QuietEdge y) →
    (monAt installed (h ++ B)).session = (monAt installed h).session ∧
      Idle (monAt installed (h ++ B))
  | [], h, _, idle, _ => by simpa using idle
  | y :: B, h, settled, idle, quiet => by
    have eq : h ++ y :: B = (h ++ [y]) ++ B := by simp
    obtain ⟨one, idle1⟩ := quiet_same settled idle (quiet y List.mem_cons_self)
    obtain ⟨rest, idle2⟩ := idle_stretch B (by rw [one]; exact settled) idle1
      (fun z mem => quiet z (List.mem_cons_of_mem _ mem))
    rw [eq]
    exact ⟨rest.trans one, idle2⟩

/-! ### No PID-1 call on a row's stay -/

/-- Copy of `Sub.SealSite.no_call_of_run`: a step of the running task records no call. -/
theorem no_call_of_run {y : Edge} {i : StepInputs} (run : y.decision = .run i) {c : Call}
    (call : y.call = some c) : False := by
  rcases Contracts.Attempt.call_cases call with ⟨a, d, _⟩ | ⟨a, d⟩ <;> rw [run] at d <;> cases d

/-- Copy of `Pid1Entries.stay_nocall'`, from the source facts: the edges of a row's stay make no
PID-1 call when no measured SYSCALL lies on its spans. -/
theorem stay_nocall {r : Row}
    (off : Coverage.syscallRows.all (fun row =>
      !((r.live ++ r.anchors).any (fun p => decide (p.lo ≤ row.1) && decide (row.1 ≤ p.hi)))) = true)
    {hist s} (src : SourceFacts hist s) {h0 : List Edge} {e0 : Edge} {rest : List Edge}
    (split : hist = h0 ++ e0 :: rest)
    (stay : ∀ pre x post, rest = pre ++ x :: post → ∀ ctx', Here x.before ctx' →
      ReleasePC.reached ctx'.RIP.toNat = true →
      ∃ p ∈ r.live ++ r.anchors, onSpan (h0 ++ e0 :: pre) ctx' p) :
    ∀ y ∈ rest, ∀ c, y.call = some c → c.tid ≠ pid1 := by
  intro y mem c call pid
  obtain ⟨a, b, eq⟩ := List.append_of_mem mem
  have mi : MachineInv y.before := src.prefixMachine y (by rw [split, eq]; simp)
  obtain ⟨task, entry, pc, found, carries, ret, row, here, rip⟩ :=
    Sub.SealSite.call_site_of_machine mi call pid
  have reached := Sub.SealSite.Plain.rows_reached _ row
  dsimp only at reached
  obtain ⟨p, pm, lo, hi, _⟩ := stay a y b eq _ here (by rw [rip]; exact reached)
  rw [rip] at lo hi
  have o := List.all_eq_true.mp off _ row
  have onAny : (r.live ++ r.anchors).any
      (fun q => decide (q.lo ≤ pc.toNat) && decide (pc.toNat ≤ q.hi)) = true :=
    List.any_eq_true.mpr ⟨p, pm, by simp [lo, hi]⟩
  dsimp only at o
  rw [onAny] at o
  exact absurd o (by decide)

/-- Copy of `Pid1Entries.since_quiet`, from the source facts: the anchor step, PID 1's own, and a
stay with no SYSCALL make no PID-1 call that completes. -/
theorem since_quiet {r : Row}
    (off : Coverage.syscallRows.all (fun row =>
      !((r.live ++ r.anchors).any (fun p => decide (p.lo ≤ row.1) && decide (row.1 ≤ p.hi)))) = true)
    {h0 : List Edge} {e0 : Edge} {rest : List Edge} {s i}
    (src : SourceFacts (h0 ++ e0 :: rest) s) (dec : e0.decision = .run i)
    (stay : ∀ pre x post, rest = pre ++ x :: post → ∀ ctx', Here x.before ctx' →
      ReleasePC.reached ctx'.RIP.toNat = true →
      ∃ p ∈ r.live ++ r.anchors, onSpan (h0 ++ e0 :: pre) ctx' p) :
    ∀ y ∈ e0 :: rest, QuietEdge y := by
  have quietRest := stay_nocall off src rfl stay
  intro y mem c call pid
  rcases List.mem_cons.mp mem with eq | m
  · subst eq
    exact (no_call_of_run dec call).elim
  · exact (quietRest y m c call pid).elim

end ProvableZdr.Gate.Proof.Sub.ChildSetup.ReqAtFormat
