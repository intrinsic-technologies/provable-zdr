import ProvableZdr.Gate.Proof.Sub.ChildExec.CredentialOperandTrace
import ProvableZdr.Gate.Proof.Sub.ChildExec.CredentialProjection

namespace ProvableZdr.Gate.Proof.Sub.ChildExec
open Spec Spec.Gate LinuxUser LinuxUserProofs Syscalls Extra Extra.ChildTrack

private theorem prior_to_last {tid p start tail e state j}
    (walk : Walk rules tid p start (tail ++ [e]) (.setup j) state) :
    ∃ k, Walk rules tid p start tail (.setup k) e.before := by
  generalize cut : tail ++ [e] = xs at walk
  generalize tag : Phase.setup j = ph at walk
  cases walk with
  | born => simp at cut
  | @step ys a b last prev ran change held =>
    obtain ⟨rfl,rfl⟩ := List.append_singleton_inj.mp cut
    cases tag
    cases a with
    | setup k => exact ⟨k,prev⟩
    | reporter k | engine | engineExit | loaderDeath | killed | reporterExit | retired => cases change

/-- The same setup walk at the source of a specified edge occurrence. -/
theorem setup_at_occurrence {tid p start before e after_ state j}
    (walk : Walk rules tid p start (before ++ e :: after_) (.setup j) state) :
    ∃ k, Walk rules tid p start before (.setup k) e.before := by
  have aux (back : List Edge) {v n}
      (w : Walk rules tid p start (before ++ e :: back.reverse) (.setup n) v) :
      ∃ k, Walk rules tid p start before (.setup k) e.before := by
    induction back generalizing v n with
    | nil => exact prior_to_last w
    | cons last xs ih =>
      have split : before ++ e :: (last :: xs).reverse = (before ++ e :: xs.reverse) ++ [last] := by simp
      obtain ⟨k,prev⟩ := prior_to_last (split ▸ w)
      exact ih prev
  exact aux after_.reverse (by simpa using walk)

/-- The actual return observation. Its arguments follow independently from
the measured binary and the selected fork's history. -/
def ZeroSetter (tid : Tid) (kind : Setresid.Kind) (e : Edge) : Prop :=
  ∃ answers raw, e.decision = .reply answers ∧ e.call = some ⟨tid,(setresNumber kind).toNat,raw,some 0⟩

theorem ZeroSetter.site {h s w pre f tail past e rest tid p j kind}
    (inv : Invariant installed h s w) (other : tid ≠ pid1)
    (cut : h = pre ++ f :: tail) (birth : Birth pre f tid p)
    (live : ∀ k ≤ tail.length, outstandingChild ((pre ++ [f]) ++ tail.take k) = some tid)
    (walk : Walk rules tid p f.after tail (.setup j) s) (atEdge : tail = past ++ e :: rest)
    (obs : ZeroSetter tid kind e) : DropSite tid kind e := by
  obtain ⟨answers,raw,reply,seen⟩ := obs
  refine ⟨answers,raw,reply,seen,?_⟩
  obtain ⟨k,prior⟩ := setup_at_occurrence (atEdge ▸ walk)
  have hist : h = ((pre ++ [f]) ++ past) ++ e :: rest := by simp [cut,atEdge]
  obtain ⟨v,before⟩ := inv.prefix ((pre ++ [f]) ++ past).length e (by rw [hist]; simp)
  rw [hist,List.take_left] at before
  have childLive : ∀ n ≤ past.length, outstandingChild ((pre ++ [f]) ++ past.take n) = some tid := by
    intro n bound
    have bound' : n ≤ tail.length := by rw [atEdge]; simp; omega
    simpa only [atEdge,List.take_append_of_le_length bound] using live n bound'
  obtain ⟨call,_,number,arguments,_⟩ := Contracts.Attempt.call_reply reply seen
  change raw = Engine.syscallArguments call.entry.context at arguments
  rw [arguments]
  exact CredentialConfig.packet_along before other (by simp) birth childLive prior kind call
    (BitVec.eq_of_toNat_eq number.symm)

/-- An observed pair of successful setter replies suffices: the remaining
trace obligation contains only their order, return codes, and intervening call numbers. -/
def OrderedDrops (tid : Tid) (tail : List Edge) : Prop :=
  ∃ early group middle user late, tail = early ++ group :: (middle ++ user :: late) ∧
    ZeroSetter tid .group group ∧ ZeroSetter tid .user user ∧
    ∀ e ∈ early ++ middle ++ late, ∀ a, e.decision = .reply a → OrdinaryCredentialCalls tid e

theorem OrderedDrops.measured {h s w pre f tail tid p j}
    (inv : Invariant installed h s w) (other : tid ≠ pid1)
    (cut : h = pre ++ f :: tail) (birth : Birth pre f tid p)
    (live : ∀ k ≤ tail.length, outstandingChild ((pre ++ [f]) ++ tail.take k) = some tid)
    (walk : Walk rules tid p f.after tail (.setup j) s) (obs : OrderedDrops tid tail) :
    MeasuredDrops tid tail := by
  obtain ⟨early,g,middle,u,late,parts,group,user,ordinary⟩ := obs
  refine ⟨early,g,middle,u,late,parts,group.site inv other cut birth live walk parts,?_,ordinary⟩
  exact user.site inv other cut birth live walk (past := early ++ g :: middle) (rest := late)
    (by simp [parts,List.append_assoc])

def OrderedDropsAtExec (h : List Edge) (s : KernelState) (tid : Tid) : Prop :=
  ∀ {pre f tail p}, h = pre ++ f :: tail → Birth pre f tid p →
    (∀ i ≤ tail.length, outstandingChild ((pre ++ [f]) ++ tail.take i) = some tid) →
    Walk rules tid p f.after tail (.setup 3) s → OrderedDrops tid tail

theorem dropSites_of_order {h s w tid} (inv : Invariant installed h s w) (order : OrderedDropsAtExec h s tid) :
    DropSitesAtExec h s tid := by
  intro pre f tail p cut birth live walk
  have other : tid ≠ pid1 := by
    intro eq
    exact (by decide : ¬ 1 < pid1.val) (eq ▸ birth.2.1)
  exact (order cut birth live walk).measured inv other cut birth live walk

end ProvableZdr.Gate.Proof.Sub.ChildExec
