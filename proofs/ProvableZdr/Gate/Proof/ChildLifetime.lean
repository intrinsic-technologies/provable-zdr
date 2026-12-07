import ProvableZdr.Gate.Proof.ProcessDomain
import ProvableZdr.Gate.Proof.ReleaseSites

namespace ProvableZdr.Gate.Proof
open Spec Spec.Gate LinuxUser

/-- A positive fork return introduces the child. Only a collecting wait4 for
that same child clears it. Errors and blocked replies retain the old bound. -/
def childAfter (child : Option Tid) (edge : Edge) : Option Tid :=
  match edge.call with
  | some c =>
    if c.tid ≠ pid1 then child else
    match c.nr, c.result with
    | 57, some n => if 0 < n then some ⟨n.toNat⟩ else child
    | 61, some n =>
      match child with
      | some tid =>
        if n = Int.ofNat tid.val ∧ c.args.arg1 = BitVec.ofNat 64 tid.val ∧ c.args.arg3 = 0
        then none else child
      | none => none
    | _, _ => child
  | none => child

def outstandingChild (h : List Edge) : Option Tid := h.foldl childAfter none

theorem outstandingChild_snoc (h : List Edge) (e : Edge) :
    outstandingChild (h ++ [e]) = childAfter (outstandingChild h) e := by
  simp [outstandingChild, List.foldl_append]

/-- The release regions in which PID 1 can execute with a child outstanding:
gate_main, syscall wrappers and cleanup; the positive parent fork path through
the wait result check; failed collection and the gate_phase error epilogue. -/
def ChildWindow (pc : Nat) : Prop :=
  (0x400000 ≤ pc ∧ pc < 0x4011a0) ∨
  (ReleasePC.parentStart ≤ pc ∧ pc ≤ 0x40389d) ∨
  (ReleasePC.overflowCleanup ≤ pc ∧ pc < ReleasePC.noChild) ∨
  (0x4057d3 ≤ pc ∧ pc < 0x406580) ∨ (0x4065a5 ≤ pc ∧ pc < 0x407000)

instance (pc : Nat) : Decidable (ChildWindow pc) := by unfold ChildWindow; infer_instance

private theorem noCallInWindow :
    ∀ row ∈ ReleasePC.cryptoCalls, ¬ ChildWindow row.1 := by decide +kernel

/-- At all prefixes the actual fork/wait history bounds both LinuxUser tables.
The PC constraint concerns the selected parent only, including after child exit
and before wait4 reaps the surviving process group. -/
structure ChildLifetime (h : List Edge) (s : KernelState) : Prop where
  domain : ProcessDomain s.external (outstandingChild h)
  parent : ∀ tid, outstandingChild h = some tid → s.external.current = some pid1 →
    (s.external.task? pid1).any (fun t => t.phase.isUser) = true → ChildWindow s.RIP.toNat
  /-- Once the outstanding child has no task after some edge, it has none at the endpoint
  unless a later PID-1 fork succeeded. A status copy that faults after the reap leaves the
  child outstanding, so `domain` alone does not record this. -/
  gone : ∀ tid m x, outstandingChild h = some tid → h[m]? = some x → outstandingChild (h.take m) = some tid →
    x.after.external.task? tid = none →
    (∀ y ∈ h.drop m, ∀ c n, y.call = some c → c.tid = pid1 → c.nr = 57 → c.result = some n → n ≤ 0) →
    s.external.task? tid = none

/-- A child kept across an edge that is not a successful PID-1 fork was already outstanding. -/
private theorem childAfter_kept {o : Option Tid} {e : Edge} {t : Tid} (after : childAfter o e = some t)
    (safe : ∀ c n, e.call = some c → c.tid = pid1 → c.nr = 57 → c.result = some n → n ≤ 0) :
    o = some t := by
  unfold childAfter at after
  cases got : e.call with
  | none => simpa [got] using after
  | some c =>
    rw [got] at after
    by_cases who : c.tid = pid1
    · simp only [who, ne_eq, not_true_eq_false, ite_false] at after
      split at after
      · rename_i n fork result
        have small := safe c n got who fork result
        simpa only [show ¬ (0 < n) by omega, ↓reduceIte] using after
      · split at after
        · split at after
          · cases after
          · exact after
        · cases after
      · exact after
    · simpa [who] using after

/-- The `gone` field across one more edge `e`: the edge named in the field may be `e` itself;
otherwise `e` must keep the absent task absent unless it is a successful PID-1 fork. -/
private theorem gone_snoc {h : List Edge} {e : Edge}
    (old : ∀ tid m x, outstandingChild h = some tid → h[m]? = some x →
      outstandingChild (h.take m) = some tid → x.after.external.task? tid = none →
      (∀ y ∈ h.drop m, ∀ c n, y.call = some c → c.tid = pid1 → c.nr = 57 → c.result = some n → n ≤ 0) →
      e.before.external.task? tid = none)
    (frame : ∀ tid, e.before.external.task? tid = none →
      (∀ c n, e.call = some c → c.tid = pid1 → c.nr = 57 → c.result = some n → n ≤ 0) →
      e.after.external.task? tid = none) :
    ∀ tid m x, outstandingChild (h ++ [e]) = some tid → (h ++ [e])[m]? = some x →
      outstandingChild ((h ++ [e]).take m) = some tid → x.after.external.task? tid = none →
      (∀ y ∈ (h ++ [e]).drop m, ∀ c n, y.call = some c → c.tid = pid1 → c.nr = 57 →
        c.result = some n → n ≤ 0) →
      e.after.external.task? tid = none := by
  intro tid m x child at_ prior absent safe
  rcases Nat.lt_trichotomy m h.length with lt | eq | gt
  · rw [List.getElem?_append_left lt] at at_
    have le : m ≤ h.length := Nat.le_of_lt lt
    rw [List.take_append_of_le_length le] at prior
    rw [List.drop_append_of_le_length le] at safe
    have last : ∀ c n, e.call = some c → c.tid = pid1 → c.nr = 57 → c.result = some n → n ≤ 0 :=
      safe e (List.mem_append_right _ List.mem_cons_self)
    rw [outstandingChild_snoc] at child
    have kept := childAfter_kept child last
    exact frame tid (old tid m x kept at_ prior absent
      (fun y member => safe y (List.mem_append_left _ member))) last
  · subst eq
    simp only [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero,
      Option.some.injEq] at at_
    subst at_
    exact absent
  · have none : (h ++ [e])[m]? = none := List.getElem?_eq_none (by simp; omega)
    rw [none] at at_
    cases at_

theorem ChildLifetime.initial {s} (layout : Control.ImageLayout [] s) : ChildLifetime [] s :=
  ⟨ProcessDomain.initial layout, by intro tid h; contradiction, by intro tid _ _ h; contradiction⟩

theorem ChildLifetime.atCall {h s target ret} (life : ChildLifetime h s)
    (selected : s.external.current = some pid1)
    (user : (s.external.task? pid1).any (fun t => t.phase.isUser) = true)
    (call : (s.RIP.toNat, target, ret) ∈ ReleasePC.cryptoCalls) :
    ProcessDomain s.external none := by
  cases child : outstandingChild h with
  | none => exact child ▸ life.domain
  | some tid => exact (noCallInWindow _ call (life.parent tid child selected user)).elim

/-- A suffix with unchanged child accounting and table domains needs only the
parent PC check at its successor. This covers child termination before wait4. -/
theorem ChildLifetime.advance {h e} (life : ChildLifetime h e.before)
    (keep : childAfter (outstandingChild h) e = outstandingChild h)
    (tasks : ∀ t, t ∈ e.after.external.tasks → t ∈ e.before.external.tasks)
    (groups : ∀ p, p ∈ e.after.external.processes → p ∈ e.before.external.processes)
    (parent : ∀ tid, outstandingChild h = some tid → e.after.external.current = some pid1 →
      (e.after.external.task? pid1).any (fun t => t.phase.isUser) = true → ChildWindow e.after.RIP.toNat) :
    ChildLifetime (h ++ [e]) e.after := by
  refine ⟨?_, ?_, gone_snoc life.gone ?_⟩
  · rw [outstandingChild_snoc, keep]; exact life.domain.of_domains tasks groups
  · rw [outstandingChild_snoc, keep]; exact parent
  · intro tid absent _
    cases now : e.after.external.task? tid with
    | none => rfl
    | some t =>
      have member := tasks tid (Std.TreeMap.mem_iff_isSome_getElem?.mpr (Option.isSome_of_eq_some now))
      have present := Std.TreeMap.mem_iff_isSome_getElem?.mp member
      change (e.before.external.task? tid).isSome = true at present
      rw [absent] at present
      cases present

theorem ChildLifetime.fork {h e tid c} (life : ChildLifetime h e.before)
    (prior : outstandingChild h = none) (observed : e.call = some c)
    (actor : c.tid = pid1) (nr : c.nr = 57) (positive : 0 < tid.val)
    (result : c.result = some (Int.ofNat tid.val))
    (tasks : ∀ t ∈ e.after.external.tasks, t = tid ∨ t ∈ e.before.external.tasks)
    (groups : ∀ p ∈ e.after.external.processes, p = tid.toProcessId ∨ p ∈ e.before.external.processes)
    (control : e.after.external.current = some pid1 →
      (e.after.external.task? pid1).any (fun t => t.phase.isUser) = true → ChildWindow e.after.RIP.toNat) :
    ChildLifetime (h ++ [e]) e.after := by
  have child : outstandingChild (h ++ [e]) = some tid := by
    simp [outstandingChild_snoc, childAfter, observed, actor, nr, result, Nat.ne_of_gt positive]
  have old : ProcessDomain e.before.external none := prior ▸ life.domain
  refine ⟨child.symm ▸ ?_, fun _ _ => control, gone_snoc life.gone ?_⟩
  rotate_left
  · intro _ _ safe
    have small := safe c _ observed actor nr result
    rw [Int.ofNat_eq_natCast] at small
    omega
  constructor
  · intro t ht
    rcases tasks t ht with rfl | mem
    · exact .inr rfl
    · exact .inl (by simpa using old.task t mem)
  · intro p hp
    rcases groups p hp with rfl | mem
    · exact .inr rfl
    · exact .inl (by simpa using old.group p mem)

end ProvableZdr.Gate.Proof
