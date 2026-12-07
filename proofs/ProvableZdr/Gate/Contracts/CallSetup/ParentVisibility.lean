import ProvableZdr.Gate.Contracts.CallSetup.InstructionHistory

namespace ProvableZdr.Gate.Proof.CallSetup
open Spec Spec.Gate LinuxUser

/-- The saved syscall entry is outside the visible active/parked parent
contexts used by instruction_history. -/
theorem pending_parent_hidden {s : KernelState} (call : KernelData.PendingSyscall s.external pid1) :
    Control.scrubContext s = none := by
  have present : s.external.task? pid1 = some call.task := Option.get_mem call.present
  have observed : call.task.phase.syscallEntry? = some call.entry := Option.get_mem call.pending
  cases phase : call.task.phase <;> simp_all [Control.scrubContext,Task.Phase.syscallEntry?]

/-- A visible parent is running or parked in user mode. A reply or resume
on that edge cannot consume a syscall issued by PID 1. -/
theorem visible_call_other {e : Edge} {pc c} (seen : parentAt e.before pc) (observed : e.call = some c) :
    c.tid ≠ pid1 := by
  obtain ⟨ctx,visible,_⟩ := seen
  cases e with
  | mk s d u es =>
    cases d <;> try (unfold Edge.call at observed; contradiction)
    case reply answers =>
      cases cur : s.external.current with
      | none => simp [Edge.call,cur] at observed
      | some tid =>
        cases pend : s.external.pendingSyscall? tid with
        | none => simp [Edge.call,cur,pend] at observed
        | some caller =>
          simp [Edge.call,cur,pend] at observed
          cases observed
          intro eq
          change tid = pid1 at eq
          subst tid
          change Control.scrubContext s = some ctx at visible
          rw [pending_parent_hidden caller] at visible
          contradiction
    case resume tid answers =>
      cases found : s.external.task? tid with
      | none => simp [Edge.call,found] at observed
      | some task =>
        cases phase : task.phase <;> simp [Edge.call,found,phase] at observed
        case blocked entry blocked =>
          cases observed
          intro eq
          change tid = pid1 at eq
          subst tid
          change Control.scrubContext s = some ctx at visible
          simp [Control.scrubContext,found,phase] at visible

/-- Child accounting is constant across any path whose pre-states all have a
visible PID-1 context, even when the child runs or returns from a syscall. -/
theorem outstanding_visible_suffix {pre suffix : List Edge}
    (visible : ∀ e ∈ suffix, ∃ pc, parentAt e.before pc) :
    outstandingChild (pre ++ suffix) = outstandingChild pre := by
  unfold outstandingChild
  rw [List.foldl_append]
  generalize List.foldl childAfter none pre = child
  induction suffix generalizing child with
  | nil => rfl
  | cons e tail ih =>
    obtain ⟨pc,seen⟩ := visible e List.mem_cons_self
    have keep : childAfter child e = child := by
      cases call : e.call with
      | none => simp [childAfter,call]
      | some c => simp [childAfter,call,visible_call_other seen call]
    rw [List.foldl_cons,keep]
    exact ih (fun f mem => visible f (List.mem_cons_of_mem _ mem)) child

end ProvableZdr.Gate.Proof.CallSetup
