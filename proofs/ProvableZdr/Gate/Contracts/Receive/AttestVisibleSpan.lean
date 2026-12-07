import ProvableZdr.Gate.Contracts.Wire.AttestRecordHistory
import ProvableZdr.Gate.Contracts.CallSetup.ParentVisibility
import ProvableZdr.Gate.Contracts.CallSetup.PhaseEntrySources

namespace ProvableZdr.Gate.Proof.Receive
open Spec Spec.Gate LinuxUser LinuxUserProofs CallSetup
open ProvableZdr.Gate.Contracts.Wire

/-- In a child-free interval with a visible parent, every accepted user
instruction is a PID 1 instruction, including after scheduler interleavings. -/
theorem attest_visible_run {pre rows t w} (inv : Invariant installed (pre ++ rows) t w)
    (free : outstandingChild pre = none) (visible : ∀ e ∈ rows, ∃ pc, parentAt e.before pc)
    {e i} (member : e ∈ rows) (choice : e.decision = .run i) :
    parentInstruction e = some e.before.RIP := by
  obtain ⟨left,right,split⟩ := List.append_of_mem member
  let start := pre ++ left
  have full : pre ++ rows = start ++ e :: right := by simp [start,split]
  obtain ⟨v,archive⟩ := inv.prefix start.length e (by simp [full])
  have before : Invariant installed start e.before v := by simpa [full] using archive
  have still : outstandingChild start = none := (outstanding_visible_suffix
    (pre := pre) (fun f (mem : f ∈ left) => visible f (split ▸ List.mem_append_left _ mem))).trans free
  have domain : ProcessDomain e.before.external none := still ▸ before.endpoint.refined.lifetime.domain
  have ran := (last_segment (e := e) (full ▸ inv.reached)).1
  rw [choice] at ran
  obtain ⟨tid,task,cur,found,user,_⟩ := VM.engine_run_user ran
  obtain rfl := domain.onlyTask _ _ found
  simp [parentInstruction,choice,cur,found,user,Task.Phase.isUser]

/-- Construct the encoder's actual span from the recorded instruction list.
The first dispatcher instruction supplies the child-free initial lifetime. -/
theorem attest_span_of_visible {pre first tail t w pc exits}
    (inv : Invariant installed (pre ++ first :: tail) t w) (record : parentInstruction first = some pc)
    (outside : ¬ChildWindow pc.toNat) (visible : ∀ e ∈ first :: tail, ∃ ip, parentAt e.before ip)
    (off : ∀ ip ∈ (first :: tail).filterMap parentInstruction, ip ∉ exits) :
    AttestGateSpan pc exits pre first.before (pre ++ first :: tail) t := by
  obtain ⟨v,archive⟩ := inv.prefix pre.length first (by simp)
  have start : Invariant installed pre first.before v := by simpa using archive
  obtain ⟨_,_,live,atPC⟩ := parentInstruction_source record
  have free : outstandingChild pre = none := by
    cases child : outstandingChild pre with
    | none => rfl
    | some tid => exact (outside (atPC ▸ start.endpoint.refined.lifetime.parent tid child live.1 live.2)).elim
  refine .reached inv live atPC ?_
  intro e inside i run
  exact off _ (List.mem_filterMap.mpr ⟨e,inside,attest_visible_run inv free visible inside run⟩)

/-- Select a measured instruction and its following encoder span from the
recorded rows. The witness carries the source invariant for another cut. -/
theorem attest_span_from_rows {h t w} (inv : Invariant installed h t w)
    {pre rows A B pc exits} (cut : h = pre ++ rows)
    (record : rows.filterMap parentInstruction = A ++ pc :: B)
    (visible : ∀ e ∈ rows, ∃ ip, parentAt e.before ip)
    (outside : ¬ChildWindow pc.toNat) (away : ∀ ip ∈ pc :: B, ip ∉ exits) :
    ∃ front x back v, h = front ++ x :: back ∧ Invariant installed front x.before v ∧
      parentInstruction x = some pc ∧ AttestGateSpan pc exits front x.before h t := by
  obtain ⟨left,right,rfl,_,atStart⟩ := List.filterMap_eq_append_iff.mp record
  obtain ⟨idle,x,back,rfl,_,first,rest⟩ := List.filterMap_eq_cons_iff.mp atStart
  let front := (pre ++ left) ++ idle
  have split : h = front ++ x :: back := by simp [cut,front,List.append_assoc]
  obtain ⟨v,snap⟩ := inv.prefix front.length x (by simp [split])
  have start : Invariant installed front x.before v := by simpa [split] using snap
  have path : (x :: back).filterMap parentInstruction = pc :: B := by simp [first,rest]
  have span := attest_span_of_visible (split ▸ inv) first outside
    (fun e member => visible e (List.mem_append_right left (List.mem_append_right idle member)))
    (fun ip member => away ip (path ▸ member))
  exact ⟨front,x,back,v,split,start,first,split.symm ▸ span⟩

end ProvableZdr.Gate.Proof.Receive
