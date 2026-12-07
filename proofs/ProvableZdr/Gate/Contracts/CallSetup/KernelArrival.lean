import ProvableZdr.Gate.Contracts.CallSetup.VisibleChild
import ProvableZdr.Gate.Contracts.CallSetup.VisiblePeer
import ProvableZdr.Gate.Contracts.CallSetup.LastArrival
import ProvableZdr.Gate.Contracts.CallSetup.PhaseEntrySources
import ProvableZdr.Gate.LinuxLemmas.ExternalPipe

namespace ProvableZdr.Gate.Proof.CallSetup
open Spec Spec.Gate LinuxUser LinuxUserProofs

/-- A decision which can install a previously hidden parent user context. -/
def installsContext (d : Decision) : Prop :=
  (∃ a, d = .reply a) ∨ (∃ tid a, d = .resume tid a) ∨ (∃ tid, d = .schedule tid)

/-- At a new visible PC with no child left, an unrecorded arrival has to install
a previously hidden parent context. The child may have been collected on this edge. -/
theorem hidden_context_origin {pre w} {e : Edge} {target}
    (inv : Invariant installed pre e.before w) (clear : outstandingChild (pre ++ [e]) = none)
    (step : Engine.step P e.before e.decision = .next e.after e.events)
    (arrived : parentAt e.after target) (quiet : parentInstruction e = none) (changed : ¬parentAt e.before target) :
    Control.scrubContext e.before = none ∧ installsContext e.decision := by
  have empty : Control.scrubContext e.before = none := by
    cases ctx : Control.scrubContext e.before with
    | none => rfl
    | some saved =>
      have atOld : parentAt e.before saved.RIP := ⟨_,ctx,rfl⟩
      have vis : ∀ f ∈ [e], ∃ pc, parentAt f.before pc := by simpa using Exists.intro _ atOld
      have prior : outstandingChild pre = none := (outstanding_visible_suffix vis).symm.trans clear
      have same := visible_parent_peer inv prior ctx quiet step
      obtain ⟨capture,last,rip⟩ := arrived
      exact (changed ⟨_,same ▸ last,rip⟩).elim
  refine ⟨empty,?_⟩
  have external (d : (∃ id a, e.decision = .network id a) ∨ (∃ file a, e.decision = .trigger file a) ∨
      (∃ pid, e.decision = .reapExternal pid)) : False := by
    have same := (wrapper_peer_of_external step d ⟨e,0⟩ quiet).1
    obtain ⟨ctx,visible,_⟩ := arrived
    rw [same,empty] at visible
    contradiction
  cases choice : e.decision with
  | reply a => exact .inl ⟨_,rfl⟩
  | resume tid a => exact .inr (.inl ⟨_,_,rfl⟩)
  | schedule tid => exact .inr (.inr ⟨_,rfl⟩)
  | network id a => exact (external (.inl ⟨_,_,choice⟩)).elim
  | trigger file a => exact (external (.inr (.inl ⟨_,_,choice⟩))).elim
  | externalPipeEnd _ => external_pipe_end
  | reapExternal pid => exact (external (.inr (.inr ⟨_,choice⟩))).elim
  | run i =>
    have noCall : e.call = none := by simp [Edge.call,choice]
    have prior : outstandingChild pre = none := by simpa [outstandingChild_snoc,childAfter,noCall] using clear
    have dom : ProcessDomain e.before.external none := prior ▸ inv.endpoint.refined.lifetime.domain
    rw [choice] at step
    obtain ⟨tid,t,cur,found,user,_⟩ := VM.engine_run_user step
    obtain rfl := dom.onlyTask _ _ found
    have active : Control.selected e.before := ⟨cur,by simp [found,user,Task.Phase.isUser]⟩
    rw [Control.activeContext active.1 active.2] at empty
    contradiction

theorem selected_outside_no_child {h s w} (inv : Invariant installed h s w)
    (sel : Control.selected s) (out : ¬ChildWindow s.RIP.toNat) : outstandingChild h = none := by
  cases child : outstandingChild h with
  | none => rfl
  | some tid => exact (out (inv.endpoint.refined.lifetime.parent tid child sel.1 sel.2)).elim

/-- Backward classification of the actual last arrival at a selected gate PC
outside the child window. This applies to both dispatcher targets and to
the getrandom continuation. No control-transfer coverage premise is needed. -/
theorem last_parent_or_kernel {h s w} (inv : Invariant installed h s w) (sel : Control.selected s)
    (out : ¬ChildWindow s.RIP.toNat) (away : s.RIP ≠ 0x400000) :
    ∃ pre e idle cursor, h = pre ++ e :: idle ∧ Invariant installed pre e.before cursor ∧
      Engine.step P e.before e.decision = .next e.after e.events ∧ parentAt e.after s.RIP ∧
      (∀ x ∈ idle, idleAt x s.RIP) ∧
      (parentInstruction e = some e.before.RIP ∨
        (Control.scrubContext e.before = none ∧ installsContext e.decision)) := by
  have clear := selected_outside_no_child inv sel out
  obtain ⟨pre,e,idle,c,rfl,src,step,pos,changed,rest,_⟩ := last_arrival inv away
    ⟨_,Control.activeContext sel.1 sel.2,rfl⟩
  refine ⟨pre,e,idle,c,rfl,src,step,pos,rest,?_⟩
  cases recorded : parentInstruction e with
  | some pc =>
    obtain ⟨_,_,_,ip⟩ := parentInstruction_source recorded
    exact .inl (congrArg some ip.symm)
  | none =>
    have vis : ∀ f ∈ idle, ∃ pc, parentAt f.before pc := fun f mem => ⟨_,(rest f mem).2.1⟩
    have after := outstanding_visible_suffix (pre := pre ++ [e]) vis
    simp only [List.append_assoc,List.cons_append,List.nil_append] at after
    exact .inr (hidden_context_origin src (after.symm.trans clear) step pos recorded (fun old => changed ⟨recorded,old⟩))

end ProvableZdr.Gate.Proof.CallSetup
