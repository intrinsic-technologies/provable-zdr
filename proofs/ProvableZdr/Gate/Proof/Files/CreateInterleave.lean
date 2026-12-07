import ProvableZdr.Gate.Proof.Control
import LinuxUserProofs.Instructions.Syscall
import X86Proofs.Lift.Generated.Footprints.Mov
import ProvableZdr.Gate.Contracts.CallSetup.BlockSites
import ProvableZdr.Gate.Contracts.CallSetup.FallthroughHistory

namespace ProvableZdr.Gate.Proof.Files
open Spec Spec.Gate LinuxUser CallSetup CryptoBridge

private def inputs? (e : Edge) : Option StepInputs :=
  match e.decision with | .run i => some i | _ => none

private theorem before_edge {s t pre e post} (path : DispatcherPath s (pre ++ e :: post) t) :
    DispatcherPath s pre e.before ∧ Engine.step P e.before e.decision = .next e.after e.events ∧
      DispatcherPath e.after post t := by
  induction pre generalizing s with
  | nil => cases path with | cons step _ tail => exact ⟨.nil,step,tail⟩
  | cons a pre ih =>
    cases path with
    | cons step allow tail =>
      obtain ⟨l,r⟩ := ih tail
      exact ⟨.cons step allow l,r⟩

private theorem solo_selected {s} (solo : Solo pid1 s) : Control.selected s := by
  obtain ⟨t,lookup,phase⟩ := solo.user
  exact ⟨solo.current,by simp [lookup,phase,Task.Phase.isUser]⟩

private theorem idle_slice {s steps t} (path : DispatcherPath s steps t) (solo : Solo pid1 s)
    (idle : ∀ e ∈ steps, parentInstruction e = none) : SameProcessView s t := by
  apply intervening path solo
  cases rs : steps.filterMap inputs? with
  | nil =>
    intro e mem i run
    have no := List.filterMap_eq_nil_iff.mp rs e mem
    simp [inputs?,run] at no
  | cons i rest =>
    obtain ⟨pre,e,post,rfl,before,found,_⟩ := List.filterMap_eq_cons_iff.mp rs
    have earlier := intervening (before_edge path).1 solo (by
      intro a member j run
      have no := before a member
      simp [inputs?,run] at no)
    have active := solo_selected (earlier.solo solo)
    obtain ⟨s',d,u,es⟩ := e
    cases d <;> try contradiction
    have missing := idle ⟨s',_,u,es⟩ (List.mem_append_right _ List.mem_cons_self)
    change Control.selected s' at active
    simp [parentInstruction,active.1,active.2] at missing

end ProvableZdr.Gate.Proof.Files
