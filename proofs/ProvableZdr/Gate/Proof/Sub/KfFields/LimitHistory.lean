import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay
import ProvableZdr.Gate.Proof.Sub.KfFields.ExecLimits
import ProvableZdr.Gate.Proof.Sub.KfFields.LimitFrames

namespace ProvableZdr.Gate.Proof.Sub.KfFields.ExecLimits
open Spec Spec.Gate LinuxUser LinuxUserProofs KernelFrame

/-- Recover the literal boot limit map of PID 1 at any point in this history.
The reply premise covers the whole edge, including delivery and staged exit. -/
theorem init_limits {h s b} (reached : Reached installed h s) (origin : Extra.EngineReplay.Origin h s b)
    (archive : ∀ e ∈ h, MachineInv e.before)
    (reply : ∀ (e : Edge), e ∈ h → ∀ a, e.decision = .reply a →
      Back .namespaceInit e.before.external e.after.external) :
    ∀ p, s.external.process? .namespaceInit = some p → p.limits = b.limits := by
  induction reached with
  | boot =>
    exact fun _ row => boot origin.2 row
  | @snoc h s d u es reached edge ih =>
    let e : Edge := ⟨s,d,u,es⟩
    have mem : e ∈ h ++ [e] := by simp
    have source : Extra.EngineReplay.Origin h s b := by
      refine ⟨origin.1,?_⟩
      cases h <;> exact origin.2
    have prior := ih source (fun x hx => archive x (List.mem_append_left _ hx))
      (fun x hx => reply x (List.mem_append_left _ hx))
    have frame : Back .namespaceInit s.external u.external := by
      by_cases syscall : ∃ a, d = .reply a
      · obtain ⟨a,yes⟩ := syscall
        exact reply e mem a yes
      · exact other_step (archive e mem) _ edge (fun a yes => syscall ⟨a,yes⟩)
    intro p found
    obtain ⟨before,row,limits⟩ := Option.map_eq_some_iff.mp (frame p.limits (by simp [found]))
    exact limits.symm.trans (prior before row)

end ProvableZdr.Gate.Proof.Sub.KfFields.ExecLimits
