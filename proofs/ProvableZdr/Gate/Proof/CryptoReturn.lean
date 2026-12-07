import ProvableZdr.Gate.Proof.Crypto.Observed
import LinuxUserProofs.Bridge.Call

namespace ProvableZdr.Gate.Proof
open Spec Spec.Gate LinuxUser LinuxUserProofs.Bridge

theorem acceptedEdges_snoc {tid start suffix s d u es}
    (edges : CryptoBridge.Edges tid (fun _ _ _ => True) start suffix s)
    (step : Engine.step P s d = .next u es) :
    CryptoBridge.Edges tid (fun _ _ _ => True) start (suffix ++ [⟨s,d,u,es⟩]) u := by
  induction edges with
  | nil => exact .cons step (fun _ => trivial) .nil
  | cons head allow tail ih => exact .cons head allow (ih step)

private abbrev AtReturn (pc sp : Nat) (k : KernelState) : Prop :=
  ParentUser k ∧ k.RIP.toNat = pc ∧ reg k .rsp = sp

private theorem UntilReturn.eq_of_at {pc sp k t} (interval : UntilReturn pc sp k t)
    (atPC : AtReturn pc sp k) : t = k := by
  cases interval with
  | returned => rfl
  | more away => exact (away atPC).elim

/-- Transport a certified bare-machine call to the endpoint of the gate's first-return
interval. A live state is inside the invocation, including while PID 1 is parked.
The returned relation identifies the continuation even when more decisions follow. -/
theorem UntilReturn.of_path [X86.Machine.Bindings] {pc sp : Nat} {b : X86.UserProcess.ReturnBoundary}
    {forms : X86.Machine.RamState → Prop} {live done : X86.Machine.RamState → KernelState → Prop}
    (cert : Certificate pid1 b (fun _ _ _ => True) forms live done)
    (inside : ∀ {r k}, live r k → ¬ AtReturn pc sp k)
    (outside : ∀ {r k}, done r k → AtReturn pc sp k)
    {k t : KernelState} (interval : UntilReturn pc sp k t)
    {r f n} (path : Path b n r f) (entry : live r k) : done f t := by
  induction interval generalizing r n with
  | returned parent ip rsp => exact (inside entry ⟨parent, ip, rsp⟩).elim
  | @more k d u es t _ step tail ih =>
    by_cases selected : ∃ i, d = .run i ∧ k.external.current = some pid1
    · obtain ⟨i, rfl, current⟩ := selected
      have form := cert.covered entry current
      cases path with
      | next first rest =>
        obtain ⟨v, ordinary, next⟩ := cert.advance entry current form first i
        obtain ⟨rfl, rfl⟩ := Step.Result.next.inj (step.symm.trans ordinary.step)
        exact ih rest next
      | last lastStep =>
        obtain ⟨v, ordinary, final⟩ := cert.finish entry current form lastStep i
        obtain ⟨rfl, rfl⟩ := Step.Result.next.inj (step.symm.trans ordinary.step)
        exact (tail.eq_of_at (outside final)) ▸ final
    · have other : ∀ i, d = .run i → k.external.current ≠ some pid1 :=
        fun i hd hc => selected ⟨i, hd, hc⟩
      exact ih path (cert.frame entry other step trivial)

end ProvableZdr.Gate.Proof
