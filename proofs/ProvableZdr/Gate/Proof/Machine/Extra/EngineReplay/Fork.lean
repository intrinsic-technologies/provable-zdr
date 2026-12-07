import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Seed
import ProvableZdr.Gate.Proof.Machine.Extra.ChildTrack

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay
open Spec Spec.Gate LinuxUser

private theorem inLifetime {h pre : List Edge} {fork tail tid} (split : h = pre ++ fork :: tail)
    (live : ∀ j ≤ tail.length, outstandingChild ((pre ++ [fork]) ++ tail.take j) = some tid)
    {n : Nat} (after : pre.length < n) (bound : n ≤ h.length) : outstandingChild (h.take n) = some tid := by
  let j := n - (pre.length + 1)
  have length := congrArg List.length split
  simp only [List.length_append,List.length_cons] at length
  have index : n = (pre ++ [fork]).length + j := by simp [j]; omega
  have jBound : j ≤ tail.length := by dsimp [j]; omega
  rw [show h = (pre ++ [fork]) ++ tail from by simpa using split,index,List.take_length_add_append]
  exact live j jBound

/-- The positive fork in the reference certificate is exactly the birth in the
child-track walk, including when the process id was used on an earlier attempt. -/
theorem forkAtBirth {h tid pre f tail i req weights pre' f' tail' p}
    (reference : ForkAt h tid pre f tail i req weights)
    (split : h = pre' ++ f' :: tail') (birth : ChildTrack.Birth pre' f' tid p)
    (live : ∀ j ≤ tail'.length, outstandingChild ((pre' ++ [f']) ++ tail'.take j) = some tid) :
    pre = pre' ∧ f = f' ∧ tail = tail' ∧ i = p.attempt := by
  have left : h.take pre.length = pre := by simp [reference.split]
  have right : h.take pre'.length = pre' := by simp [split]
  have size := congrArg List.length reference.split
  have size' := congrArg List.length split
  simp only [List.length_append,List.length_cons] at size size'
  have same : pre.length = pre'.length := by
    rcases Nat.lt_trichotomy pre.length pre'.length with lt | eq | gt
    · have tracked := inLifetime reference.split reference.current lt (by omega)
      rw [right,birth.1] at tracked
      contradiction
    · exact eq
    · have tracked := inLifetime split live gt (by omega)
      exact (reference.prior (left ▸ tracked)).elim
  obtain rfl : pre = pre' := left.symm.trans (same ▸ right)
  obtain ⟨rfl,rfl⟩ := List.cons.inj (List.append_cancel_left (reference.split.symm.trans split))
  obtain ⟨_,index,_⟩ := reference.row
  obtain ⟨_,active,_⟩ := birth.2.2.2.2.1
  exact ⟨rfl,rfl,rfl,Option.some.inj (index.symm.trans active)⟩

end ProvableZdr.Gate.Proof.Extra.EngineReplay
