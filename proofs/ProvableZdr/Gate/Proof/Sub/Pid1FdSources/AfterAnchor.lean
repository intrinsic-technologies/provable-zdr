import ProvableZdr.Gate.Proof.Sub.Pid1FdSources.Boot

/-! # Propagating a source fact through the suffix after a measured anchor -/

namespace ProvableZdr.Gate.Proof.Sub.Pid1FdSources
open Spec Spec.Gate LinuxUser

theorem after_anchor {C : List Edge → KernelState → Prop} {h s w pre e rest}
    (inv : Invariant installed h s w) (cut : h = pre ++ e :: rest) (start : C (pre ++ [e]) e.after)
    (next : ∀ p x tail, rest = p ++ x :: tail → C (pre ++ e :: p) x.before →
      C ((pre ++ e :: p) ++ [x]) x.after) : C h s := by
  induction rest generalizing pre e with
  | nil =>
    rcases (anchor_edge (e0 := e) (cut ▸ inv.reached)).2 with ⟨_,endAt⟩ | ⟨_,_,never,_⟩
    · exact cut ▸ endAt ▸ start
    · cases never
  | cons x rest ih =>
    obtain ⟨_,path⟩ := CallSetup.last_segment (e := e) (cut ▸ inv.reached)
    have adjacent : x.before = e.after := by cases path; rfl
    have start' := next [] x rest rfl (adjacent ▸ start)
    have cut' : h = (pre ++ [e]) ++ x :: rest := by simpa using cut
    exact ih cut' (by simpa using start') (fun p y tail split => by
      simpa only [List.append_assoc,List.singleton_append] using next (x :: p) y tail (by simp [split]))

end ProvableZdr.Gate.Proof.Sub.Pid1FdSources
