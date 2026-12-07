import ProvableZdr.Gate.Proof.Invariant

namespace ProvableZdr.Gate.Contracts.Wire
open Spec Spec.Gate Proof LinuxUser

private theorem mem_later {h pre tail : List Edge} {e later : Edge} {i : Nat}
    (split : h = pre ++ e :: tail) (found : h[i]? = some later) (lt : pre.length < i) :
    later ∈ tail := by
  rw [split,List.getElem?_append_right (by omega)] at found
  rw [show i - pre.length = (i - pre.length - 1) + 1 by omega,List.getElem?_cons_succ] at found
  exact List.mem_of_getElem? found

/-- Two last-wire-call witnesses for the same prefix identify the same
occurrence even when an instruction address or complete edge repeats. -/
theorem last_wire_call_unique {h p q a b api api' mode mode'}
    (left : LastWireCall h p a api mode) (right : LastWireCall h q b api' mode') : p = q ∧ a = b := by
  obtain ⟨tail,split,act,run,pc,last,_⟩ := left
  obtain ⟨rest,cut,act',run',pc',last',_⟩ := right
  have first : h[p.length]? = some a := by simp [split]
  have second : h[q.length]? = some b := by simp [cut]
  have equal : p.length = q.length := by
    rcases Nat.lt_trichotomy p.length q.length with less | same | more
    · exact (last b (mem_later split second less) act' run' pc').elim
    · exact same
    · exact (last' a (mem_later cut first more) act run pc).elim
  have pre : h.take p.length = p := by simp [split]
  have other : h.take q.length = q := by simp [cut]
  rw [equal] at first pre
  exact ⟨pre.symm.trans other,Option.some.inj (first.symm.trans second)⟩

end ProvableZdr.Gate.Contracts.Wire
