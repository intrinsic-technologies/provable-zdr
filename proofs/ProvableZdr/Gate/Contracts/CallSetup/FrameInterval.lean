import ProvableZdr.Gate.Contracts.CallSetup.CallStack

namespace ProvableZdr.Gate.Proof.CallSetup
open Spec Spec.Gate

/-- The edges after one particular push, tracking just the younger frames.
A pop requires a younger frame. Retiring the stack ends the interval. -/
inductive FrameInterval : List Edge → List CallFrame → Prop
  | start : FrameInterval [] []
  | keep {body above e} : FrameInterval body above → stackChange e = .keep → FrameInterval (body ++ [e]) above
  | push {body above e g} : FrameInterval body above → stackChange e = .push g → FrameInterval (body ++ [e]) (g :: above)
  | pop {body above e g} : FrameInterval body (g :: above) → stackChange e = .pop → FrameInterval (body ++ [e]) above

/-- Locate the occurrence of the push that still occupies this depth.
The suffix may contain other, even identical, CALL edges. -/
theorem callStack_interval {h above below} {f : CallFrame} (shape : callStack h = above ++ f :: below) :
    ∃ pre body, h = pre ++ f.edge :: body ∧ stackChange f.edge = .push f ∧
      callStack pre = below ∧ FrameInterval body above := by
  let witness (hist : List Edge) (a : List CallFrame) := ∃ pre body, hist = pre ++ f.edge :: body ∧
    stackChange f.edge = .push f ∧ callStack pre = below ∧ FrameInterval body a
  have rev (hist : List Edge) : ∀ a, callStack hist.reverse = a ++ f :: below → witness hist.reverse a := by
    induction hist with
    | nil =>
      intro a eq
      cases a <;> contradiction
    | cons e rest ih =>
      intro a eq
      rw [List.reverse_cons,callStack_snoc] at eq
      rw [List.reverse_cons]
      have extend {a old : List CallFrame} (past : callStack rest.reverse = old ++ f :: below)
          (carry : ∀ body, FrameInterval body old → FrameInterval (body ++ [e]) a) :
          witness (rest.reverse ++ [e]) a := by
        obtain ⟨pre,body,eq,push,depth,interval⟩ := ih _ past
        exact ⟨pre,body ++ [e],by rw [eq,List.append_assoc]; rfl,push,depth,carry body interval⟩
      cases action : stackChange e with
      | keep =>
        apply extend (by simpa only [action,adjustStack] using eq : callStack rest.reverse = a ++ f :: below)
        exact fun _ prior => .keep prior action
      | retire =>
        cases a <;> simp [action,adjustStack] at eq
      | pop =>
        cases old : callStack rest.reverse with
        | nil => cases a <;> simp [old,action,adjustStack] at eq
        | cons g tail =>
          have after : tail = a ++ f :: below := by simpa only [action,adjustStack,old,List.tail_cons] using eq
          apply extend (show callStack rest.reverse = (g :: a) ++ f :: below by rw [old,after]; rfl)
          exact fun _ prior => .pop prior action
      | push g =>
        have pushed : g :: callStack rest.reverse = a ++ f :: below := by simpa only [action,adjustStack] using eq
        cases a with
        | nil =>
          obtain ⟨same,prior⟩ := List.cons.inj pushed
          subst g
          have singleton : f ∈ callStack ([e] : List Edge) := by
            change f ∈ adjustStack [] (stackChange e)
            rw [action]
            exact List.mem_cons_self
          have origin := List.mem_singleton.mp (callStack_origin singleton).1
          refine ⟨rest.reverse,[],?_,origin ▸ action,prior,.start⟩
          rw [origin]
        | cons head others =>
          obtain ⟨same,prior⟩ := List.cons.inj pushed
          subst head
          exact extend prior (fun _ interval => .push interval action)
  have done := rev h.reverse above
  rw [List.reverse_reverse] at done
  exact done shape

end ProvableZdr.Gate.Proof.CallSetup
