import X86Proofs.VM.Func

namespace ProvableZdr.Gate.ChildControl
open X86Proofs X86Proofs.CFG X86Proofs.VM

inductive Transfer
  | jump (b : Nat)
  | branch (yes no : Nat)
  | invoke (callee : Sym) (ret : Nat)
  deriving DecidableEq

/-- Forget the register arguments, but retain both conditional edges and the called symbol. -/
def transfer {σ : Type} {n : Nat} (body : Body σ n) : Option Transfer :=
  match body with
  | .letOp _ _ next => transfer next
  | .terminate (.br ⟨.local b, _⟩) => some (.jump b)
  | .terminate (.condBr _ ⟨.local yes, _⟩ ⟨.local no, _⟩) => some (.branch yes no)
  | .terminate (.call ⟨.fn callee, _⟩ cont) => do
    let .local ret := cont.target | none
    return .invoke callee ret
  | _ => none

def execName : Sym := "f_400240"

/-- An intraprocedural path up to the first execve or the shared child failure reporter.
A returned syscall resumes at its continuation. Both conditional successors are possible. -/
inductive Route (reportAt : Nat) (edges : Nat → Option Transfer) : Nat → List Sym → Bool → Prop
  | report : Route reportAt edges reportAt [] false
  | exec {b r} (h : edges b = some (.invoke execName r)) : Route reportAt edges b [] true
  | jump {b r cs ok} (h : edges b = some (.jump r)) (tail : Route reportAt edges r cs ok) :
      Route reportAt edges b cs ok
  | branch {b yes no r cs ok} (h : edges b = some (.branch yes no))
      (chosen : r = yes ∨ r = no) (tail : Route reportAt edges r cs ok) : Route reportAt edges b cs ok
  | invoke {b r f cs ok} (h : edges b = some (.invoke f r)) (other : f ≠ execName)
      (tail : Route reportAt edges r cs ok) : Route reportAt edges b (f :: cs) ok

end ProvableZdr.Gate.ChildControl
