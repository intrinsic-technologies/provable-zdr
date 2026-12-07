import ProvableZdr.Llama2c.Main.Exit.Block

namespace ProvableZdr.Llama2c.Main.Exit.Targets
open X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM Img

private def jump (count : Sym → Nat) (f : Sym) : Target → Bool
  | .local b => decide (b < count f)
  | .fn g => decide (0 < count g)
  | _ => false

private def call (count : Sym → Nat) (f : Sym) : Target → Bool
  | .sys | .trap => true
  | t => jump count f t

/-- Direct user transfers stay in the named closure. A count of zero excludes
    the function. The count also bounds local targets within a member. -/
def targets (count : Sym → Nat) (f : Sym) : {n : Nat} → Body KernelData n → Bool
  | _, .letOp _ _ next => targets count f next
  | _, .terminate (.br e) => jump count f e.target
  | _, .terminate (.condBr _ l r) => jump count f l.target && jump count f r.target
  | _, .terminate (.switchBr _ es) => es.all fun e => jump count f e.2.target
  | _, .terminate (.switchCall _ es k) => es.all (fun e => call count f e.2.target) && jump count f k.target
  | _, .terminate (.call e k) => call count f e.target && jump count f k.target
  | _, .terminate (.ret ..) => true

def jumpAllowed (count : Sym → Nat) : Target → Prop
  | .local _ => True
  | .fn g => 0 < count g
  | _ => False

def callAllowed (count : Sym → Nat) : Target → Prop
  | .sys | .trap => True
  | t => jumpAllowed count t

def allowed (count : Sym → Nat) : Transfer Value KernelData Target Target.sig Reg.count → Prop
  | .jump loc => jumpAllowed count loc.label
  | .call loc _ => callAllowed count loc.label
  | _ => True

private theorem branch {count f n} (e : Edge Target Target.sig n)
    (checked : targets count f (.terminate (.br e)) = true) : jumpAllowed count e.target := by
  obtain ⟨target,args⟩ := e
  cases target with
  | «local» _ => trivial
  | fn g => exact of_decide_eq_true (p := 0 < count g) checked
  | dyn | sys | trap | sigreturn => contradiction

private theorem callee {count f n} (e : Edge Target Target.sig n) (k : Cont Target Target.sig Reg.count n)
    (checked : targets count f (.terminate (.call e k)) = true) : callAllowed count e.target := by
  have left := (Bool.and_eq_true_iff.mp checked).1
  obtain ⟨target,args⟩ := e
  cases target with
  | «local» _ | sys | trap => trivial
  | fn g => exact of_decide_eq_true (p := 0 < count g) left
  | dyn | sigreturn => contradiction

theorem evalAllowed {count f n} (body : Body KernelData n) (checked : targets count f body = true)
    (v : Values Value n) (k : KernelData) : allowed count (body.eval (dialect code) v k) := by
  induction body generalizing k with
  | letOp op args next ih =>
    simp only [Block.eval]
    split
    · exact ih checked _ _
    · trivial
  | terminate term =>
    cases term with
    | br e => exact branch e checked
    | condBr i yes no =>
      obtain ⟨hy,hn⟩ := Bool.and_eq_true_iff.mp checked
      simp only [Block.eval,Terminator.eval]; split
      · exact branch yes hy
      · exact branch no hn
    | switchBr i es =>
      simp only [Block.eval,Terminator.eval]; split
      · rename_i e found
        exact branch e (List.all_eq_true.mp checked _ (mem_of_lookup_edge found))
      · trivial
    | switchCall i es cont =>
      obtain ⟨cases_,resume⟩ := Bool.and_eq_true_iff.mp checked
      simp only [Block.eval,Terminator.eval]; split
      · rename_i e found
        exact callee e cont (Bool.and_eq_true_iff.mpr ⟨List.all_eq_true.mp cases_ _ (mem_of_lookup_edge found),resume⟩)
      · trivial
    | call e cont => exact callee e cont checked
    | ret _ _ => trivial


theorem advance {count f n} {body : Body KernelData n} (checked : targets count f body = true)
    {c k args m} (go : body.advance (dialect code) k args m = some c) :
    targets count f c.body = true := by
  induction k generalizing n m with
  | zero => cases go; exact checked
  | succ k ih =>
    cases body with
    | terminate term => cases go; exact checked
    | letOp op operands tail =>
      simp only [Block.advance,dialect_eval] at go
      split at go
      · exact ih (body:=tail) checked go
      · contradiction

end ProvableZdr.Llama2c.Main.Exit.Targets
