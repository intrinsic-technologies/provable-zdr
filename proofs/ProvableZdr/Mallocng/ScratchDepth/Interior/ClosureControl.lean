import ProvableZdr.Mallocng.ScratchDepth.Interior.ClosureCertificate

namespace ProvableZdr.Mallocng.ScratchDepth.Interior
open X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM ProvableZdr.Llama2c.Img

namespace ClosureCertificate

private def jumpAllowed (count : Sym → Nat) : Target → Prop
  | .local _ => True
  | .fn g => 0 < count g
  | _ => False

private def callAllowed (count : Sym → Nat) : Target → Prop
  | .sys | .trap => True
  | t => jumpAllowed count t

private def allowed (count : Sym → Nat) : Transfer Value KernelData Target Target.sig Reg.count → Prop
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

private theorem evalAllowed {count f n} (body : Body KernelData n) (checked : targets count f body = true)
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

structure InFunction (C : ClosureCertificate) (outer : List (Frame KernelData)) (t : Thread KernelData) : Prop where
  fn : C.Member t.fn
  callers : Callers C.Member outer t.stack

private theorem inBlock {C : ClosureCertificate} {f b v k stack outer t}
    (en : Thread.enter image f b v k stack = some t)
    (fn : C.Member f) (prior : Callers C.Member outer stack) : InFunction C outer t := by
  obtain ⟨_,_,_,_,rfl⟩ := Thread.enter_eq_some en
  exact ⟨fn,prior⟩

private theorem inFunc {C : ClosureCertificate} {f v k stack outer t} (en : Thread.enterFn image f v k stack = some t)
    (fn : C.Member f) (prior : Callers C.Member outer stack) : InFunction C outer t := by
  obtain ⟨_,_,_,_,rfl⟩ := Thread.enterFn_eq_some en
  exact ⟨fn,prior⟩

private theorem branchNext {C : ClosureCertificate} {f b frames outer u} (member : C.Member f) (prior : Callers C.Member outer frames)
    (tr : Transfer Value KernelData Target Target.sig Reg.count) (safe : allowed C.count tr)
    (interior : ∀ o, tr = .returned o → frames ≠ outer)
    (go : Thread.transfer image f b frames tr = .next u) : InFunction C outer u := by
  cases tr with
  | stuck => contradiction
  | returned o =>
    cases prior with
    | root => exact (interior o rfl rfl).elim
    | call caller rest =>
      simp only [Thread.transfer_returned,Thread.ret_call] at go
      split at go
      · exact inBlock (Thread.Outcome.ofOption_eq_next.mp go) caller rest
      · contradiction
  | jump loc =>
    obtain ⟨target,args,k⟩ := loc
    cases target with
    | «local» _ => exact inBlock (Thread.Outcome.ofOption_eq_next.mp go) member prior
    | fn _ => exact inFunc (Thread.Outcome.ofOption_eq_next.mp go) safe prior
    | dyn | sigreturn | sys | trap => exact False.elim safe
  | call loc ret =>
    obtain ⟨target,args,k⟩ := loc
    rcases ret with @⟨_,dest,kept,arity,pc⟩
    cases dest with
    | «local» r =>
      cases target with
      | «local» _ => exact inBlock (Thread.Outcome.ofOption_eq_next.mp go) member (.call member prior)
      | fn _ => exact inFunc (Thread.Outcome.ofOption_eq_next.mp go) safe (.call member prior)
      | dyn | sigreturn => exact False.elim safe
      | sys | trap => contradiction
    | _ => cases target <;> contradiction

/-- Ordinary instructions, direct calls, tail calls and nested returns retain
    closure membership for the current function and its saved continuations. -/
theorem nextFunction {C : ClosureCertificate} {t u outer root s} (known : InFunction C outer t) (hat : ThreadAt instrs root t s)
    (before : ∀ o, ¬ ReturnThread image outer o t) (go : t.step image = .next u) : InFunction C outer u := by
  obtain ⟨F,found⟩ := Thread.step_func go (by simp)
  by_cases inner : t.index + 1 < (F.counts t.label).length
  · rw [Thread.step_inside found inner] at go
    split at go
    · cases go; exact ⟨known.fn,known.callers⟩
    · contradiction
  · rw [Thread.step_last found inner] at go
    exact branchNext known.fn known.callers _ (evalAllowed _ (C.cursorTargets hat known.fn) _ _)
      (fun o ret frames => before o ⟨F,found,inner,frames,ret⟩) go

end ClosureCertificate
end ProvableZdr.Mallocng.ScratchDepth.Interior
