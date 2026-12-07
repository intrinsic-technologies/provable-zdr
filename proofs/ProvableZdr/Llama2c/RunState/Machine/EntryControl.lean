import ProvableZdr.Llama2c.RunState.Machine.EntryEdges

namespace ProvableZdr.Llama2c.RunState.Machine.EntryEdges
open X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs.VM
open Img Mallocng.ScratchDepth.Interior

private def allowed (f : Sym) : Transfer Value KernelData Target Target.sig Reg.count → Prop
  | .jump loc => jump f loc.label = true
  | .call loc frame => call f loc.label = true ∧ jump f frame.target = true
  | _ => True

private theorem transferChecked {f n} (body : Body KernelData n) (ok : checked f body = true)
    (v : Values Value n) (m : KernelData) : allowed f (body.eval (dialect code) v m) := by
  induction body generalizing m with
  | letOp op args next ih =>
    simp only [Block.eval]
    split
    · exact ih ok _ _
    · trivial
  | terminate term =>
    cases term with
    | br e => exact ok
    | condBr test yes no =>
      obtain ⟨hy,hn⟩ := Bool.and_eq_true_iff.mp ok
      simp only [Block.eval,Terminator.eval]; split
      · exact hy
      · exact hn
    | switchBr _ es =>
      simp only [Block.eval,Terminator.eval]; split
      · rename_i e found
        exact List.all_eq_true.mp ok _ (mem_of_lookup_edge found)
      · trivial
    | switchCall _ es cont =>
      obtain ⟨arms,k⟩ := Bool.and_eq_true_iff.mp ok
      simp only [Block.eval,Terminator.eval]; split
      · rename_i e found
        exact ⟨List.all_eq_true.mp arms _ (mem_of_lookup_edge found),k⟩
      · trivial
    | call e k => exact Bool.and_eq_true_iff.mp ok
    | ret => trivial

/-- The outer VM frames predate calloc. Every frame subsequently pushed has
    a continuation distinct from calloc's entry block. -/
inductive Callers (outer : List (Frame KernelData)) : List (Frame KernelData) → Prop where
  | root : Callers outer outer
  | push {f b guard stack} (atLabel : jump f (.local b) = true) (tail : Callers outer stack) :
      Callers outer (.call f b guard :: stack)

structure PastEntry (outer : List (Frame KernelData)) (t : Thread KernelData) : Prop where
  after_ : t.fn = "calloc" → t.label ≠ 0 ∨ t.index ≠ 0
  frames : Callers outer t.stack

theorem enteredBlock {outer f b v m stack u} (en : Thread.enter image f b v m stack = some u)
    (permitted : jump f (.local b) = true) (frames : Callers outer stack) : PastEntry outer u := by
  obtain ⟨_,_,_,_,rfl⟩ := Thread.enter_eq_some en
  refine ⟨?_,frames⟩
  intro eq
  change f="calloc" at eq
  subst f
  left
  simpa [jump] using permitted

private theorem enteredFn {outer f v m stack u} (en : Thread.enterFn image f v m stack = some u)
    (permitted : f ≠ "calloc") (frames : Callers outer stack) : PastEntry outer u := by
  obtain ⟨_,_,_,_,rfl⟩ := Thread.enterFn_eq_some en
  exact ⟨fun eq => (permitted eq).elim,frames⟩

private theorem nextTransfer {f b outer stack u} (frames : Callers outer stack)
    (tr : Transfer Value KernelData Target Target.sig Reg.count) (ok : allowed f tr)
    (before : ∀ out, tr = .returned out → stack ≠ outer)
    (go : Thread.transfer image f b stack tr = .next u) : PastEntry outer u := by
  cases tr with
  | stuck => contradiction
  | returned o =>
    cases frames with
    | root => exact (before o rfl rfl).elim
    | push safe tail =>
      simp only [Thread.transfer_returned,Thread.ret_call] at go
      split at go
      · exact enteredBlock (Thread.Outcome.ofOption_eq_next.mp go) safe tail
      · contradiction
  | jump loc =>
    obtain ⟨target,args,k⟩ := loc
    cases target with
    | «local» _ => exact enteredBlock (Thread.Outcome.ofOption_eq_next.mp go) ok frames
    | fn g => exact enteredFn (Thread.Outcome.ofOption_eq_next.mp go) (by simpa [allowed,jump] using ok) frames
    | dyn | sigreturn | sys | trap => contradiction
  | call loc ret =>
    obtain ⟨target,args,k⟩ := loc
    rcases ret with @⟨_,dest,kept,arity,pc⟩
    cases dest with
    | «local» r =>
      obtain ⟨callee,handoff⟩ := ok
      cases target with
      | «local» _ => exact enteredBlock (Thread.Outcome.ofOption_eq_next.mp go) callee (.push handoff frames)
      | fn g =>
        exact enteredFn (Thread.Outcome.ofOption_eq_next.mp go)
          (by simpa [call,jump] using callee) (.push handoff frames)
      | dyn | sigreturn => contradiction
      | sys | trap => contradiction
    | _ => cases target <;> contradiction

/-- The first productive user instruction leaves the public entry and each
    later user instruction stays outside it, up to the outer RET. -/
theorem pastNext {t u outer root s} (hat : ThreadAt instrs root t s)
    (member : CallocReach.certificate.Member t.fn) (frames : Callers outer t.stack)
    (before : ∀ o, ¬ ReturnThread image outer o t) (go : t.step image = .next u) : PastEntry outer u := by
  obtain ⟨F,found⟩ := Thread.step_func go (by simp)
  by_cases inner : t.index + 1 < (F.counts t.label).length
  · rw [Thread.step_inside found inner] at go
    split at go
    · cases go;exact ⟨fun _ => Or.inr (Nat.succ_ne_zero _),frames⟩
    · contradiction
  · rw [Thread.step_last found inner] at go
    exact nextTransfer frames _ (transferChecked _ (cursor hat member) _ _)
      (fun o ret eq => before o ⟨F,found,inner,eq,ret⟩) go

end ProvableZdr.Llama2c.RunState.Machine.EntryEdges
