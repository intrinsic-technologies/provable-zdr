import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointNativeWalk

namespace ProvableZdr.Llama2c.ReadCheckpoint.CheckpointSplice
open X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Mallocng.ScratchDepth.Interior Img

/-- The two parts of the reader use different block sets. A linked entry
    may be called at any placement certified by the fixed image. -/
structure Region where
  root : Sym
  block : Sym → Nat → Bool
  callee : Sym → Bool

private def jump (R : Region) (f : Sym) : Target → Bool
  | .local b => R.block f b
  | .fn g => R.callee g && (f != R.root || g == R.root)
  | _ => false

private def call (R : Region) (f : Sym) : Target → Bool
  | .sys | .trap => true
  | .fn g => R.callee g
  | .local b => R.block f b
  | _ => false

private def resume (R : Region) (f : Sym) : Target → Bool
  | .local b => R.block f b
  | _ => false

def Region.edges (R : Region) (f : Sym) : {n : Nat} → Body KernelData n → Bool
  | _, .letOp _ _ next => R.edges f next
  | _, .terminate (.br e) => jump R f e.target
  | _, .terminate (.condBr _ l r) => jump R f l.target && jump R f r.target
  | _, .terminate (.switchBr _ es) => es.all fun e => jump R f e.2.target
  | _, .terminate (.switchCall _ es k) => es.all (fun e => call R f e.2.target) && resume R f k.target
  | _, .terminate (.call e k) => call R f e.target && resume R f k.target
  | _, .terminate (.ret ..) => f != R.root

private def SafeTransfer (R : Region) (f : Sym) : Transfer Value KernelData Target Target.sig Reg.count → Prop
  | .jump loc => jump R f loc.label = true
  | .call loc k => call R f loc.label = true ∧ resume R f k.target = true
  | .returned _ => f ≠ R.root
  | _ => True

private theorem transferOK {R f n} (body : Body KernelData n) (h : Region.edges R f body = true)
    (v : Values Value n) (k : KernelData) : SafeTransfer R f (body.eval (dialect code) v k) := by
  induction body generalizing k with
  | letOp op args next ih =>
    simp only [Block.eval]; split
    · exact ih h _ _
    · trivial
  | terminate term =>
    cases term with
    | br e => exact h
    | condBr _ _ _ =>
      obtain ⟨left,right⟩ := Bool.and_eq_true_iff.mp h
      simp only [Block.eval,Terminator.eval]; split <;> assumption
    | switchBr i es =>
      simp only [Block.eval,Terminator.eval]; split
      · rename_i e found
        exact List.all_eq_true.mp h _ (mem_of_lookup_edge found)
      · trivial
    | call e k => exact Bool.and_eq_true_iff.mp h
    | switchCall i es k =>
      obtain ⟨targets,res⟩ := Bool.and_eq_true_iff.mp h
      simp only [Block.eval,Terminator.eval]; split
      · rename_i e found
        exact ⟨List.all_eq_true.mp targets _ (mem_of_lookup_edge found),res⟩
      · trivial
    | ret _ _ => exact bne_iff_ne.mp h

private theorem tailEdges {R f n m} (ops : Ops (OpOn KernelData) n m) {body : Body KernelData m}
    (all_ : Region.edges R f (ops.append body) = true) : Region.edges R f body = true := by
  induction ops with
  | nil => exact all_
  | letOp _ _ _ ih => exact ih all_

private theorem residualEdges {R f n} (is : InstrsOn KernelData Target Target.sig n)
    (all_ : Region.edges R f is.block = true) (i : Nat) : Region.edges R f (is.drop i).2.block = true := by
  induction is generalizing i with
  | last => cases i <;> exact all_
  | cons _ _ _ _ tail ih =>
    cases i with
    | zero => exact all_
    | succ i => exact ih (tailEdges _ all_) i

structure Graph (R : Region) where
  /-- A stop may be reported at a diagnostic block or the mapper entry. -/
  stop : Sym → Nat → Bool
  entry : ∀ f F, R.callee f = true → image.func f = some F → R.block f F.entry = true
  edges : ∀ f e b body, R.block f b = true → stop f b = false → image.entry f = some e →
    e.func.blocks b = some body → R.edges f body = true

private theorem Graph.cursor {R} (g : Graph R) {t root s} (at_ : ThreadAt instrs root t s)
    (known : R.block t.fn t.label = true) (moving : g.stop t.fn t.label = false) :
    R.edges t.fn t.cursor.body = true := by
  obtain ⟨e,found,⟨whole,block⟩,is,_,pos,bodyEq,_⟩ := at_
  have ok := g.edges _ _ _ _ known moving found block
  rw [←((instrs.fn _ _ found).block _ _ block).block] at ok
  have tail := residualEdges _ ok t.index
  rw [pos] at tail
  exact bodyEq.symm ▸ tail

/-- Every nested RET restores a block permitted in this phase. -/
inductive Saved (R : Region) (outer : List (Frame KernelData)) : Sym → List (Frame KernelData) → Prop where
  | root : Saved R outer R.root outer
  | push {f b tag stack} (g : Sym) (target : R.block f b = true) (tail : Saved R outer f stack) :
      Saved R outer g (.call f b tag :: stack)

structure Inside (R : Region) (outer : List (Frame KernelData)) (t : Thread KernelData) : Prop where
  block : R.block t.fn t.label = true
  saved : Saved R outer t.fn t.stack

private theorem atBlock {R outer f b v k stack u}
    (en : Thread.enter image f b v k stack = some u)
    (ok : R.block f b = true) (frames : Saved R outer f stack) : Inside R outer u := by
  obtain ⟨_,_,_,_,rfl⟩ := Thread.enter_eq_some en
  exact ⟨ok,frames⟩

private theorem atFunction {R outer f v k stack u} (g : Graph R)
    (en : Thread.enterFn image f v k stack = some u)
    (ok : R.callee f = true) (frames : Saved R outer f stack) : Inside R outer u := by
  obtain ⟨F,_,fn,_,rfl⟩ := Thread.enterFn_eq_some en
  exact ⟨g.entry _ F ok fn,frames⟩

private theorem transferNext {R f b outer stack u} (g : Graph R) (frames : Saved R outer f stack)
    (tr : Transfer Value KernelData Target Target.sig Reg.count) (safe : SafeTransfer R f tr)
    (go : Thread.transfer image f b stack tr = .next u) : Inside R outer u := by
  cases tr with
  | stuck => contradiction
  | returned o =>
    cases frames with
    | root => exact (safe rfl).elim
    | push _ target rest =>
      simp only [Thread.transfer_returned,Thread.ret_call] at go
      split at go
      · exact atBlock (Thread.Outcome.ofOption_eq_next.mp go) target rest
      · contradiction
  | jump loc =>
    obtain ⟨target,args,k⟩ := loc
    cases target with
    | «local» _ => exact atBlock (Thread.Outcome.ofOption_eq_next.mp go) safe frames
    | fn name =>
      obtain ⟨callee,root⟩ := Bool.and_eq_true_iff.mp safe
      apply atFunction g (Thread.Outcome.ofOption_eq_next.mp go) callee
      cases frames with
      | root =>
        have eq : name = R.root := by simpa using root
        subst name
        exact .root
      | push _ target rest => exact .push _ target rest
    | dyn | sigreturn | sys | trap => contradiction
  | call loc ret =>
    obtain ⟨target,args,k⟩ := loc
    rcases ret with @⟨_,dest,kept,arity,tag⟩
    obtain ⟨callee,res⟩ := safe
    cases dest with
    | «local» b =>
      cases target with
      | «local» _ => exact atBlock (Thread.Outcome.ofOption_eq_next.mp go) callee (.push _ res frames)
      | fn _ => exact atFunction g (Thread.Outcome.ofOption_eq_next.mp go) callee (.push _ res frames)
      | dyn | sigreturn | sys | trap => contradiction
    | _ => contradiction

theorem Graph.next {R outer t u root s} (g : Graph R) (known : Inside R outer t)
    (hat : ThreadAt instrs root t s) (moving : g.stop t.fn t.label = false)
    (go : t.step image = .next u) : Inside R outer u := by
  obtain ⟨F,found⟩ := Thread.step_func go (by simp)
  by_cases inner : t.index + 1 < (F.counts t.label).length
  · rw [Thread.step_inside found inner] at go
    split at go
    · cases go; exact ⟨known.block,known.saved⟩
    · contradiction
  · rw [Thread.step_last found inner] at go
    exact transferNext g known.saved _ (transferOK _ (g.cursor hat known.block moving) _ _)
      go

private theorem transferResume {R f b stack tr args k cont}
    (safe : SafeTransfer R f tr)
    (go : Thread.transfer image f b stack tr = .kernel args k (.block f b cont stack)) :
    R.block f cont = true := by
  cases tr with
  | stuck => contradiction
  | returned o => exact (Thread.ret_ne_kernel stack o go).elim
  | jump loc =>
    obtain ⟨target,v,m⟩ := loc
    cases target with
    | «local» _ | fn _ | dyn => exact (Thread.Outcome.ofOption_ne_kernel go).elim
    | sys | trap | sigreturn => contradiction
  | call loc dest =>
    obtain ⟨label,v,m⟩ := loc
    rcases dest with @⟨_,target,_,_,_⟩
    obtain ⟨_,res⟩ := safe
    cases target with
    | «local» n =>
      cases label with
      | «local» _ | fn _ | dyn => exact (Thread.Outcome.ofOption_ne_kernel go).elim
      | sys | trap => cases go; exact res
      | sigreturn => contradiction
    | _ => contradiction

theorem Graph.park {R t outer root s args k f site cont stack} (g : Graph R) (known : Inside R outer t)
    (hat : ThreadAt instrs root t s) (moving : g.stop t.fn t.label = false)
    (go : t.step image = .kernel args k (.block f site cont stack)) :
    R.block f site = true ∧ R.block f cont = true ∧ Saved R outer f stack := by
  rcases Thread.step_kernel go with ⟨_,eqn⟩|⟨_,eqn,_⟩ <;> cases eqn
  obtain ⟨F,found⟩ := Thread.step_func go (by simp)
  by_cases inner : t.index + 1 < (F.counts t.label).length
  · rw [Thread.step_inside found inner] at go
    split at go <;> contradiction
  · rw [Thread.step_last found inner] at go
    exact ⟨known.block,transferResume (transferOK _ (g.cursor hat known.block moving) _ _) go,known.saved⟩

end ProvableZdr.Llama2c.ReadCheckpoint.CheckpointSplice
