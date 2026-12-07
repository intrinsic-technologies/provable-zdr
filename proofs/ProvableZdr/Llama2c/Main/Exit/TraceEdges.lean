import ProvableZdr.Llama2c.Main.Exit.Span

namespace ProvableZdr.Llama2c.Main.Exit.Trace

open X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM Img

/-- Branch destinations of a lifted block, before its register tests and
    return guards are applied. Calls retain the actual continuation label. -/
inductive Action where
  | jump (target : Target)
  | call (target back : Target)
  | ret

def actions {n} : Body KernelData n → List Action
  | .letOp _ _ body => actions body
  | .terminate (.br e) => [.jump e.target]
  | .terminate (.condBr _ l r) => [.jump l.target,.jump r.target]
  | .terminate (.switchBr _ es) => es.map fun e => .jump e.2.target
  | .terminate (.call e back) => [.call e.target back.target]
  | .terminate (.switchCall _ es back) => es.map fun e => .call e.2.target back.target
  | .terminate (.ret ..) => [.ret]

def taken : Transfer Value KernelData Target Target.sig Reg.count → Option Action
  | .jump l => some (.jump l.label)
  | .call l k => some (.call l.label k.target)
  | .returned _ => some .ret
  | .stuck => none

theorem taken_mem {n} (body : Body KernelData n) (v : Values Value n) (m : KernelData)
    {a} (h : taken (body.eval (dialect code) v m) = some a) : a ∈ actions body := by
  induction body generalizing m with
  | letOp op args tail ih =>
    simp only [Block.eval] at h
    split at h
    · exact ih _ _ h
    · contradiction
  | terminate term =>
    cases term with
    | ret | br | call =>
      cases h
      exact List.mem_singleton_self _
    | condBr cond yes no =>
      simp only [Block.eval,Terminator.eval] at h
      split at h <;> cases h
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ List.mem_cons_self
    | switchBr cond es =>
      simp only [Block.eval,Terminator.eval] at h
      split at h
      · rename_i e hit
        cases h
        exact List.mem_map.mpr ⟨_,mem_of_lookup_edge hit,rfl⟩
      · contradiction
    | switchCall cond es back =>
      simp only [Block.eval,Terminator.eval] at h
      split at h
      · rename_i e hit
        cases h
        exact List.mem_map.mpr ⟨_,mem_of_lookup_edge hit,rfl⟩
      · contradiction

theorem advance_actions {n} {body : Body KernelData n} {c k args m}
    (go : body.advance (dialect code) k args m = some c) : actions c.body = actions body := by
  induction k generalizing n m with
  | zero => cases go; rfl
  | succ k ih =>
    cases body with
    | terminate term => cases go; rfl
    | letOp op operands tail =>
      simp only [Block.advance,dialect_eval] at go
      split at go
      · exact ih (body:=tail) go
      · contradiction

abbrev ReturnSite := Sym × Nat

structure Point where
  fn : Sym
  label : Nat
  index : Nat
  returns : List (Option ReturnSite)
  deriving DecidableEq

def Point.atBlock (f : Sym) (b : Nat) (returns : List (Option ReturnSite)) : Point := ⟨f,b,0,returns⟩

def returnSite : Frame KernelData → Option ReturnSite
  | .call f b _ => some (f,b)
  | _ => none

def point (t : Thread KernelData) : Point := ⟨t.fn,t.label,t.index,t.stack.map returnSite⟩

noncomputable def branch (f : Sym) (frames : List (Option ReturnSite)) : Target → List (Option Point)
  | .local b => [some (.atBlock f b frames)]
  | .fn g =>
    match image.func g with
    | some F => [some (.atBlock g F.entry frames)]
    | none => []
  | .sys | .trap => []
  | .dyn | .sigreturn => [none]

noncomputable def destinations (p : Point) : Action → List (Option Point)
  | .jump target => branch p.fn p.returns target
  | .call target (.local b) => branch p.fn (some (p.fn,b)::p.returns) target
  | .call _ _ => []
  | .ret =>
    match p.returns with
    | some (f,b) :: tail => [some (.atBlock f b tail)]
    | none :: _ => [none]
    | [] => []

noncomputable def successors (p : Point) : List (Option Point) := Id.run do
  let some F := image.func p.fn | return []
  let some body := F.blocks p.label | return []
  if p.index+1 < (F.counts p.label).length then return [some {p with index:=p.index+1}]
  return (actions body).flatMap (destinations p)

/-- Exact block-entry facts retained at a possibly partially executed cursor.
    Guard and locality proofs are transported only when that block is used. -/
structure Origin (t : Thread KernelData) : Prop where
  origin : ∃ F body, image.func t.fn = some F ∧ F.blocks t.label = some body ∧
    actions t.cursor.body = actions body ∧
    (Guarded body → Guarded t.cursor.body) ∧ (ExpiryLocal code body → ExpiryLocal code t.cursor.body)

theorem originOfEnter {f b v m s t} (en : Thread.enter image f b v m s = some t) :
    Origin t ∧ point t = .atBlock f b (s.map returnSite) := by
  obtain ⟨F,body,found,block,rfl⟩ := Thread.enter_eq_some en
  exact ⟨⟨⟨F,body,found,block,rfl,id,id⟩⟩,rfl⟩

theorem originOfFunction {f v m s t} (en : Thread.enterFn image f v m s = some t) :
    ∃ F, image.func f = some F ∧ Origin t ∧ point t = .atBlock f F.entry (s.map returnSite) := by
  obtain ⟨F,body,found,block,rfl⟩ := Thread.enterFn_eq_some en
  exact ⟨F,found,⟨⟨F,body,found,block,rfl,id,id⟩⟩,rfl⟩

end ProvableZdr.Llama2c.Main.Exit.Trace
