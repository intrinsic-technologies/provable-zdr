import ProvableZdr.Llama2c.Main.ScopedSteps

namespace ProvableZdr.Llama2c.Main.ScopedLeaf
open X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM

private def localTarget : Target → Bool
  | .local _ => true
  | _ => false

/-- A syscall-free leaf may return or branch within its own registered blocks. -/
def checked {n} : Body KernelData n → Bool
  | .letOp _ _ rest => checked rest
  | .terminate (.ret _ _) => true
  | .terminate (.br e) => localTarget e.target
  | .terminate (.condBr _ a b) => localTarget a.target && localTarget b.target
  | .terminate (.switchBr _ es) => es.all (fun e => localTarget e.2.target)
  | .terminate _ => false

def TableOk (f : Sym) : Prop :=
  ∀ F i b, Img.image.func f=some F → F.blocks i=some b → checked b=true

private def Inside (f : Sym) (t : Thread KernelData) : Prop :=
  t.fn=f ∧ t.stack=[] ∧ checked t.cursor.body=true

private theorem enter {f i v m t} (table : TableOk f) (hit : Thread.enter Img.image f i v m []=some t) : Inside f t := by
  obtain ⟨F,b,found,block,rfl⟩ := Thread.enter_eq_some hit
  exact ⟨rfl,rfl,table _ _ _ found block⟩

private theorem entry {f v m t} (table : TableOk f) (hit : Thread.enterFn Img.image f v m []=some t) : Inside f t := by
  obtain ⟨F,b,found,block,rfl⟩ := Thread.enterFn_eq_some hit
  exact ⟨rfl,rfl,table _ _ _ found block⟩

private theorem advance {n} (body : Body KernelData n) (ok : checked body=true) (count : Nat) (v : Values Value n)
    (m : KernelData) {c} (step : body.advance (dialect Img.code) count v m=some c) : checked c.body=true := by
  induction count generalizing n m with
  | zero => cases step; exact ok
  | succ k ih =>
    cases body with
    | terminate => cases step; exact ok
    | letOp op args rest =>
      rw [Block.advance] at step
      split at step
      · exact ih rest ok _ _ step
      · contradiction

private theorem jump {n f i t} (table : TableOk f) (edge : Edge Target Target.sig n) (valid : localTarget edge.target=true)
    (v : Values Value n) (m : KernelData) (step : Thread.transfer Img.image f i [] (.jump (edge.eval v m))=.next t) :
    Inside f t := by
  obtain ⟨target,args⟩ := edge
  cases target with
  | «local» b =>
    simp only [Edge.eval,Thread.transfer_jump_local] at step
    cases hit : Thread.enter Img.image f b _ _ [] with
    | none => rw [hit] at step; contradiction
    | some u => rw [hit] at step; cases step; exact enter table hit
  | _ => contradiction

private theorem finish {n f i t} (table : TableOk f) (body : Body KernelData n) (ok : checked body=true)
    (v : Values Value n) (m : KernelData) (step : Thread.transfer Img.image f i [] (body.eval (dialect Img.code) v m)=.next t) :
    Inside f t := by
  induction body generalizing m with
  | letOp op args next ih =>
    rw [Block.eval] at step; split at step
    · exact ih ok _ _ step
    · contradiction
  | terminate term =>
    cases term with
    | br e => exact jump table e ok _ _ step
    | condBr i x y =>
      rw [Block.eval,Terminator.eval] at step; split at step
      · exact jump table x (Bool.and_eq_true_iff.mp ok).1 _ _ step
      · exact jump table y (Bool.and_eq_true_iff.mp ok).2 _ _ step
    | switchBr i es =>
      rw [Block.eval,Terminator.eval] at step; split at step
      · rename_i e hit
        exact jump table e (List.all_eq_true.mp ok _ (mem_of_lookup_edge hit)) _ _ step
      · contradiction
    | ret => contradiction
    | call | switchCall => contradiction

private theorem next {f t u} (table : TableOk f) (inside : Inside f t) (step : t.step Img.image=.next u) : Inside f u := by
  obtain ⟨name,empty,ok⟩ := inside
  unfold Thread.step at step
  split at step
  · contradiction
  · dsimp only at step
    split at step
    · split at step
      · rename_i cursor hit; cases step
        exact ⟨name,empty,advance _ ok _ _ _ hit⟩
      · contradiction
    · rw [name,empty] at step
      exact finish table _ ok _ _ step

private theorem path {f names n t u} (table : TableOk f) (member : f∈names)
    (inside : Inside f t) (run : StepsN Img.image n t u) : ScopedSteps Img.image names n t u ∧ Inside f u := by
  induction run with
  | zero => exact ⟨.zero _,inside⟩
  | succ step _ ih =>
    obtain ⟨rest,last⟩ := ih (next table inside step)
    exact ⟨.next (inside.1 ▸ member) step rest,last⟩

/-- A bounded contract for a checked leaf gives a counted, function-scoped
    path across the caller's CALL, every callee instruction and its RET. -/
theorem call {names g S B F t k guard} {c : S.Ctx} {args : Regs} {m}
    (contract : SatisfiesWithin Img.image g S B) (table : TableOk g) (src : t.fn∈names) (dst : g∈names)
    (lookup : Img.image.func t.fn=some F)
    (callStep : t.blockStep Img.image=.ofOption (Thread.enterFn Img.image g args m (.call t.fn k guard::t.stack)))
    (pre : S.pre c args m) :
    ∃ o, S.post c o ∧ ∀ t', Frame.accepts guard o.tag=true → Thread.enter Img.image t.fn k o.values o.store t.stack=some t' →
      ScopedLe Img.image names (max 1 ((F.counts t.label).length-t.index)+(B c+1)) t t' := by
  obtain ⟨first,o,hit,⟨n,last,bound,steps,done_⟩,post⟩ := contract c args m pre
  have entered := entry table hit
  obtain ⟨body,final_⟩ := path table dst entered steps
  let frames := .call t.fn k guard::t.stack
  obtain ⟨_,ret⟩ := step_done_withStack done_ frames
  have start : t.blockStep Img.image=.next (first.withStack frames) := by
    rw [callStep,Thread.enterFn_stack (stack:=[]) frames,hit]; rfl
  have prefix_ := ScopedSteps.ofCount (StepsN.of_blockStep lookup start) lookup (Nat.le_refl _) src
  have run := body.append frames
  rw [entered.2.1,final_.2.1,List.nil_append] at run
  refine ⟨o,post,fun target accept here => ?_⟩
  have exit_ : (last.withStack frames).step Img.image=.next target := by
    rw [ret,Thread.ret_call_of_accepts accept,here]; rfl
  have name : (last.withStack frames).fn∈names := final_.1 ▸ dst
  exact ⟨_,by omega,prefix_.trans (run.trans (.next name exit_ (.zero _)))⟩

end ProvableZdr.Llama2c.Main.ScopedLeaf

