import ProvableZdr.Mallocng.ScratchDepth.Interior.TerminalTactic
import ProvableZdr.Mallocng.ScratchDepth.Interior.AllocatorSymbols
import LinuxUserProofs.Lift.Eval
import X86Proofs.Lift.Generated.Values.Call

namespace ProvableZdr.Mallocng.ScratchDepth.Interior
open X86 X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs

private theorem local_values {f b d cm before sp} {map : RegMap} {n} [NeZero n] {v : Values Value n} {k}
    (dep : allocatorDepth f b = d) (eqn : ((v.select (map.args n))[4]'(by decide)).get 64 = sp) :
    ExitGeometry allocatorDepth (· ∈ allocatorNames) f cm before sp d
      (.jump ((⟨.local b,map.args n⟩ : Edge Target Target.sig n).eval v k)) := by
  simpa only [Edge.eval,ExitGeometry,dep,BitVec.add_sub_cancel] using eqn

private theorem tail_values {f g cm before sp} {map : RegMap} {n} [NeZero n] {v : Values Value n} {k}
    (mem : g ∈ allocatorNames) (eqn : ((v.select (map.args n))[4]'(by decide)).get 64 = sp) :
    ExitGeometry allocatorDepth (· ∈ allocatorNames) f cm before sp 0
      (.jump ((⟨.fn g,map.args n⟩ : Edge Target Target.sig n).eval v k)) := ⟨eqn,rfl,mem⟩

private theorem sys_values {f b d cm before sp} {map : RegMap} {n} [NeZero n] {v : Values Value n} {k}
    {cont : Cont Target Target.sig Reg.count n} (target : cont.target = .local b)
    (dep : allocatorDepth f b = d) (eqn : ((v.select (map.args n))[4]'(by decide)).get 64 = sp) :
    ExitGeometry allocatorDepth (· ∈ allocatorNames) f cm before sp d
      (.call ((⟨.sys,map.args n⟩ : Edge Target Target.sig n).eval v k) (cont.eval v)) := by
  cases cont
  cases target
  exact ⟨eqn,dep⟩

macro "edge_kept" i:num : tactic => `(tactic|
  (apply congrArg (Value.get 64)
   refine (args_rsp (i := $i) (by decide) rfl).trans ?_
   simp -failIfUnchanged (disch := decide) only [Vector.getElem_push_lt]
   all_goals rfl))

macro "neutral_edge" i:num : tactic => `(tactic|
  (refine ⟨$i, by decide +kernel, ?_⟩
   intro v k hi
   repeat' (apply exit_let; intro val k')
   simp -failIfUnchanged only [Block.eval,Terminator.eval]
   try split
   all_goals first
     | apply local_values (by rfl); edge_kept $i
     | apply tail_values (by decide +kernel); edge_kept $i
     | apply sys_values rfl rfl; edge_kept $i
     | trivial))

/-- Verify the eight-byte RSP decrement, the callee, the continuation
    depth and the writability of the saved return slot at a direct CALL. -/
macro "call_edge" i:num body:ident p:term " using " cm:term : tactic => `(tactic|
  (refine ⟨$i,by decide +kernel,?_⟩
   intro v k hi
   change ExitGeometry _ _ _ _ _ _ _ (($body $p).eval _ _ _)
   unfold $body
   simp only [Block.eval,cfg_eval,ite_true,Value.get_mk]
   by_cases saved : Writable $cm k ((v[$i]'hi).get 64 - 8) 8
   · simp only [saved,ite_true,ExitGeometry]
     exact ⟨rfl,rfl,by decide +kernel,trivial⟩
   · simp only [saved,ite_false,ExitGeometry]))

/-- Verify the eight-byte RSP increment and zero pre-RET depth. The
    projection indices name the RSP output and the following guard. -/
macro "return_edge" i:num body:ident p:term " slots " published:num last:num : tactic => `(tactic|
  (refine ⟨$i,by decide +kernel,?_⟩
   intro v k hi
   change ExitGeometry _ _ _ _ _ _ _ (($body $p).eval _ _ _)
   unfold $body
   simp only [Block.eval,cfg_eval,ite_true,Value.get_mk]
   split
   · simp only [cfg_eval,ExitGeometry]
     try refine And.intro ?_ rfl
     refine Eq.trans (congrArg (Value.get 64) (Vector.getElem_push_lt (i := $published) (by decide : $published < $last))) ?_
     rw [Vector.getElem_push_last]
     exact congrArg (fun z : Value => z.get 64 + 8) (Vector.getElem_push_lt (xs := v) hi)
   · trivial))

end ProvableZdr.Mallocng.ScratchDepth.Interior
