import ProvableZdr.Llama2c.Certificates.ChatCode.Block

/-! Direct `DataCallMemRexPre` `switchCall` edge tactic, bypassing `DataCallPre` /
    `DataCallMemPre` unification to avoid `whnf` expansion on REX-prefixed indirect
    memory calls (used by `__fwritex` b14).
-/

namespace ProvableZdr.Llama2c.Certificates.ChatCode.RexEdge

open X86Proofs.CFG
open ProvableZdr.Mallocng.ScratchDepth.Interior
open ProvableZdr.Llama2c.Certificates.ChatCode.Block

macro "chat_switch_call_rex_edge" i:num body:ident p:term " slots " published:num : tactic => `(tactic|
  (refine ⟨$i, by decide +kernel, ?_⟩
   intro v k hi
   change ExitGeometry _ _ _ _ _ _ _ (($body $p).eval _ _ _)
   unfold $body
   apply exit_let_out; intro _tgt
   refine exit_let_callRsp (idx := $i) rfl (by decide) rfl (by decide) ?_; intro rspVal hrsp
   refine exit_let_callMemRex (idx := $i) rfl (by decide) rfl (by decide) ?_
   intro _ex _k1 hwr
   apply exit_let; intro _ret _k2
   simp only [Block.eval]
   apply switchCall_fn_values rfl
   · rfl
   · exact all_chatMember (by decide +kernel)
   · rw [args_rsp (i := $published) (by decide) rfl]
     simp -failIfUnchanged (disch := decide) only [Vector.getElem_push_lt]
     rw [Vector.getElem_push_last, hrsp]
     simp -failIfUnchanged (disch := decide) only [Vector.getElem_push_lt]
   · simpa -failIfUnchanged (disch := decide) only [Vector.getElem_push_lt] using hwr))

end ProvableZdr.Llama2c.Certificates.ChatCode.RexEdge
