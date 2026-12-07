import ProvableZdr.Llama2c.Certificates.ChatCode.Block
import X86Proofs.Instructions.Push.Triple

/-! Fall-through `push r64` terminator helper for `chat`-closure blocks whose final
    instruction is `push r64` followed by a local jump (e.g. `fwrite` b0, `quantize` b0).
-/

namespace ProvableZdr.Llama2c.Certificates.ChatCode.PushEdge

open X86 X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs
open ProvableZdr.Mallocng.ScratchDepth.Interior
open ProvableZdr.Llama2c.Certificates.ChatCode.Closure ProvableZdr.Llama2c.Certificates.ChatCode.Block

theorem local_push_values {f b d cm before sp} {map : RegMap} {n} [NeZero n]
    {v : Values Value n} {k : KernelData}
    (dep : chatDepth f b = d + 8)
    (eqn : ((v.select (map.args n))[4]'(by decide)).get 64 = sp - 8) :
    ExitGeometry chatDepth chatMember f cm before sp d
      ((Terminator.br ⟨.local b, map.args n⟩).eval (dialect (σ := KernelData) cm) v k) := by
  simp only [Terminator.eval, Edge.eval, ExitGeometry, dep, eqn]
  have h : BitVec.ofNat 64 (d + 8) = BitVec.ofNat 64 d + 8 := by simp [BitVec.ofNat_add]
  rw [h, ← BitVec.sub_sub, BitVec.add_sub_cancel]

theorem exit_let_pushRsp {f d cm before sp p len src reads n idx tail}
    {indices : Vector (Fin n) reads.length} {v : Values Value n} {k}
    (hr : reads.head? = some (Reg.gpr 4)) (hm : 0 < reads.length)
    (hidx : (indices[0]'hm).val = idx) (hbound : idx < n)
    (next : ∀ val, val.get 64 = (v[idx]'hbound).get 64 - 8 →
      ExitGeometry chatDepth chatMember f cm before sp d (tail.eval (dialect cm) (v.push val) k)) :
    ExitGeometry chatDepth chatMember f cm before sp d
      ((Block.letOp (.out p (pushR64Effect p len src) reads (.reg (.gpr 4))) indices tail).eval (dialect cm) v k) := by
  simp only [Block.eval, dialect, OpOn.eval_out_kernel]
  apply next
  rw [← read_gpr4_opState_head (p := p) (k := k) hr hm hidx hbound]
  simp [EffectPart.value, pushR64Effect, pushEffect, pushAddr, stackPtr_get, Value.get_mk,
    writtenValue, Reg.ofWrite?, Option.getD, Reg.read]

macro "chat_push_edge" i:num body:ident p:term " slots " published:num : tactic => `(tactic|
  (refine ⟨$i, by decide +kernel, ?_⟩
   intro v k hi
   change ExitGeometry _ _ _ _ _ _ _ (($body $p).eval _ _ _)
   unfold $body
   refine exit_let_pushRsp (idx := $i) rfl (by decide) rfl (by decide) ?_; intro rspVal hrsp
   apply exit_let; intro _ex _k1
   simp only [Block.eval]
   apply local_push_values rfl
   rw [args_rsp (i := $published) (by decide) rfl]
   simp -failIfUnchanged (disch := decide) only [Vector.getElem_push_lt]
   rw [Vector.getElem_push_last, hrsp]))

end ProvableZdr.Llama2c.Certificates.ChatCode.PushEdge
