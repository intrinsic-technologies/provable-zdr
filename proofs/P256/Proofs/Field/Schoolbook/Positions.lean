import P256.Proofs.Field.Schoolbook.Body
import P256.Proofs.Field.Schoolbook.Return

set_option autoImplicit false

namespace P256.Proofs.Field.Schoolbook
open P256.Proofs.Program P256.Proofs.Field P256.Proofs.Common.Field
open Prelude X86 X86.Machine X86.UserProcess X86Proofs

/-- At instruction 75 the original input pointer is back in RSI. At 148 and
154 the pop sequence and RET respectively see the required stack slots. -/
theorem body_positions [Bindings] {s entry : RamState} {b : ReturnBoundary}
    (ctx : ExecutionContext s b entry) :
    (∃ m, Advances b 75 s m ∧ m.regValue .rsi = s.regValue .rsi) ∧
    (∃ p, Advances b 148 s p ∧ stackPtr p = stackPtr s - 48) ∧
    (∃ r, Advances b 154 s r ∧ stackPtr r = stackPtr s ∧ stackTop r = (returnBoundary s).rip) := by
  obtain ⟨p,lo,up,l,m,u,rp,rl,ru,ps,_,us,hp,_,_,_,_,_,rip⟩ := body_exact ctx
  obtain ⟨_,_,_,_,_,mid,mark,source⟩ := lower_sums_correct_marked b ctx.pre.outerBoundary p ps.ready
    (programText_slice (programLoaded_codeIn ps.loaded) 0x1c9f6 _ (by decide) lowerSumsBytes_extracted)
    (lower_pre ps hp)
  have dst : mid.regValue .rsi = s.regValue .rsi := source.trans ((products_savedSource hp).trans
    (ctx.agrees.read (by simp [P256.Proofs.Common.Field.SquareRoot.Multiply.prologueComponents])))
  have done := ((ctx.execution.trans rp).trans rl).trans ru
  obtain ⟨⟨pop,count,sp⟩,⟨ret,last,spr,word⟩,_⟩ := finish_marked us rip
  exact ⟨⟨mid,(ctx.execution.trans rp).trans mark,dst⟩,⟨pop,done.trans count,sp⟩,⟨ret,done.trans last,spr,word⟩⟩

end P256.Proofs.Field.Schoolbook
