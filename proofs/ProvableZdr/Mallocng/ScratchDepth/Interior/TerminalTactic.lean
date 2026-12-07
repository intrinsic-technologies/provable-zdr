import ProvableZdr.Mallocng.ScratchDepth.Interior.Layout
import X86Proofs.Lift.Lemma.Lockstep

namespace ProvableZdr.Mallocng.ScratchDepth.Interior

open X86 X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs

/-- For an edge that retains an existing SSA slot, each operand evaluation
    either appends one value or gets stuck. Its value and memory effects may
    be arbitrary. -/
theorem exit_let {depthAt member fn cm before sp d n arity} {op : OpOn KernelData arity}
    {indices : Vector (Fin n) arity} {tail : Body KernelData (n+1)} {v : Values Value n} {k}
    (next : ∀ value k', ExitGeometry depthAt member fn cm before sp d
      (tail.eval (dialect cm) (v.push value) k')) :
    ExitGeometry depthAt member fn cm before sp d
      ((Block.letOp op indices tail).eval (dialect cm) v k) := by
  simp only [Block.eval]
  split
  · exact next _ _
  · trivial

/-- Read the outgoing RSP at register index 4 using the literal index from this
    edge's register map. -/
theorem args_rsp {n} [NeZero n] {map : RegMap} {v : Values Value n} {i : Nat}
    (hi : i < n) (selects : ((RegMap.args map n)[4]'(by decide)).val = i) :
    (v.select (RegMap.args map n))[4]'(by decide) = v[i] := by
  simp only [Values.getElem_select]
  subst i
  rfl

end ProvableZdr.Mallocng.ScratchDepth.Interior
