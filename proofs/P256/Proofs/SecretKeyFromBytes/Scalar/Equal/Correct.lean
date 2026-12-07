import P256.Proofs.SecretKeyFromBytes.Scalar.Equal.Prefix
import P256.Proofs.SecretKeyFromBytes.Scalar.Equal.Finish

set_option autoImplicit false

namespace P256.Proofs.SecretKeyFromBytes.Scalar.Equal

open X86 X86.Machine X86.UserProcess

theorem equal_correct_exact [Bindings] {s : RamState} {boundary : ReturnBoundary}
    (pre : Pre s boundary) :
    ∃ u, X86Proofs.Advances boundary 46 s u ∧ Result s u boundary ∧
      (u.regValue .rax).setWidth 8 = if prefixEqual s 4 then 1 else 0 := by
  obtain ⟨a,_,_,start,head⟩ := start_correct_exact pre
  obtain ⟨b,r0,s0⟩ := loop_iteration_exact pre head (by decide)
  obtain ⟨c,r1,s1⟩ := loop_iteration_exact pre s0 (by decide)
  obtain ⟨d,r2,s2⟩ := loop_iteration_exact pre s1 (by decide)
  obtain ⟨e,r3,s3⟩ := loop_iteration_exact pre s2 (by decide)
  obtain ⟨u,_,last,result,value⟩ := finish_exact pre s3.toStage (by simpa using s3.rip) s3.accumulator
  exact ⟨u,(((((start.trans r0).trans r1).trans r2).trans r3).trans last),result,value⟩

end P256.Proofs.SecretKeyFromBytes.Scalar.Equal
