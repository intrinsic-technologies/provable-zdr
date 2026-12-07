import P256.Proofs.Projective.Multiply.Machine.Lookup.Finish.Negate
import P256.Proofs.Projective.Multiply.Machine.Lookup.Finish.Select
import P256.Proofs.Projective.Multiply.Machine.Lookup.Finish.Output

set_option autoImplicit false


namespace P256.Proofs.Projective.Multiply.Machine.Lookup

open Program Field ProjectiveLookup P256.Spec P256.Spec.Program P256.Spec.Program.Routines Prelude X86 X86.Machine X86.UserProcess X86Proofs

theorem finish_tracked [Bindings] {s t : RamState} {boundary : ReturnBoundary}
    {table : Fin 8 → Projective} {digit : BitVec 8}
    (pre : CalleePre s boundary 0x1044a0 768 96 496)
    (hdigit : (s.regValue .rdx).setWidth 8 = digit)
    {start : Nat} {atRow : Nat → Nat → Prop} (steps : Finishing.SignSteps s s boundary atRow)
    (execution : Advances boundary start s t) (base : atRow start 0x482d) (state : SignState s t table digit) :
    ∃ n u, Advances boundary n t u ∧ FrameState s u ∧ u.RIP = 0x10495e ∧ atRow (start+n) 0x495e ∧
      ProjectiveAt u (s.regValue .rdi) (signedLookup table digit) := by
  obtain ⟨m,u,negated,pn,negative⟩ := Finishing.negate_tracked steps execution base pre hdigit state
  obtain ⟨n,v,selected,ps,value⟩ := Finishing.select_negated_tracked steps (execution.trans negated) pn pre negative
  obtain ⟨z,run,frame,ip,output,returned⟩ := Finishing.output_result_tracked pre value.toFrameState steps
    ((execution.trans negated).trans selected) ps value.rip value.value value.r14 value.output
  exact ⟨m+n+15,z,(negated.trans selected).trans run,frame,ip,by simpa only [Nat.add_assoc] using returned,output⟩

theorem finish [Bindings] {s t : RamState} {boundary : ReturnBoundary}
    {table : Fin 8 → Projective} {digit : BitVec 8}
    (pre : CalleePre s boundary 0x1044a0 768 96 496)
    (hdigit : (s.regValue .rdx).setWidth 8 = digit)
    (execution : ∃ fuel, Advances boundary fuel s t) (state : SignState s t table digit) :
    ∃ u, CalleeResult s u boundary 96 496 ∧
      ProjectiveAt u (s.regValue .rdi) (signedLookup table digit) := by
  obtain ⟨n,run⟩ := execution
  obtain ⟨m,v,steps,frame,ip,_,value⟩ := finish_tracked pre hdigit (Finishing.SignSteps.untracked pre) run trivial state
  obtain ⟨u,result,mem⟩ := Finishing.epilogue pre frame ip ⟨n+m,run.trans steps⟩
  exact ⟨u,result,Scanning.projective_mem value mem⟩

end P256.Proofs.Projective.Multiply.Machine.Lookup
