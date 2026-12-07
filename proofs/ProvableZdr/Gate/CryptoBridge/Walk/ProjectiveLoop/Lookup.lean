import ProvableZdr.Gate.CryptoBridge.Walk.ProjectiveLoop.Lookup.Prefix
import ProvableZdr.Gate.CryptoBridge.Walk.ProjectiveLoop.Lookup.Steps
import ProvableZdr.Gate.CryptoBridge.Walk.ProjectiveLoop.Lookup.Return
import P256.Proofs.Projective.Multiply.Machine.Lookup.Scan.Result
import P256.Proofs.Projective.Multiply.Machine.Lookup.Finish.Result

set_option autoImplicit false
namespace ProvableZdr.Gate.CryptoBridge.P256Body.LoopWalk
open Proof Proof.Crypto Spec Spec.Gate Prelude X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs
open P256.Proofs.Program P256.Proofs.Projective.Multiply.Machine.Lookup
attribute [local instance] bodyBindings

/-- Pair all eight table visits and the conditional negation before returning the signed point. -/
theorem lookupRows : LookupRows := by
  intro points digit w image args h e ret state initial f g n m tick s v key tbl inside b row
  intro rc ep call machine valid fp cursor entered base start reads contained
  obtain ⟨pre,input,digitAt⟩ := start
  have stk := fun a hit => contained a (.inr hit)
  have p32 := LookupWalk.prefixRows image v rc ep call machine valid fp cursor entered base pre stk
  have ops := LookupWalk.signSteps image v rc ep call machine valid fp cursor entered pre stk
    (reads _ (List.mem_cons_self ..)) (fun a hit => contained a (.inl hit))
  obtain ⟨t,initialization,ready⟩ := prologue_exact pre digitAt
  obtain ⟨scanned,u,scanRun,pScan,selection⟩ := scan_tracked ops.toScanSteps initialization p32 pre input ready
  obtain ⟨finished,z,signRun,frame,ip,pRet,value⟩ := finish_tracked pre digitAt ops
    (initialization.trans scanRun) pScan selection
  obtain ⟨final,eight,result,mem,arrived⟩ := LookupWalk.returnRows image v rc ep call machine valid fp cursor
    entered ((initialization.trans scanRun).trans signRun) pre frame ip stk pRet
  exact ⟨32+scanned+finished+8,final,((initialization.trans scanRun).trans signRun).trans eight,result,
    Scanning.projective_mem value mem,by simpa only [Nat.add_assoc] using arrived⟩

end ProvableZdr.Gate.CryptoBridge.P256Body.LoopWalk
