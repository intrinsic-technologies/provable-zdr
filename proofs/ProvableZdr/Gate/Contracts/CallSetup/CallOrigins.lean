import ProvableZdr.Gate.Contracts.CallSetup.CallPCs
import ProvableZdr.Gate.Contracts.CallSetup.CallRows
import ProvableZdr.Gate.Contracts.CallSetup.Joint

namespace ProvableZdr.Gate.Proof.CallSetup
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUserProofs.Bridge X86 X86Proofs X86.UserProcess

set_option maxRecDepth 8192 in
private theorem call_pc_order : gateCallSites.map (fun row => row.pc.toNat) = measuredCallPCs := rfl

/-- Every measured push has an actual per-encoding certificate, including
R12 and RIP-relative calls. Both the PC and instruction length agree. -/
theorem gateCallSite_of_length {pc : BitVec 64} {n : Nat} (measured : gateCallLength pc.toNat = some n) :
    ∃ row ∈ gateCallSites, pc = row.pc ∧ row.form.length = n := by
  have site := measured_call_in_table measured
  rw [← call_pc_order] at site
  obtain ⟨row,member,ip⟩ := List.mem_map.mp site
  have eq := BitVec.toNat_inj.mp ip
  have size := row.ghost
  rw [eq] at size
  exact ⟨row,member,eq.symm,Option.some.inj (size.symm.trans measured)⟩

/-- In any reached history, every frame on the current stack has a real
caller. The archived post-CALL RSP is its slot and the archived machine
word there is its continuation. This applies at every nesting depth even
when PID 1 is currently parked. -/
theorem live_frame_pushed_word {h s w} (inv : Invariant installed h s w) {f : CallFrame}
    (member : f ∈ callStack h) :
    f.edge ∈ h ∧ stackPtr f.edge.after = f.slot ∧
    memLoad f.edge.after.external f.slot 64 = f.continuation ∧
    f.edge.after.external = memStore f.edge.before.external f.slot f.continuation := by
  obtain ⟨historical,i,_,active,run,size⟩ := callStack_origin member
  obtain ⟨pre,post,history⟩ := List.append_of_mem historical
  have pos : h[pre.length]? = some f.edge := by rw [history]; simp
  obtain ⟨cursor,arch⟩ := inv.prefix _ _ pos
  obtain ⟨row,_,ip,len⟩ := gateCallSite_of_length size
  obtain ⟨rsp,word,_,store⟩ := row.push arch.endpoint.refined.machine active ip run.step
  refine ⟨historical,rsp,?_,?_⟩
  · simpa only [CallFrame.slot,CallFrame.continuation,len] using word
  · simpa only [CallFrame.slot,CallFrame.continuation,len] using store

end ProvableZdr.Gate.Proof.CallSetup
