import ProvableZdr.Gate.Proof.Crypto.Invocation
import ProvableZdr.Gate.Contracts.CallSetup.Census

namespace ProvableZdr.Gate.Proof
open Spec Spec.Gate X86 LinuxUser LinuxUserProofs

/-- The observed Linux first return matches the final RAM state of this invocation. -/
theorem CertifiedInvocation.doneAtReturn [Machine.Bindings] {im e ret t entry}
    (c : CertifiedInvocation im e ret) (site : CryptoCall im e ret)
    (observed : CallReturned entry e.after t) : CryptoBridge.Done pid1 c.boundary c.watch c.final t := by
  obtain ⟨iv⟩ := Crypto.invocationReturn c site observed
  apply iv.interval.of_path (iv.certificate c.boundary c.nearReturn) iv.inside _ c.path
    (iv.starts c.boundary c.nearReturn)
  intro r k done
  obtain ⟨selected, user, pc, sp, _⟩ := done.caller
  exact ⟨⟨selected, user⟩, (congrArg BitVec.toNat pc).trans c.returnPC,
    (congrArg BitVec.toNat sp).trans (congrArg BitVec.toNat c.returnSP)⟩

/-- Across the measured gate CALL and its first Linux return, RBX, RBP,
R12–R15 and the caller's RSP retain their values from before the CALL. -/
theorem CertifiedInvocation.returnRegisters [Machine.Bindings] {h w im e ret t entry}
    (c : CertifiedInvocation im e ret) (ep : Endpoint installed h e.before w)
    (site : CryptoCall im e ret) (observed : CallReturned entry e.after t) :
    SysVPreserved e.before t ∧ t.regValue .rsp = e.before.regValue .rsp := by
  have done := c.doneAtReturn site observed
  refine ⟨?_, done.sp.trans c.returnSP⟩
  obtain ⟨view, _⟩ := Crypto.invocationEntry c observed.2.1.1
  have push := CallSetup.call_push ep.refined.machine site
  intro g saved
  have nonStack : g ≠ .rsp := by
    intro eq
    subst g
    contradiction
  calc
    t.regValue g = c.final.regValue g := congrArg (fun regs => regs[g.fin.val]) done.regs.symm
    _ = c.ram.regValue g := c.calleeSaved g saved
    _ = e.after.regValue g := view.registers g
    _ = e.before.regValue g := BitVec.toNat_inj.mp (push.registers g nonStack)

end ProvableZdr.Gate.Proof
