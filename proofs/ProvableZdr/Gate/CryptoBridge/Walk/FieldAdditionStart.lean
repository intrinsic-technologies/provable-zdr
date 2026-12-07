import ProvableZdr.Gate.CryptoBridge.Walk.P256At
import ProvableZdr.Gate.CryptoBridge.Walk.RegisterGuard
import ProvableZdr.Gate.CryptoBridge.Walk.StackRow
import P256.Proofs.Field.Add

namespace ProvableZdr.Gate.CryptoBridge.P256Body
open Proof Proof.Crypto Spec Spec.Gate Prelude X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs
open P256.Proofs.Program P256.Proofs.Field
attribute [local instance] bodyBindings

/-- Pair the public add entry's one direct jump with the same raw dispatch.
The shared body starts with the original return slot and argument registers. -/
theorem fieldAdditionDispatch {w : Wrapper} (image : (operation w).2.image = .p256) {args : (operation w).1}
    {h e ret state initial f g n m tick s}
    (v : EntryView e.after initial) (rc : Reached installed h e.before) (ep : Endpoint installed h e.before state)
    (call : CryptoCall (operation w).2.image e ret) (machine : MachineReady initial)
    (valid : (operation w).2.valid initial args) (fp : Footprint v (operation w).2.image)
    (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)
    (path : Advances (returnBoundary initial) tick initial s) (pre : AddPre s (returnBoundary initial))
    (base : P256At image v tick 0x1137c0 (fun _ => False)) :
    ∃ d, Advances (returnBoundary initial) 1 s d ∧ AgreesExcept [.rip] s d ∧
      BinaryFieldPre d (returnBoundary initial) 0x113e10 16 ∧
      P256At image v (tick+1) 0x113e10 (fun _ => False) := by
  let key := p256Key image
  have branch : GuardOp.Registered (keyBodyTable w key) 0x1137c0 (.branch .jump 5 0x64b) :=
    forWrapper image (fun b => GuardOp.Registered b 0x1137c0 (.branch .jump 5 0x64b))
      (GuardOp.register rfl ⟨by decide, by decide⟩ rfl rfl)
  have dispatched : P256At image v (tick+1) 0x113e10 (fun _ => False) := by
    obtain ⟨row, found, rules, rg, kg, re, ke, safe, len⟩ := branch.row
    apply base.advance src
    intro r p k here i
    obtain ⟨_,_,_,_,cur⟩ := here.cursor src
    have rd := base.paired.2 here
    have ip : k.RIP = 0x1137c0 := cur.fullCPU.rip.symm.trans (base.rip here)
    have pj (a : RamState) (flags : SameFlags (fun _ => False) a k) :
        ProjectedEffects (fun _ => False) a k (row.ramEffect a) (row.effect (attemptState k i.bits)) := by
      rw [re, ke]
      exact AesGcm.DirectBranch.projected .jump _ _ _ (by intro _ h; cases h) flags i
    obtain ⟨t,q,u,owned,a,b⟩ := here.ordinaryRow key v rc ep call machine valid fp src (ip ▸ found)
      rules safe len rd.ram rd.shadow rd.kernel i (rg ▸ base.rip here) (rg ▸ cur.smallCPU.rip.trans ip)
      (kg ▸ fun _ _ => ip) (pj r rd.flags) (pj p rd.shadowFlags)
      (by rw [re]; intro wr mem; cases mem) (by rw [re]; intro wr mem; cases mem)
    exact ⟨t,q,u,owned,⟨a.ramReady,b.ramReady,a.kernelReady,a.flags,b.flags⟩,
      a.ramHeld.rip.trans (by rw [re]; rfl)⟩
  obtain ⟨d,one,ag,dpre⟩ := field_add_jump pre
  exact ⟨d,one,ag,dpre,dispatched⟩

end ProvableZdr.Gate.CryptoBridge.P256Body
