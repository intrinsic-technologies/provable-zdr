import ProvableZdr.Gate.CryptoBridge.Walk.RegisterGuard
import ProvableZdr.Gate.CryptoBridge.Walk.RegisterSequence

namespace ProvableZdr.Gate.CryptoBridge.RegisterEffect.AtPC
open Proof Proof.Crypto Spec Spec.Gate X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs
attribute [local instance] bodyBindings

section
variable {h e ret state initial f g n m} {w : Wrapper} {args : (operation w).1}
variable (key : (operation w).2.image ≠ .aesGcm) (v : EntryView e.after initial)
  (rc : Reached installed h e.before) (ep : Endpoint installed h e.before state)
  (call : CryptoCall (operation w).2.image e ret) (machine : MachineReady initial)
  (valid : (operation w).2.valid initial args) (fp : Footprint v (operation w).2.image)
  (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)

private abbrev atSite (w : Wrapper) (key : (operation w).2.image ≠ .aesGcm) {e : Edge} {r}
    (v : EntryView e.after r) (tick : Nat) (pc : BitVec 64) :=
  AtPC (keyBodyTable w key) (w.writeFootprint ((operation w).2.image.output e.after)
    (stackPtr e.after).toNat (stackPtr e.after).toNat) (returnBoundary r) v.watch r
    (runnerRAM v) e.after tick pc GuardOp.live

include v rc ep call machine valid fp src in
theorem guard {tick pc next op} (start : atSite w key v tick pc) (reg : GuardOp.Registered (keyBodyTable w key) pc op)
    (ip : ∀ r : RamState, (op.effect pc r).rip = next) : atSite w key v (tick+1) next := by
  apply start.advance src
  intro r p k here i
  obtain ⟨_, _, _, _, cur⟩ := here.cursor src
  obtain ⟨t,q,u,owned,ready,held⟩ := GuardOp.reachedEffect key v rc ep call machine valid fp src here reg
    (cur.fullCPU.rip.symm.trans (start.rip here)) (start.paired.2 here) i
  exact ⟨t,q,u,owned,ready,held.rip.trans (ip r)⟩

include v rc ep call machine valid fp src in
/-- A measured transfer selects the actual raw destination at the next tick.
Both RAMs and the Linux attempt take the same decision under the live flags. -/
theorem guardTo {tick pc next op} (start : atSite w key v tick pc) (reg : GuardOp.Registered (keyBodyTable w key) pc op)
    (dest : ∃ r, Advances (returnBoundary initial) (tick+1) initial r ∧ r.RIP = next) :
    atSite w key v (tick+1) next := by
  constructor
  · apply PairedPrefix.extend src start.paired (Nat.le_succ _)
    intro j r p k here lo hi ready i
    obtain rfl : j = tick := by omega
    obtain ⟨_, _, _, _, cur⟩ := here.cursor src
    exact GuardOp.reached key v rc ep call machine valid fp src here reg
      (cur.fullCPU.rip.symm.trans (start.rip here)) ready i
  · intro r p k here
    obtain ⟨q, run, pc⟩ := dest
    cases Option.some.inj (here.rawAdvances.1.symm.trans run)
    exact pc

end
end ProvableZdr.Gate.CryptoBridge.RegisterEffect.AtPC
