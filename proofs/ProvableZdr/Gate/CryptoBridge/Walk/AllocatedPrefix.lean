import ProvableZdr.Gate.CryptoBridge.Walk.ReadyPrefix
import ProvableZdr.Gate.CryptoBridge.Walk.PushSequence
import ProvableZdr.Gate.CryptoBridge.Walk.RegisterGuard

namespace ProvableZdr.Gate.CryptoBridge.StackPush
open Proof Proof.Crypto Spec Spec.Gate X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs
attribute [local instance] bodyBindings

/-- Pair the measured prologue saves and stack subtraction, then identify the
instruction and stack depth reached on the same raw entry. -/
theorem allocatedAt {w h e ret state initial f g n m pc depth t live} {args : (operation w).1}
    (key : (operation w).2.image ≠ .aesGcm) (v : EntryView e.after initial)
    (rc : Reached installed h e.before) (ep : Endpoint installed h e.before state)
    (call : CryptoCall (operation w).2.image e ret) (entry : e.after.RIP.toNat = (operation w).2.entry)
    (machine : MachineReady initial) (valid : (operation w).2.valid initial args) (fp : Footprint v (operation w).2.image)
    (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)
    (path : Advances (returnBoundary initial) (w.saves.length+1) initial t) (ip : t.RIP = pc)
    (sp : stackPtr t = stackPtr initial - BitVec.ofNat 64 depth) :
    Located (keyBodyTable w key) (w.writeFootprint ((operation w).2.image.output e.after)
      (stackPtr e.after).toNat (stackPtr e.after).toNat) (returnBoundary initial) v.watch initial (runnerRAM v)
      e.after (w.saves.length+1) live pc depth := by
  constructor
  · constructor
    · intro j r p k here hi i
      by_cases saves : j < w.saves.length
      · exact keySaveRows w args key v rc ep call entry machine valid fp here saves i
      · obtain rfl : j = w.saves.length := by omega
        obtain ⟨_,_,_,_,cur⟩ := here.cursor src
        obtain ⟨t,q,u,owned,_⟩ := reachedAllocationReady w args key v rc ep call entry machine valid fp here cur i
        exact ⟨t,q,u,owned⟩
    · intro r p k here
      have ready := here.readyAfterAllocation w args key v rc ep call entry machine valid fp src
      exact ⟨ready.ram,ready.shadow,ready.kernel,fun f _ => ready.flags f trivial,fun f _ => ready.shadowFlags f trivial⟩
  · intro r p k here
    have eq := RunResult.outOfFuel.inj (Option.some.inj (here.rawAdvances.1.symm.trans path))
    rw [eq]
    exact ⟨ip,sp⟩

end ProvableZdr.Gate.CryptoBridge.StackPush
