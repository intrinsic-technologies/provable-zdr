import ProvableZdr.Gate.CryptoBridge.Walk.IndirectWord
import ProvableZdr.Gate.CryptoBridge.Walk.ScalarLoad
import ProvableZdr.Gate.CryptoBridge.Walk.RegisterSequence

namespace ProvableZdr.Gate.CryptoBridge.RegisterEffect.AtPC
open Proof Proof.Crypto Spec Spec.Gate X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs
attribute [local instance] bodyBindings

/-- A scalar table lookup may compute its address from registers. Once the raw
path identifies the slot, its measured bytes supply the read on all three machines. -/
theorem measuredLoad64 {h e ret state initial f g n m tick live slot value}
    {w : Wrapper} {args : (operation w).1} (key : (operation w).2.image ≠ .aesGcm)
    (v : EntryView e.after initial) (rc : Reached installed h e.before) (ep : Endpoint installed h e.before state)
    (call : CryptoCall (operation w).2.image e ret) (machine : MachineReady initial)
    (valid : (operation w).2.valid initial args) (fp : Footprint v (operation w).2.image)
    (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)
    (x : ScalarLoad) (width : x.bits = 64) (row : x.Registered (keyBodyTable w key))
    (word : IndirectCall.MeasuredWord (operation w).2.image slot value)
    (start : AtPC (keyBodyTable w key) (w.writeFootprint ((operation w).2.image.output e.after)
      (stackPtr e.after).toNat (stackPtr e.after).toNat) (returnBoundary initial) v.watch initial (runnerRAM v)
      e.after tick x.pc live)
    (address : ∀ {r p k}, KeyReach (keyBodyTable w key) (w.writeFootprint ((operation w).2.image.output e.after)
      (stackPtr e.after).toNat (stackPtr e.after).toNat) (returnBoundary initial) v.watch initial (runnerRAM v)
      e.after tick r p k → x.addr r = slot) :
    AtPC (keyBodyTable w key) (w.writeFootprint ((operation w).2.image.output e.after)
      (stackPtr e.after).toNat (stackPtr e.after).toNat) (returnBoundary initial) v.watch initial (runnerRAM v)
      e.after (tick+1) (x.pc + BitVec.ofNat 64 x.length) live := by
  apply start.advance src
  intro r p k here i
  obtain ⟨_,_,_,_,cur⟩ := here.cursor src
  obtain ⟨big,small,_⟩ := here.images key v rc ep call fp src (keyLoadedAtEntry valid)
    (keyLoadedAtEntry (keyRunnerValid w key fp machine valid))
  obtain ⟨floor,limit,_⟩ := word.bounds
  have readR := (word.bytes w rfl big).readable limit
  have readP := (word.bytes w rfl small).readable limit
  have addr := address here
  have readable : MemReadable r (x.addr r) (x.bits/8) := by rw [addr,width]; exact readR
  have watched : ∀ j < x.bits/8, v.watch (x.addr r + BitVec.ofNat 64 j) := by
    rw [addr,width]
    intro j hj
    change j < 8 at hj
    have loc : (slot + BitVec.ofNat 64 j).toNat = slot.toNat+j := by
      rw [BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : j < 2^64),Nat.mod_eq_of_lt (by omega)]
    exact here.watchedOperand v fp (keyResidentAtEntry w v rc ep call fp) src
      (by rw [loc]; omega) (.inr (by rw [loc]; omega)) (readP.mem j hj)
  have rd := start.paired.2 here
  obtain ⟨t,q,u,owned,rt,rq,ru,ft,fq,held⟩ := ScalarLoad.reached key v rc ep call machine valid fp src here row
    (cur.fullCPU.rip.symm.trans (start.rip here)) readable watched rd.flags rd.shadowFlags rd.ram rd.shadow rd.kernel i
  exact ⟨t,q,u,owned,⟨rt,rq,ru,ft,fq⟩,held.rip⟩

end ProvableZdr.Gate.CryptoBridge.RegisterEffect.AtPC
