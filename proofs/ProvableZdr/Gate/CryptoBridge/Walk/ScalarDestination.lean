import ProvableZdr.Gate.CryptoBridge.Walk.ScalarStoreStep
import ProvableZdr.Gate.CryptoBridge.Walk.BlockReady
import ProvableZdr.Gate.CryptoBridge.Walk.Ordinary

namespace ProvableZdr.Gate.CryptoBridge.ScalarStore
open X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.Bridge
open Proof Proof.Crypto Spec Spec.Gate
attribute [local instance] bodyBindings

/-- A reached scalar store is determined by its actual writable destination,
the owned bytes of that operand, and the flags the operation reads. -/
theorem atDestination {h e ret state initial f g n m j r p k live} {w : Wrapper}
    (key : (operation w).2.image ≠ .aesGcm) {args : (operation w).1} (v : EntryView e.after initial)
    (rc : Reached installed h e.before) (ep : Endpoint installed h e.before state)
    (call : CryptoCall (operation w).2.image e ret) (machine : MachineReady initial)
    (valid : (operation w).2.valid initial args) (fp : Footprint v (operation w).2.image)
    (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)
    (here : KeyReach (keyBodyTable w key) (w.writeFootprint ((operation w).2.image.output e.after)
      (stackPtr e.after).toNat (stackPtr e.after).toNat) (returnBoundary initial) v.watch initial (runnerRAM v) e.after j r p k)
    {x : ScalarStore} (reg : Registered (keyBodyTable w key) x) (ip : k.RIP = x.pc)
    (ready : KeyReady (Incoming x.op live) r p k)
    (inputs : x.FlagInputEq r k) (little : x.FlagInputEq p k) (defined : ∀ f, live f → Live x.op f)
    (data : DataWritable r (x.addr r) (x.bits/8))
    (bytes : ∀ a, (Component.mem (x.addr r) (x.bits/8)).Covers a → w.writeFootprint
      ((operation w).2.image.output e.after) (stackPtr e.after).toNat (stackPtr e.after).toNat a.toNat)
    (i : StepInputs) : ∃ t q u, KeyOwned (keyBodyTable w key) (returnBoundary initial) v.watch
      (w.writeFootprint ((operation w).2.image.output e.after) (stackPtr e.after).toNat (stackPtr e.after).toNat)
      r p k i t q u ∧ KeyReady live t q u ∧
      (x.effect r).Holds r t ∧ (x.effect p).Holds p q ∧ (x.effect (attemptState k i.bits)).Holds k u := by
  obtain ⟨_, _, _, _, cur⟩ := here.cursor src
  obtain ⟨row, found, checked, rules, free, len⟩ := reg.row
  have pre : row.ramGuard r := checked.bareGuard ▸ rawPre.mpr ⟨cur.fullCPU.rip.trans ip, data⟩
  have bound : ∀ wr ∈ (row.ramEffect r).writes, ∀ a, wr.component.Covers a → w.writeFootprint
      ((operation w).2.image.output e.after) (stackPtr e.after).toNat (stackPtr e.after).toNat a.toNat := by
    rw [checked.bareEffect]
    intro wr member a hit
    obtain ⟨dst, hd, comp⟩ := x.destination r
    obtain rfl : wr = dst := (List.mem_singleton.mp member).trans (List.mem_singleton.mp hd).symm
    exact bytes a (comp ▸ hit)
  have resident := keyResidentAtEntry w v rc ep call fp
  obtain ⟨rawP, guard, bigWord, smallWord⟩ := access checked fp here cur.fullCPU cur.smallCPU
    ((here.space src) ▸ resident) (fun _ => watchFootprint fp src resident) pre bound i
  have full := projected checked i (x.effect_eq cur.fullCPU.regs inputs bigWord) ready.flags defined
  have shadow := projected checked i (x.effect_eq cur.smallCPU.regs little smallWord) ready.shadowFlags defined
  obtain ⟨t,q,u,owned,left,right⟩ := here.ordinaryRow key v rc ep call machine valid fp src (ip ▸ found)
    rules free len ready.ram ready.shadow ready.kernel i pre rawP guard full shadow
    (checked.bareEffect ▸ x.full r reg.wholeBytes) bound
  exact ⟨t,q,u,owned,⟨left.ramReady,right.ramReady,left.kernelReady,left.flags,right.flags⟩,
    checked.bareEffect ▸ left.ramHeld, checked.bareEffect ▸ right.ramHeld, checked.kernelEffect ▸ left.kernelHeld⟩

end ProvableZdr.Gate.CryptoBridge.ScalarStore
