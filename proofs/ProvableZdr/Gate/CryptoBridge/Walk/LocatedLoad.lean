import ProvableZdr.Gate.CryptoBridge.Walk.RegisterSequence
import ProvableZdr.Gate.CryptoBridge.Walk.RawBacking
import ProvableZdr.Gate.CryptoBridge.Walk.ScalarLoad

namespace ProvableZdr.Gate.CryptoBridge.RegisterEffect.AtPC
open Proof Proof.Crypto Spec Spec.Gate X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs
attribute [local instance] bodyBindings

/-- Preserve a known register value through an already-paired row disjoint
from that register. Peer steps leave the raw register unchanged. -/
theorem keepRegister {text} {table : BodyTable text} {inside b watch initial small origin f g n m j pc live reg value}
    (src : KeyCursor b watch f g n m initial small origin)
    (first : AtPC table inside b watch initial small origin j pc live)
    {next after} (last : AtPC table inside b watch initial small origin (j+1) next after)
    (old : ∀ {r p k}, KeyReach table inside b watch initial small origin j r p k → r.GPR[gprIndex reg] = value)
    (noWrite : ∃ row, table.lookup pc.toNat = some row ∧ ∀ k, Component.reg reg ∉ (row.effect k).components)
    {r p k} (here : KeyReach table inside b watch initial small origin (j+1) r p k) : r.GPR[gprIndex reg] = value := by
  apply here.afterOne src (fun r _ _ => r.GPR[gprIndex reg] = value) (fun _ prev => prev)
  intro r p k before i
  obtain ⟨t,q,u,owned⟩ := last.paired.1 before (Nat.lt_succ_self _) i
  obtain ⟨_,_,_,_,cur⟩ := before.cursor src
  obtain ⟨row,found,kept⟩ := noWrite
  have ip : k.RIP = pc := cur.fullCPU.rip.symm.trans (first.rip before)
  exact ⟨t,q,u,owned,(owned.keepsRegister cur.fullCPU (ip ▸ found) reg (kept _)).trans (old before)⟩

private abbrev inside (w : Wrapper) (e : Edge) := w.writeFootprint ((operation w).2.image.output e.after)
  (stackPtr e.after).toNat (stackPtr e.after).toNat

/-- Pair an integer load with the readable and watched operand at its actual reached tick. -/
theorem loadReachedOperand {h e ret state initial f g n m j live} {w : Wrapper} {args : (operation w).1}
    (key : (operation w).2.image ≠ .aesGcm) (v : EntryView e.after initial)
    (rc : Reached installed h e.before) (ep : Endpoint installed h e.before state)
    (call : CryptoCall (operation w).2.image e ret) (machine : MachineReady initial)
    (valid : (operation w).2.valid initial args) (fp : Footprint v (operation w).2.image)
    (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)
    (x : ScalarLoad) (row : x.Registered (keyBodyTable w key))
    (start : AtPC (keyBodyTable w key) (inside w e) (returnBoundary initial)
      v.watch initial (runnerRAM v) e.after j x.pc live)
    (operand : ∀ {r p k}, KeyReach (keyBodyTable w key) (inside w e) (returnBoundary initial) v.watch initial
      (runnerRAM v) e.after j r p k → MemReadable r (x.addr r) (x.bits/8) ∧
      ∀ z < x.bits/8, v.watch (x.addr r + BitVec.ofNat 64 z)) :
    AtPC (keyBodyTable w key) (inside w e) (returnBoundary initial) v.watch initial (runnerRAM v)
      e.after (j+1) (x.pc + BitVec.ofNat 64 x.length) live := by
  apply start.advance src
  intro r p k here i
  obtain ⟨_,_,_,_,cur⟩ := here.cursor src
  have rd := start.paired.2 here
  obtain ⟨read,watched⟩ := operand here
  obtain ⟨t,q,u,owned,a,b,c,d,g,held⟩ := ScalarLoad.reached key v rc ep call machine valid fp src here row
    (cur.fullCPU.rip.symm.trans (start.rip here)) read watched
    rd.flags rd.shadowFlags rd.ram rd.shadow rd.kernel i
  exact ⟨t,q,u,owned,⟨a,b,c,d,g⟩,held.rip⟩

/-- A scalar load from a watched entry operand is readable at every reached
occurrence with that evaluated address. The original byte values may have changed. -/
theorem loadEntryOperand {h e ret state initial f g n m j live address} {w : Wrapper} {args : (operation w).1}
    (key : (operation w).2.image ≠ .aesGcm) (v : EntryView e.after initial)
    (rc : Reached installed h e.before) (ep : Endpoint installed h e.before state)
    (call : CryptoCall (operation w).2.image e ret) (machine : MachineReady initial)
    (valid : (operation w).2.valid initial args) (fp : Footprint v (operation w).2.image)
    (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)
    (x : ScalarLoad) (row : x.Registered (keyBodyTable w key))
    (start : AtPC (keyBodyTable w key) (inside w e) (returnBoundary initial)
      v.watch initial (runnerRAM v) e.after j x.pc live)
    (data : MemReadable initial address (x.bits/8)) (watched : ∀ k < x.bits/8, v.watch (address + BitVec.ofNat 64 k))
    (position : ∀ {r p k}, KeyReach (keyBodyTable w key) (inside w e) (returnBoundary initial) v.watch initial
      (runnerRAM v) e.after j r p k → x.addr r = address) :
    AtPC (keyBodyTable w key) (inside w e) (returnBoundary initial) v.watch initial (runnerRAM v)
      e.after (j+1) (x.pc + BitVec.ofNat 64 x.length) live := by
  apply loadReachedOperand key v rc ep call machine valid fp src x row start
  intro r p k here
  rw [position here]
  exact ⟨P256.Proofs.Program.readable_of_grow data (fun addr => (here.backed addr).1),watched⟩

end ProvableZdr.Gate.CryptoBridge.RegisterEffect.AtPC
