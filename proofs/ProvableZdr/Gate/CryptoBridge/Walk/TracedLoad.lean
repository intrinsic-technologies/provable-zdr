import ProvableZdr.Gate.CryptoBridge.Walk.LocatedLoad
import ProvableZdr.Gate.CryptoBridge.Walk.GuardedTrace

namespace ProvableZdr.Gate.CryptoBridge.RegisterEffect.AtPC
open Proof Proof.Crypto Spec Spec.Gate X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs
attribute [local instance] bodyBindings

private abbrev frame (w : Wrapper) (e : Edge) := w.writeFootprint ((operation w).2.image.output e.after)
  (stackPtr e.after).toNat (stackPtr e.after).toNat

/-- A block trace supplies the actual raw guard of a load. The caller supplies
the byte observation for the evaluated operand at that same tick. -/
theorem loadFromTrace {h e ret state initial f g n m before len j start live allowed} {w : Wrapper}
    {args : (operation w).1} (key : (operation w).2.image ≠ .aesGcm)
    (v : EntryView e.after initial) (rc : Reached installed h e.before) (ep : Endpoint installed h e.before state)
    (call : CryptoCall (operation w).2.image e ret) (machine : MachineReady initial)
    (valid : (operation w).2.valid initial args) (fp : Footprint v (operation w).2.image)
    (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)
    (path : Advances (returnBoundary initial) before initial start)
    (trace : _root_.Crypto.StoreTrace (keyBodyTable w key).guardedRamWrites? (returnBoundary initial) start len allowed)
    (short : j < len) (x : ScalarLoad) (row : x.Registered (keyBodyTable w key))
    (base : AtPC (keyBodyTable w key) (frame w e) (returnBoundary initial) v.watch initial (runnerRAM v) e.after
      (before+j) x.pc live)
    (watched : ∀ {r p k}, KeyReach (keyBodyTable w key) (frame w e) (returnBoundary initial) v.watch initial
      (runnerRAM v) e.after (before+j) r p k → ∀ k < x.bits/8, v.watch (x.addr r + BitVec.ofNat 64 k)) :
    AtPC (keyBodyTable w key) (frame w e) (returnBoundary initial) v.watch initial (runnerRAM v) e.after
      (before+j+1) (x.pc + BitVec.ofNat 64 x.length) live := by
  apply base.advance src
  intro r p k here i
  obtain ⟨_,_,_,_,cur⟩ := here.cursor src
  obtain ⟨_,actual,_⟩ := here.blockObservation path (trace j short)
  obtain ⟨measured,found,rr,pre,_⟩ := BodyTable.guardedAt actual
  have ip := base.rip here
  rw [ip] at found
  obtain ⟨listed,lookup,checked,_⟩ := row.row
  cases Option.some.inj (found.symm.trans lookup)
  rw [checked.raw] at pre
  have ready := base.paired.2 here
  obtain ⟨t,q,u,owned,a,b,c,d,g,held⟩ := ScalarLoad.reached key v rc ep call machine valid fp src here row
    (cur.fullCPU.rip.symm.trans ip) ⟨pre.read.low,pre.read.mem⟩ (watched here) ready.flags ready.shadowFlags
    rr ready.shadow ready.kernel i
  exact ⟨t,q,u,owned,⟨a,b,c,d,g⟩,held.rip⟩

end ProvableZdr.Gate.CryptoBridge.RegisterEffect.AtPC
