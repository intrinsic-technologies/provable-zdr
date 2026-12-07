import ProvableZdr.Gate.CryptoBridge.Walk.RegisterSequence
import ProvableZdr.Gate.CryptoBridge.Walk.ScalarStoreReached

namespace ProvableZdr.Gate.CryptoBridge.RegisterEffect.AtPC
open Proof Proof.Crypto Spec Spec.Gate X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs
attribute [local instance] bodyBindings

private abbrev frame (w : Wrapper) (e : Edge) := w.writeFootprint ((operation w).2.image.output e.after)
  (stackPtr e.after).toNat (stackPtr e.after).toNat

/-- Advance a MOV-to-memory row using the guard and byte bound of its own
position in the raw block trace. Source width and addressing mode come from the row. -/
theorem moveFromTrace {h e ret state initial f g n m before len j start live}
    {w : Wrapper} {args : (operation w).1} (key : (operation w).2.image ≠ .aesGcm)
    (v : EntryView e.after initial) (rc : Reached installed h e.before) (ep : Endpoint installed h e.before state)
    (call : CryptoCall (operation w).2.image e ret) (machine : MachineReady initial)
    (valid : (operation w).2.valid initial args) (fp : Footprint v (operation w).2.image)
    (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)
    (path : Advances (returnBoundary initial) before initial start)
    (trace : _root_.Crypto.StoreTrace (keyBodyTable w key).guardedRamWrites? (returnBoundary initial) start len
      (fun addr => frame w e addr.toNat)) (short : j < len)
    (x : ScalarStore) (row : x.Registered (keyBodyTable w key)) {val} (move : x.op = .move val)
    (base : AtPC (keyBodyTable w key) (frame w e) (returnBoundary initial) v.watch initial (runnerRAM v) e.after
      (before+j) x.pc live) :
    AtPC (keyBodyTable w key) (frame w e) (returnBoundary initial) v.watch initial (runnerRAM v) e.after
      (before+j+1) (x.pc + BitVec.ofNat 64 x.length) live := by
  apply base.advance src
  intro r p k here i
  obtain ⟨_,_,_,_,cur⟩ := here.cursor src
  have pc : k.RIP = x.pc := cur.fullCPU.rip.symm.trans (base.rip here)
  have rd := base.paired.2 here
  obtain ⟨t,q,u,step,tr,qr,ur,tf,qf⟩ := ScalarStore.reached w args key v rc ep call machine valid fp src path trace
    short here row pc (live := live) (fun f h => rd.flags f h.1) (fun f h => rd.shadowFlags f h.1)
    (by simp [ScalarStore.FlagInputEq,move,ScalarStore.flagInput]) (by simp [ScalarStore.FlagInputEq,move,ScalarStore.flagInput])
    (by simp [move,ScalarStore.Live]) rd.shadow rd.kernel i
  obtain ⟨measured,lookup,checked,_⟩ := row.row
  obtain ⟨actual,found,_,_,effect⟩ := step.decoded
  cases Option.some.inj (found.symm.trans (pc ▸ lookup))
  have ip : u.RIP = x.pc + BitVec.ofNat 64 x.length := by
    rw [checked.kernelEffect] at effect
    rcases effect with h | h <;> exact h.rip
  exact ⟨t,q,u,step,⟨tr,qr,ur,tf,qf⟩,step.fullCPU.rip.trans ip⟩

end ProvableZdr.Gate.CryptoBridge.RegisterEffect.AtPC
