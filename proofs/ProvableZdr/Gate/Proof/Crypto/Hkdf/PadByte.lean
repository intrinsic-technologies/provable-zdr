import ProvableZdr.Gate.Proof.Crypto.Hkdf.PadRows

namespace ProvableZdr.Gate.Proof.Crypto.HkdfRows
open Prelude X86 X86.Machine X86.UserProcess X86Proofs CryptoBridge LinuxUser LinuxUserProofs
open Hkdf.Proofs.Common.Pad Hkdf.Proofs.Common.Machine Spec Spec.Gate
attribute [local instance] bodyBindings

private abbrev frame (w : Wrapper) (e : Edge) := w.writeFootprint ((operation w).2.image.output e.after)
  (stackPtr e.after).toNat (stackPtr e.after).toNat

/-- Pair one indexed byte XOR at its measured tick. The raw counter selects
one of the 64 bytes in the very same pad buffer that the RAM proof updates. -/
theorem padByte {w h e ret state initial f g n m tick round idx s bytes} {args : (operation w).1}
    (key : (operation w).2.image ≠ .aesGcm) (v : EntryView e.after initial)
    (dep : Reached installed h e.before) (ep : Endpoint installed h e.before state) (call : CryptoCall (operation w).2.image e ret)
    (machine : MachineReady initial) (valid : (operation w).2.valid initial args) (fp : Footprint v (operation w).2.image)
    (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)
    (variant : Variant) (rows : PadRows (keyBodyTable w key) variant)
    (path : Advances (returnBoundary initial) tick initial s) (pos : Position variant s round idx bytes)
    (inLoop : round < 16) (byte : idx < 4)
    (within : ∀ a, (Component.mem (buffer variant s) 64).Covers a → frame w e a.toNat)
    (base : PairedPrefix (keyBodyTable w key) (frame w e) (returnBoundary initial) v.watch initial (runnerRAM v) e.after
      tick GuardOp.live) :
    PairedPrefix (keyBodyTable w key) (frame w e) (returnBoundary initial) v.watch initial (runnerRAM v) e.after (tick+1) GuardOp.live := by
  apply PairedPrefix.extend src base (by omega)
  intro j r p k here lo hi ready i
  obtain rfl : j = tick := by omega
  have same : r = s := RunResult.outOfFuel.inj (Option.some.inj (here.rawAdvances.1.symm.trans path))
  subst r
  let x := padStore variant (fin4 idx byte)
  have addr : x.addr s = buffer variant s + BitVec.ofNat 64 (4*round+idx) :=
    mode_address variant idx round byte pos.counter _
  have index : 4*round+idx < 64 := by omega
  have width : x.bits / 8 = 1 := by simp [x,padStore]
  have write : MemWritable s (buffer variant s + BitVec.ofNat 64 (4*round+idx)) 1 := pos.toMemory.byte_writable _ index
  obtain ⟨_,_,_,_,cur⟩ := here.cursor src
  obtain ⟨t,q,u,owned,rd,_⟩ := ScalarStore.atDestination (x := x) (live := GuardOp.live) key v dep ep call machine valid fp src here
    (rows.store _) (cur.fullCPU.rip.symm.trans pos.rip)
    ⟨ready.ram,ready.shadow,ready.kernel,fun f h => ready.flags f h.1,fun f h => ready.shadowFlags f h.1⟩
    rfl rfl (fun _ h => h) (by rw [addr,width]; exact write.writable) (by
      intro a cover
      obtain ⟨j,limit,rfl⟩ := cover
      rw [width] at limit
      obtain rfl : j = 0 := by omega
      apply within
      exact ⟨4*round+idx,index,by simpa only [BitVec.ofNat_eq_ofNat,BitVec.add_zero] using addr⟩) i
  exact ⟨t,q,u,owned,rd⟩

end ProvableZdr.Gate.Proof.Crypto.HkdfRows
