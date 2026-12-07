import ProvableZdr.Gate.CryptoBridge.Walk.AllocatedPrefix
import ProvableZdr.Gate.CryptoBridge.Walk.RegisterSequence
import ProvableZdr.Gate.CryptoBridge.Walk.ScalarDestination
import ProvableZdr.Gate.CryptoBridge.Walk.ScalarLoad
import ProvableZdr.Gate.CryptoBridge.Walk.RawBacking
import P256.Proofs.Program.CallMemory

namespace ProvableZdr.Gate.CryptoBridge.P256Body
open Proof Proof.Crypto Spec Spec.Gate X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs
open P256.Spec.Program P256.Spec.Program.Routines P256.Proofs.Program
attribute [local instance] bodyBindings

private abbrev inside (w : Wrapper) (e : Edge) := w.writeFootprint ((operation w).2.image.output e.after)
  (stackPtr e.after).toNat (stackPtr e.after).toNat

section
variable {h e ret state initial f g n m routine inputs slices} {w : Wrapper} {args : (operation w).1}
variable (key : (operation w).2.image ≠ .aesGcm) (v : EntryView e.after initial)
  (rc : Reached installed h e.before) (ep : Endpoint installed h e.before state)
  (call : CryptoCall (operation w).2.image e ret) (machine : MachineReady initial)
  (valid : (operation w).2.valid initial args) (fp : Footprint v (operation w).2.image)
  (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)
  (raw : ValidCallWithSlices routine initial inputs slices)

include key v rc ep call machine valid fp src raw in
/-- Load the caller's observed heap-length word above the return address, using
the measured post-allocation RSP to recover its address. -/
theorem heapLengthLoad {tick live depth} (word : wordAt e.after (reg e.after .rsp+8) 0)
    (x : ScalarLoad) (row : x.Registered (keyBodyTable w key)) (len : x.bits/8 = 8)
    (addr : ∀ s : RamState, x.addr s = stackPtr s + (BitVec.ofNat 64 depth + 8))
    (loc : StackPush.Located (keyBodyTable w key) (inside w e) (returnBoundary initial)
      v.watch initial (runnerRAM v) e.after tick live x.pc depth) :
    RegisterEffect.AtPC (keyBodyTable w key) (inside w e) (returnBoundary initial)
      v.watch initial (runnerRAM v) e.after (tick+1) (x.pc + BitVec.ofNat 64 x.length) live := by
  have base : RegisterEffect.AtPC (keyBodyTable w key) (inside w e) (returnBoundary initial) v.watch
      initial (runnerRAM v) e.after tick x.pc live := ⟨loc.paired,fun here => (loc.position here).1⟩
  apply base.advance src
  intro r p k here i
  have rd := loc.paired.2 here
  obtain ⟨_,_,_,_,cur⟩ := here.cursor src
  have pos : x.addr r = stackPtr initial + 8 := by
    rw [addr,(loc.position here).2,← BitVec.add_assoc,BitVec.sub_add_cancel]
  have rdMem : MemReadable r (x.addr r) (x.bits/8) := by
    rw [pos,len]
    exact heap_length_memReadable raw (fun a => (here.backed a).1)
  have observed : ∀ j < x.bits/8, v.watch (x.addr r + BitVec.ofNat 64 j) := by
    have bound := raw.stackAvailable.2
    let sp := (stackPtr initial).toNat
    change sp - routine.minStackBytes + (sp + 16 - (sp - routine.minStackBytes)) < 2^32 at bound
    have same : sp = reg e.after .rsp := congrArg BitVec.toNat (v.registers .rsp)
    have watched := fp.coversObserved word (by rw [littleBytes_size,← same]; omega)
    intro j hj
    obtain hj : j < 8 := len ▸ hj
    have got := watched ⟨j,by simpa only [littleBytes_size] using hj⟩
    change v.watch (BitVec.ofNat 64 (reg e.after .rsp + 8 + j)) at got
    rw [← same,BitVec.ofNat_add,BitVec.ofNat_add,BitVec.ofNat_toNat] at got
    exact pos ▸ got
  obtain ⟨t,q,u,owned,a,b,c,d,g,held⟩ := ScalarLoad.reached key v rc ep call machine valid fp src here row
    (cur.fullCPU.rip.symm.trans (base.rip here)) rdMem observed rd.flags rd.shadowFlags rd.ram rd.shadow rd.kernel i
  exact ⟨t,q,u,owned,⟨a,b,c,d,g⟩,held.rip⟩

include key v rc ep call machine valid fp src raw in
/-- The allocator and random-source fields occupy the first forty bytes of the
linked arena. Check the evaluated address against that range for each store. -/
theorem arenaMove {tick live off} (arena : w.arena = (0x300000,0x11000)) (fit : off + 8 ≤ 40)
    (x : ScalarStore) (row : x.Registered (keyBodyTable w key)) (len : x.bits/8 = 8)
    {val} (move : x.op = .move val) (addr : ∀ s : RamState, x.addr s = 0x300000 + BitVec.ofNat 64 off)
    (base : RegisterEffect.AtPC (keyBodyTable w key) (inside w e) (returnBoundary initial)
      v.watch initial (runnerRAM v) e.after tick x.pc live) :
    RegisterEffect.AtPC (keyBodyTable w key) (inside w e) (returnBoundary initial)
      v.watch initial (runnerRAM v) e.after (tick+1) (x.pc + BitVec.ofNat 64 x.length) live := by
  apply base.advance src
  intro r p k here i
  obtain ⟨_,_,_,_,cur⟩ := here.cursor src
  have ready := base.paired.2 here
  have rd : KeyReady (ScalarStore.Incoming x.op live) r p k :=
    ⟨ready.ram,ready.shadow,ready.kernel,fun f h => ready.flags f h.1,fun f h => ready.shadowFlags f h.1⟩
  have data : DataWritable r (x.addr r) (x.bits/8) := by
    rw [addr,len]
    have mem := call_statics_writable raw (fun a => (here.backed a).1) fit
    exact ⟨mem.low,mem.mem,mem.tables⟩
  have bytes {a} (hit : (Component.mem (x.addr r) (x.bits/8)).Covers a) : inside w e a.toNat := by
    rw [addr,len] at hit
    obtain ⟨j,hj,rfl⟩ := hit
    apply Or.inr ∘ Or.inr
    rw [arena]
    change 0x300000 ≤ _ ∧ _ < 0x300000 + 0x11000
    simp only [BitVec.toNat_add,BitVec.toNat_ofNat,BitVec.reduceToNat,Nat.reducePow]
    omega
  obtain ⟨t,q,u,owned,next,held,_,_⟩ := ScalarStore.atDestination key v rc ep call machine valid fp src here row
    (cur.fullCPU.rip.symm.trans (base.rip here)) rd (by simp [ScalarStore.FlagInputEq,move,ScalarStore.flagInput])
    (by simp [ScalarStore.FlagInputEq,move,ScalarStore.flagInput]) (by simp [move,ScalarStore.Live]) data (fun _ => bytes) i
  exact ⟨t,q,u,owned,next,held.rip⟩

end
end ProvableZdr.Gate.CryptoBridge.P256Body
