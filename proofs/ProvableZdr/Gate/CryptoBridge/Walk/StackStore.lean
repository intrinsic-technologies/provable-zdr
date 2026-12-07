import ProvableZdr.Gate.CryptoBridge.Walk.ScalarDestination
import ProvableZdr.Gate.CryptoBridge.Walk.RegisterSequence
import ProvableZdr.Gate.CryptoBridge.Walk.RawBacking
import ProvableZdr.Gate.CryptoBridge.Walk.StackBounds

namespace ProvableZdr.Gate.CryptoBridge.RegisterEffect.AtPC
open Proof Proof.Crypto Spec Spec.Gate X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs
attribute [local instance] bodyBindings

/-- Execute a scalar MOV of any supported width into a writable slot at the reached depth. -/
theorem stackMoveWritable {h e ret state initial f g n m tick live offset} {w : Wrapper} {args : (operation w).1}
    (key : (operation w).2.image ≠ .aesGcm) (v : EntryView e.after initial)
    (rc : Reached installed h e.before) (ep : Endpoint installed h e.before state)
    (call : CryptoCall (operation w).2.image e ret) (machine : MachineReady initial)
    (valid : (operation w).2.valid initial args) (fp : Footprint v (operation w).2.image)
    (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)
    (x : ScalarStore) (start : AtPC (keyBodyTable w key) (w.writeFootprint ((operation w).2.image.output e.after)
      (stackPtr e.after).toNat (stackPtr e.after).toNat) (returnBoundary initial) v.watch initial (runnerRAM v) e.after tick x.pc live)
    (row : x.Registered (keyBodyTable w key)) {val} (move : x.op = .move val)
    (position : ∀ {r p k}, KeyReach (keyBodyTable w key) (w.writeFootprint ((operation w).2.image.output e.after)
      (stackPtr e.after).toNat (stackPtr e.after).toNat) (returnBoundary initial) v.watch initial (runnerRAM v)
      e.after tick r p k → x.addr r = stackPtr initial - BitVec.ofNat 64 offset)
    (writable : MemWritable initial (stackPtr initial - BitVec.ofNat 64 offset) (x.bits/8))
    (fits : offset ≤ w.stackBudget) (top : x.bits/8 ≤ offset) :
    AtPC (keyBodyTable w key) (w.writeFootprint ((operation w).2.image.output e.after)
      (stackPtr e.after).toNat (stackPtr e.after).toNat) (returnBoundary initial) v.watch initial
      (runnerRAM v) e.after (tick+1) (x.pc + BitVec.ofNat 64 x.length) live := by
  apply start.advance src
  intro r p k here i
  have addr := position here
  obtain ⟨_, _, _, _, cur⟩ := here.cursor src
  have stack := stackOfValid w valid
  have mem := P256.Proofs.Program.writable_of_grow writable (fun a => (here.backed a).1)
  have data : DataWritable r (x.addr r) (x.bits/8) := by rw [addr]; exact ⟨mem.low, mem.mem, mem.tables⟩
  have ready := start.paired.2 here
  have rd : KeyReady (ScalarStore.Incoming x.op live) r p k :=
    ⟨ready.ram, ready.shadow, ready.kernel, fun f h => ready.flags f h.1, fun f h => ready.shadowFlags f h.1⟩
  obtain ⟨t,q,u,owned,next,held,_,_⟩ := ScalarStore.atDestination key v rc ep call machine valid fp src here row
    (cur.fullCPU.rip.symm.trans (start.rip here)) rd
    (by simp [ScalarStore.FlagInputEq,move,ScalarStore.flagInput])
    (by simp [ScalarStore.FlagInputEq,move,ScalarStore.flagInput]) (by simp [move,ScalarStore.Live]) data
    (fun a hit => stackBytesInsideEntry w v stack fits (bytes := x.bits/8) top (addr ▸ hit)) i
  exact ⟨t,q,u,owned,next,held.rip⟩

/-- Execute an aligned stack store whose address is known at every reached occurrence. -/
theorem stackMoveAtReached {h e ret state initial f g n m tick live offset} {w : Wrapper} {args : (operation w).1}
    (key : (operation w).2.image ≠ .aesGcm) (v : EntryView e.after initial)
    (rc : Reached installed h e.before) (ep : Endpoint installed h e.before state)
    (call : CryptoCall (operation w).2.image e ret) (machine : MachineReady initial)
    (valid : (operation w).2.valid initial args) (fp : Footprint v (operation w).2.image)
    (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)
    (x : ScalarStore) (start : AtPC (keyBodyTable w key) (w.writeFootprint ((operation w).2.image.output e.after)
      (stackPtr e.after).toNat (stackPtr e.after).toNat) (returnBoundary initial) v.watch initial (runnerRAM v) e.after tick x.pc live)
    (row : x.Registered (keyBodyTable w key)) (bits : x.bits = 64) {val} (move : x.op = .move val)
    (position : ∀ {r p k}, KeyReach (keyBodyTable w key) (w.writeFootprint ((operation w).2.image.output e.after)
      (stackPtr e.after).toNat (stackPtr e.after).toNat) (returnBoundary initial) v.watch initial (runnerRAM v)
      e.after tick r p k → x.addr r = stackPtr initial - BitVec.ofNat 64 offset)
    (pages : (Prelude.Stack.region initial w.stackBudget).Avoids P256.Spec.Program.Routines.InPageTables)
    (fits : offset ≤ w.stackBudget) (aligned : offset % 8 = 0) (room : 8 ≤ offset := by first | decide | omega) :
    AtPC (keyBodyTable w key) (w.writeFootprint ((operation w).2.image.output e.after)
      (stackPtr e.after).toNat (stackPtr e.after).toNat) (returnBoundary initial) v.watch initial
      (runnerRAM v) e.after (tick+1) (x.pc + BitVec.ofNat 64 x.length) live := by
  refine stackMoveWritable key v rc ep call machine valid fp src x start row move position ?_ fits ?_
  · rw [bits]
    exact P256.Proofs.Program.stack_sub_writable8 (stackOfValid w valid) pages fits aligned
  · rw [bits]
    omega

/-- An eight-byte MOV to an aligned slot in the original callee stack. The
address equality is required at the exact raw tick of the decoded store. -/
theorem stackMove64 {h e ret state initial f g n m tick live offset} {w : Wrapper} {args : (operation w).1}
    (key : (operation w).2.image ≠ .aesGcm) (v : EntryView e.after initial)
    (rc : Reached installed h e.before) (ep : Endpoint installed h e.before state)
    (call : CryptoCall (operation w).2.image e ret) (machine : MachineReady initial)
    (valid : (operation w).2.valid initial args) (fp : Footprint v (operation w).2.image)
    (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)
    (x : ScalarStore) (start : AtPC (keyBodyTable w key) (w.writeFootprint ((operation w).2.image.output e.after)
      (stackPtr e.after).toNat (stackPtr e.after).toNat) (returnBoundary initial) v.watch initial (runnerRAM v) e.after tick x.pc live)
    (row : x.Registered (keyBodyTable w key)) (bits : x.bits = 64) {val} (move : x.op = .move val)
    (position : ∃ s, Advances (returnBoundary initial) tick initial s ∧ x.addr s = stackPtr initial - BitVec.ofNat 64 offset)
    (pages : (Prelude.Stack.region initial w.stackBudget).Avoids P256.Spec.Program.Routines.InPageTables)
    (fits : offset ≤ w.stackBudget) (aligned : offset % 8 = 0) (room : 8 ≤ offset := by first | decide | omega) :
    AtPC (keyBodyTable w key) (w.writeFootprint ((operation w).2.image.output e.after)
      (stackPtr e.after).toNat (stackPtr e.after).toNat) (returnBoundary initial) v.watch initial
      (runnerRAM v) e.after (tick+1) (x.pc + BitVec.ofNat 64 x.length) live := by
  apply stackMoveAtReached key v rc ep call machine valid fp src x start row bits move (offset := offset) _ pages fits aligned room
  intro r p k here
  obtain ⟨s,path,addr⟩ := position
  have eq := RunResult.outOfFuel.inj (Option.some.inj (here.rawAdvances.1.symm.trans path))
  rw [eq]
  exact addr

end ProvableZdr.Gate.CryptoBridge.RegisterEffect.AtPC
