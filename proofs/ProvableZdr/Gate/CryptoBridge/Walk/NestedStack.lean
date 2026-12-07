import ProvableZdr.Gate.CryptoBridge.Walk.NestedSaves
import ProvableZdr.Gate.CryptoBridge.Walk.LocatedLoad
import ProvableZdr.Gate.CryptoBridge.Walk.ScalarDestination

namespace ProvableZdr.Gate.CryptoBridge
open Proof Proof.Crypto Spec Spec.Gate Prelude X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs
open P256.Proofs.Program
attribute [local instance] bodyBindings

private abbrev owned (w : Wrapper) (e : Edge) :=
  w.writeFootprint ((operation w).2.image.output e.after) (stackPtr e.after).toNat (stackPtr e.after).toNat

/-- A nested frame at least one return word below entry can include its own
return slot while staying strictly below the wrapper's return slot. -/
theorem nestedStackInsideEntry {e : Edge} {initial depth reserve} {im : CryptoImage} {callee : RamState}
    (w : Wrapper) (v : EntryView e.after initial) (stack : Stack.Valid initial w.stackBudget)
    (sp : stackPtr callee = stackPtr initial - BitVec.ofNat 64 depth)
    (fits : depth + reserve ≤ w.stackBudget) (below : 8 ≤ depth)
    {a} (mem : (Stack.region callee reserve).Contains a) :
    w.writeFootprint (im.output e.after) (stackPtr e.after).toNat (stackPtr e.after).toNat a := by
  have bounds := stack_bounds stack
  have actual : stackPtr initial = stackPtr e.after := v.registers .rsp
  have addr := stack_sub_toNat stack (show depth ≤ w.stackBudget by omega)
  rcases mem with ⟨lo, hi⟩
  change (stackPtr callee).toNat - reserve ≤ a at lo
  rw [stack_region_end, sp, addr] at hi
  rw [sp, addr] at lo
  refine Or.inr (Or.inl ?_)
  change (stackPtr e.after).toNat - w.stackBudget ≤ a ∧ a < (stackPtr e.after).toNat
  rw [← actual]
  omega

/-- The caller watches every byte of a contained callee stack slot; its raw
allocation persists from the callee entry to the current tick. -/
theorem calleeSlotOperand {text} {body : BodyTable text} {inside : Nat → Prop}
    {origin initial im f g n m before tick callee r p k reserve offset size}
    (v : EntryView origin initial) (fp : Footprint v im)
    (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) origin)
    (resident : AesGcm.ResidentFootprint (LinuxUserProofs.Memory.space origin.external) inside)
    (here : KeyReach body inside (returnBoundary initial) v.watch initial (runnerRAM v) origin tick r p k)
    (path : Advances (returnBoundary initial) before initial callee) (past : before ≤ tick)
    (stack : Stack.Valid callee reserve) (contained : ∀ a, (Stack.region callee reserve).Contains a → inside a)
    (fits : offset ≤ reserve) (extent : size ≤ offset+8) :
    MemReadable r (stackPtr callee - BitVec.ofNat 64 offset) size ∧
      ∀ j < size, v.watch (stackPtr callee - BitVec.ofNat 64 offset + BitVec.ofNat 64 j) := by
  have readable := readable_of_grow (stack_sub_readable stack fits extent) (here.backedSince path past)
  refine ⟨readable,?_⟩
  intro j short
  have mem := stack_buffer_contains stack fits extent
    (memoryRegion_contains_add (stack_buffer_bounded stack fits extent) (Nat.le_refl _) (Nat.le_refl _) short)
  apply ScalarStore.watchFootprint fp src resident _ _ (contained _ mem)
  obtain ⟨_,upper⟩ := mem
  rw [stack_region_end] at upper
  have bounds := stack_bounds stack
  omega

section
variable {h e ret state initial f g n m} {w : Wrapper} {args : (operation w).1}
variable (key : (operation w).2.image ≠ .aesGcm) (v : EntryView e.after initial)
  (rc : Reached installed h e.before) (ep : Endpoint installed h e.before state)
  (call : CryptoCall (operation w).2.image e ret) (machine : MachineReady initial)
  (valid : (operation w).2.valid initial args) (fp : Footprint v (operation w).2.image)
  (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)
variable {before callee reserve tick live offset}
  (path : Advances (returnBoundary initial) before initial callee) (past : before ≤ tick)
  (stack : Stack.Valid callee reserve) (contained : ∀ a, (Stack.region callee reserve).Contains a → owned w e a)

include key v rc ep call machine valid fp src path past stack contained in
theorem RegisterEffect.AtPC.storeCalleeSlot (x : ScalarStore) (row : x.Registered (keyBodyTable w key))
    {value} (move : x.op = .move value)
    (start : RegisterEffect.AtPC (keyBodyTable w key) (owned w e) (returnBoundary initial) v.watch initial
      (runnerRAM v) e.after tick x.pc live)
    (position : ∀ {r p k}, KeyReach (keyBodyTable w key) (owned w e) (returnBoundary initial) v.watch initial
      (runnerRAM v) e.after tick r p k → x.addr r = stackPtr callee - BitVec.ofNat 64 offset)
    (avoids : (Stack.region callee reserve).Avoids (fun a => P256.Spec.Program.Routines.InProgram a ∨ P256.Spec.Program.Routines.InPageTables a))
    (fits : offset ≤ reserve) (extent : x.bits/8 ≤ offset+8) (positive : 0 < x.bits/8) :
    RegisterEffect.AtPC (keyBodyTable w key) (owned w e) (returnBoundary initial) v.watch initial
      (runnerRAM v) e.after (tick+1) (x.pc+BitVec.ofNat 64 x.length) live := by
  apply start.advance src
  intro r p k here i
  have addr := position here
  have wr := stack_buffer_writable stack avoids (here.backedSince path past) fits extent positive
  have data : DataWritable r (x.addr r) (x.bits/8) := addr ▸ ⟨wr.low,wr.mem,wr.tables⟩
  obtain ⟨_,_,_,_,cur⟩ := here.cursor src
  have ready := start.paired.2 here
  have rd : KeyReady (ScalarStore.Incoming x.op live) r p k :=
    ⟨ready.ram,ready.shadow,ready.kernel,fun f h => ready.flags f h.1,fun f h => ready.shadowFlags f h.1⟩
  obtain ⟨t,q,u,owned,after,held,_⟩ := ScalarStore.atDestination key v rc ep call machine valid fp src here row
    (cur.fullCPU.rip.symm.trans (start.rip here)) rd (by simp [ScalarStore.FlagInputEq,move,ScalarStore.flagInput])
    (by simp [ScalarStore.FlagInputEq,move,ScalarStore.flagInput]) (by simp [move,ScalarStore.Live]) data
    (fun a hit => by
      obtain ⟨j,short,rfl⟩ := hit
      rw [addr]
      exact contained _ (stack_buffer_contains stack fits extent
        (memoryRegion_contains_add (stack_buffer_bounded stack fits extent) (Nat.le_refl _) (Nat.le_refl _) short))) i
  exact ⟨t,q,u,owned,after,held.rip⟩

include key v rc ep call machine valid fp src path past stack contained in
theorem RegisterEffect.AtPC.loadCalleeSlot (x : ScalarLoad) (row : x.Registered (keyBodyTable w key))
    (start : RegisterEffect.AtPC (keyBodyTable w key) (owned w e) (returnBoundary initial) v.watch initial
      (runnerRAM v) e.after tick x.pc live)
    (position : ∀ {r p k}, KeyReach (keyBodyTable w key) (owned w e) (returnBoundary initial) v.watch initial
      (runnerRAM v) e.after tick r p k → x.addr r = stackPtr callee - BitVec.ofNat 64 offset)
    (fits : offset ≤ reserve) (extent : x.bits/8 ≤ offset+8) :
    RegisterEffect.AtPC (keyBodyTable w key) (owned w e) (returnBoundary initial) v.watch initial
      (runnerRAM v) e.after (tick+1) (x.pc+BitVec.ofNat 64 x.length) live := by
  apply RegisterEffect.AtPC.loadReachedOperand key v rc ep call machine valid fp src x row start
  intro r p k here
  rw [position here]
  exact calleeSlotOperand v fp src (keyResidentAtEntry w v rc ep call fp) here path past stack contained fits extent

end
end ProvableZdr.Gate.CryptoBridge
