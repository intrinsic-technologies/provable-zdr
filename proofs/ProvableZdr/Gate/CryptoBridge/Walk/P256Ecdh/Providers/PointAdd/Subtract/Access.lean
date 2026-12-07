import ProvableZdr.Gate.CryptoBridge.Walk.P256At
import ProvableZdr.Gate.CryptoBridge.Walk.P256FieldSum
import P256.Proofs.Field.Add.Correct
import ProvableZdr.Gate.CryptoBridge.Walk.NestedRestores
import ProvableZdr.Gate.CryptoBridge.Walk.CarryRegister
import P256.Proofs.Program.ScalarFrame.Output

namespace ProvableZdr.Gate.CryptoBridge.P256Body.PointAdd
open Proof Proof.Crypto Spec Spec.Gate Prelude X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs
open P256.Proofs.Program P256.Proofs.Field
attribute [local instance] bodyBindings

/-- The subtraction keeps RSP at its scratch word and RDI at the four-limb result. -/
structure SubAddresses {w : Wrapper} (image : (operation w).2.image = .p256) {e : Edge} {initial}
    (v : EntryView e.after initial) (s : RamState) (tick : Nat) : Prop where
  values : ∀ {r p k}, KeyReach (keyBodyTable w (p256Key image)) (p256Owned w e) (returnBoundary initial)
    v.watch initial (runnerRAM v) e.after tick r p k →
    stackPtr r = stackPtr s - 24 ∧ r.regValue .rdi = s.regValue .rdi

theorem SubAddresses.next {w : Wrapper} {image : (operation w).2.image = .p256} {e : Edge} {initial s}
    {v : EntryView e.after initial} {f g n m tick pc target live after}
    (orig : SubAddresses image v s tick)
    (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)
    (first : P256At image v tick pc live) (last : P256At image v (tick+1) target after)
    (kept : ∃ row, table.lookup pc.toNat = some row ∧ ∀ k, Component.reg 4 ∉ (row.effect k).components ∧
      Component.reg 7 ∉ (row.effect k).components) : SubAddresses image v s (tick+1) := by
  obtain ⟨row, found, regs⟩ := forWrapper (key := p256Key image) image (fun b =>
    ∃ row, b.lookup pc.toNat = some row ∧ ∀ k, Component.reg 4 ∉ (row.effect k).components ∧
      Component.reg 7 ∉ (row.effect k).components) kept
  exact ⟨fun here => ⟨RegisterEffect.AtPC.keepRegister (reg := 4) src first last (fun h => (orig.values h).1)
    ⟨row, found, fun k => (regs k).1⟩ here, RegisterEffect.AtPC.keepRegister (reg := 7) src first last
    (fun h => (orig.values h).2) ⟨row, found, fun k => (regs k).2⟩ here⟩⟩

/-- Each field-output store uses the actual calculated address, from the nested
callee's RDI. Its editable bytes lie in the supplied output region. -/
theorem subOutputStore {w : Wrapper} (image : (operation w).2.image = .p256) {args : (operation w).1}
    {h e ret state initial f g n m enter tick s live}
    (v : EntryView e.after initial) (rc : Reached installed h e.before) (ep : Endpoint installed h e.before state)
    (call : CryptoCall (operation w).2.image e ret) (machine : MachineReady initial)
    (valid : (operation w).2.valid initial args) (fp : Footprint v (operation w).2.image)
    (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)
    (path : Advances (returnBoundary initial) enter initial s) (past : enter ≤ tick)
    (pre : BinaryFieldPre s (returnBoundary initial) 0x113f20 24) (orig : SubAddresses image v s tick)
    (inside : ∀ a, (registerRegion s .rdi 32).Contains a → p256Owned w e a)
    (x : ScalarStore) (row : x.Registered table) {srcReg} (move : x.op = .move (.reg srcReg))
    (wide : x.bits = 64) (offset : Nat) (fit : offset+8 ≤ 32)
    (addr : ∀ r : RamState, x.addr r = r.regValue .rdi + BitVec.ofNat 64 offset)
    (base : P256At image v tick x.pc live) : P256At image v (tick+1) (x.pc+BitVec.ofNat 64 x.length) live := by
  let key := p256Key image
  have row' := forWrapper (key := key) image (fun b => x.Registered b) row
  apply base.advance src
  intro r p k here i
  have loc : x.addr r = s.regValue .rdi + BitVec.ofNat 64 offset := (addr r).trans (by rw [(orig.values here).2])
  have word := (ScalarFrame.output_writable pre.toCalleePre (by decide) (here.backedSince path past)).add offset fit
  have covers (j : Nat) (hj : j < 8) :
      (registerRegion s .rdi 32).Contains (x.addr r + BitVec.ofNat 64 j).toNat := by
    rw [loc, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact memoryRegion_contains_add pre.outputBounded (Nat.le_refl _) (Nat.le_refl _) (show offset+j < 32 by omega)
  have wr : DataWritable r (x.addr r) (x.bits/8) := by
    rw [wide, loc]
    exact ⟨word.low,word.mem,word.tables⟩
  obtain ⟨_,_,_,_,cur⟩ := here.cursor src
  have ready := base.paired.2 here
  have rd : KeyReady (ScalarStore.Incoming x.op live) r p k :=
    ⟨ready.ram,ready.shadow,ready.kernel,fun f h => ready.flags f h.1,fun f h => ready.shadowFlags f h.1⟩
  obtain ⟨t,q,u,owned,after,held,_⟩ := ScalarStore.atDestination key v rc ep call machine valid fp src here row'
    (cur.fullCPU.rip.symm.trans (base.rip here)) rd (by simp [ScalarStore.FlagInputEq,move,ScalarStore.flagInput])
    (by simp [ScalarStore.FlagInputEq,move,ScalarStore.flagInput]) (by simp [move,ScalarStore.Live]) wr
    (fun a hit => by
      obtain ⟨j,hj,rfl⟩ := hit
      rw [wide] at hj
      exact inside _ (covers j hj)) i
  exact ⟨t,q,u,owned,after,held.rip⟩

end ProvableZdr.Gate.CryptoBridge.P256Body.PointAdd
