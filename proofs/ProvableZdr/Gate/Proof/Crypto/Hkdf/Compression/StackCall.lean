import ProvableZdr.Gate.Proof.Crypto.Hkdf.Compression.PhysicalInvocation
import ProvableZdr.Gate.Proof.Crypto.Hkdf.KeyEntry

namespace ProvableZdr.Gate.Proof.Crypto.HkdfRows.Compression
open Prelude X86 X86.Machine X86.UserProcess X86Proofs CryptoBridge LinuxUser LinuxUserProofs
open Hkdf.Proofs Hkdf.Spec.Program Common.Machine Common.SHA256 Spec Spec.Gate
attribute [local instance] bodyBindings

private abbrev footprint (w : Wrapper) (e : Edge) := w.writeFootprint ((operation w).2.image.output e.after)
  (stackPtr e.after).toNat (stackPtr e.after).toNat

/-- A direct SHA call for a single 64-byte block in wrapper-owned stack space.
The postcondition and the physical return describe the same callee execution. -/
theorem stackCall {w h e ret state initial f g n m tick s c hash bytes pc back depth hashOff inputOff live}
    {args : (operation w).1} (key : (operation w).2.image ≠ .aesGcm) (image : (operation w).2.image = .hkdf)
    (v : EntryView e.after initial) (dep : Reached installed h e.before) (ep : Endpoint installed h e.before state)
    (call : CryptoCall (operation w).2.image e ret) (machine : MachineReady initial)
    (valid : (operation w).2.valid initial args) (fp : Footprint v (operation w).2.image)
    (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)
    (path : Advances (returnBoundary initial) tick initial s) (one : Advances (returnBoundary initial) 1 s c)
    (write : MemWritable s (pushAddr s) 8) (push : pushAddr s = stackPtr initial-BitVec.ofNat 64 (depth+8))
    (sp : stackPtr c = stackPtr initial-BitVec.ofNat 64 (depth+8))
    (dst : c.regValue .rdi = stackPtr initial-BitVec.ofNat 64 hashOff)
    (input : c.regValue .rsi = stackPtr initial-BitVec.ofNat 64 inputOff)
    (room : depth+344 ≤ w.stackBudget) (aligned : (depth+8)%8=0)
    (hashFit : hashOff ≤ w.stackBudget) (hashTop : 32 ≤ hashOff)
    (inputFit : inputOff ≤ w.stackBudget) (inputTop : 64 ≤ inputOff+8)
    (pages : (Stack.region initial w.stackBudget).Avoids P256.Spec.Program.Routines.InPageTables)
    (pre : CompressionPre c (returnBoundary initial) hash bytes 1)
    (row : StackPush.Registered (keyBodyTable w key) pc 0x200095c0 (.imm back))
    (base : RegisterEffect.AtPC (keyBodyTable w key) (footprint w e) (returnBoundary initial) v.watch initial
      (runnerRAM v) e.after tick pc live) :
    ∃ t, Advances (returnBoundary initial) (1+nonemptySteps 1) s t ∧ CompressionResult c t (returnBoundary initial) hash bytes ∧
      StackPush.Located (keyBodyTable w key) (footprint w e) (returnBoundary initial) v.watch initial (runnerRAM v)
        e.after (tick+(1+nonemptySteps 1)) GuardOp.live (returnBoundary c).rip depth := by
  have stk := stackOfValid w valid
  have atSha : RegisterEffect.AtPC (keyBodyTable w key) (footprint w e) (returnBoundary initial) v.watch initial
      (runnerRAM v) e.after (tick+1) 0x200095c0 live := by
    apply RegisterEffect.AtPC.advance src base
    intro r p k here i
    cases Option.some.inj (here.rawAdvances.1.symm.trans path)
    obtain ⟨_,_,_,_,cur⟩ := here.cursor src
    obtain ⟨t,q,u,owned,rd,held,_⟩ := StackPush.reached key v dep ep call machine valid fp src here row
      (cur.fullCPU.rip.symm.trans (base.rip here)) (base.paired.2 here) ⟨write.low,write.mem,write.tables⟩
      (fun _ h => stackBytesInsideEntry w v stk (offset := depth+8) (bytes := 8) (by omega) (by omega) (push ▸ h)) i
    exact ⟨t,q,u,owned,rd,held.rip⟩
  have hkcall : CryptoCall .hkdf e ret := image ▸ call
  obtain ⟨t,steps,result,returned⟩ := physicalInvocation key image v dep ep call machine valid fp src (depth := depth) pre
    (by decide) (path.trans one) sp pages (by omega) aligned
    (fun _ hit => .inr (.inl (stackInside v hkcall stk (depth := depth+8) (by omega) sp hit)))
    (fun _ hit => stackBytesInsideEntry w v stk hashFit hashTop (dst ▸ hit)) (by
      intro j hj
      apply ScalarStore.watchFootprint fp src (keyResidentAtCall w v dep ep call fp)
      · have bound := pre.inputBounded
        change (c.regValue .rsi).toNat + 64 < 2^32 at bound
        rw [BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : j < 2^64),Nat.mod_eq_of_lt (by omega)]
        omega
      · rw [input]
        exact stackBytesInside w v call stk inputFit inputTop ⟨j,hj,rfl⟩) atSha
  refine ⟨t,one.trans steps,result,?_⟩
  rw [← Nat.add_assoc]
  exact returned

end ProvableZdr.Gate.Proof.Crypto.HkdfRows.Compression
