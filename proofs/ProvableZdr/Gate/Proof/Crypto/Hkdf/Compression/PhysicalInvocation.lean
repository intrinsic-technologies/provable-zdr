import ProvableZdr.Gate.Proof.Crypto.Hkdf.Compression.PhysicalEntry
import ProvableZdr.Gate.Proof.Crypto.Hkdf.Compression.PhysicalSetup
import ProvableZdr.Gate.Proof.Crypto.Hkdf.Compression.PhysicalLoop
import ProvableZdr.Gate.Proof.Crypto.Hkdf.Compression.PhysicalOutput
import ProvableZdr.Gate.Proof.Crypto.Hkdf.Compression.PhysicalReturn

namespace ProvableZdr.Gate.Proof.Crypto.HkdfRows.Compression
open Prelude X86 X86.Machine X86.UserProcess X86Proofs CryptoBridge LinuxUser LinuxUserProofs
open Hkdf.Proofs.Common.SHA256 Hkdf.Proofs.Common.SHA256.Compression Hkdf.Spec Hkdf.Spec.Program
open Hkdf.Proofs.Common.Machine Spec Spec.Gate
attribute [local instance] bodyBindings

private abbrev frame (w : Wrapper) (e : Edge) := w.writeFootprint ((operation w).2.image.output e.after)
  (stackPtr e.after).toNat (stackPtr e.after).toNat

def nonemptySteps (blocks : Nat) := 23 + (Decoded.instructions.length+3)*blocks + 9 + 8

/-- Pair every instruction of a nonempty SHA invocation from entry through the
actual nested return, with the computed hash on the same raw successor. -/
theorem physicalInvocation {w h e ret state initial f g n m s tick iv bytes count depth live} {args : (operation w).1}
    (key : (operation w).2.image ≠ .aesGcm) (image : (operation w).2.image = .hkdf)
    (v : EntryView e.after initial) (dep : Reached installed h e.before) (ep : Endpoint installed h e.before state)
    (call : CryptoCall (operation w).2.image e ret) (machine : MachineReady initial)
    (valid : (operation w).2.valid initial args) (fp : Footprint v (operation w).2.image)
    (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)
    (pre : CompressionPre s (returnBoundary initial) iv bytes count) (pos : 0 < count)
    (path : Advances (returnBoundary initial) tick initial s) (sp : stackPtr s = stackPtr initial - BitVec.ofNat 64 (depth+8))
    (pages : (Stack.region initial w.stackBudget).Avoids P256.Spec.Program.Routines.InPageTables)
    (fits : depth+56 ≤ w.stackBudget) (aligned : (depth+8) % 8 = 0)
    (inside : ∀ a, (Stack.region s 336).Contains a → frame w e a)
    (hashInside : ∀ a, (Component.mem (s.regValue .rdi) 32).Covers a → frame w e a.toNat)
    (input : ∀ j < 64*count, v.watch (s.regValue .rsi + BitVec.ofNat 64 j))
    (base : RegisterEffect.AtPC (keyBodyTable w key) (frame w e) (returnBoundary initial) v.watch initial (runnerRAM v) e.after
      tick 0x200095c0 live) :
    ∃ t, Advances (returnBoundary initial) (nonemptySteps count) s t ∧
      CompressionResult s t (returnBoundary initial) iv bytes ∧
      StackPush.Located (keyBodyTable w key) (frame w e) (returnBoundary initial) v.watch initial (runnerRAM v) e.after
        (tick+nonemptySteps count) GuardOp.live (returnBoundary s).rip depth := by
  have saved := physicalEntry key image v dep ep call machine valid fp src pre pos path sp pages fits aligned base
  obtain ⟨rounds,setup,ip,st,ready⟩ := physicalSetup key image v dep ep call machine valid fp src pre pos path inside hashInside saved.paired
  obtain ⟨last,loop,exit,finalSt,paired⟩ := physicalLoop key image v dep ep call machine valid fp src pre inside input
    (Nat.zero_add count) ip st pos (path.trans setup) ready
  have size : bytes.size / 64 = count := by rw [pre.inputSize]; omega
  have loopSt : LoopState s last (compressBlocks iv bytes) count count := by simpa [compressBlocks,size] using finalSt
  obtain ⟨out,stores,frameO,restore,words,copied⟩ := physicalOutput key image v dep ep call machine valid fp src pre
    loopSt exit ((path.trans setup).trans loop) inside hashInside paired
  obtain ⟨t,back,res,mem,ended⟩ := physicalReturn key image v dep ep call machine valid fp src pre frameO sp fits
    (((path.trans setup).trans loop).trans stores) restore ⟨_,(setup.trans loop).trans stores⟩ copied
  refine ⟨t,((setup.trans loop).trans stores).trans back,⟨res,words.1,?_⟩,?_⟩
  · intro i hi
    rw [mem]
    exact words.2 i hi
  · simpa only [nonemptySteps,Nat.add_assoc] using ended

end ProvableZdr.Gate.Proof.Crypto.HkdfRows.Compression
