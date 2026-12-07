import ProvableZdr.Gate.CryptoBridge.Walk.NestedOperand
import ProvableZdr.Gate.CryptoBridge.Walk.P256Sec1.NestedLoad

namespace ProvableZdr.Gate.CryptoBridge.P256Body.Sec1
open Proof Proof.Crypto Spec Spec.Gate X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs
open Prelude P256.Proofs.Program
attribute [local instance] bodyBindings

structure InputAt (w : Wrapper) (key : (operation w).2.image ≠ .aesGcm) {e : Edge} {initial}
    (v : EntryView e.after initial) (tick : Nat) (pc : BitVec 64) (live : StatusFlag → Prop)
    (reg : BitVec 5) (pointer : BitVec 64) : Prop where
  base : BodyAt w key v tick pc live
  source : ∀ {r p k}, KeyReach (keyBodyTable w key) (outerFrame w e) (returnBoundary initial) v.watch
    initial (runnerRAM v) e.after tick r p k → r.GPR[gprIndex reg] = pointer

/-- Load an arbitrary-width limb within the watched callee input, preserving
the input pointer for the next load. Input bytes need no natural alignment. -/
theorem InputAt.load {h e ret state initial f g n m j first live s offset size reg} {w : Wrapper} {args : (operation w).1}
    (key : (operation w).2.image ≠ .aesGcm) (v : EntryView e.after initial) (rc : Reached installed h e.before)
    (ep : Endpoint installed h e.before state) (call : CryptoCall (operation w).2.image e ret)
    (machine : MachineReady initial) (valid : (operation w).2.valid initial args) (fp : Footprint v (operation w).2.image)
    (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)
    (x : ScalarLoad) (row : x.Registered (keyBodyTable w key))
    (start : InputAt w key v j x.pc live reg (s.regValue .rsi))
    (entered : Advances (returnBoundary initial) first initial s) (earlier : first ≤ j)
    (bounded : (registerRegion s .rsi size).Bounded) (allocated : (registerRegion s .rsi size).Allocated s.external)
    (covered : v.Covers (registerRegion s .rsi size)) (within : offset+x.bits/8 ≤ size)
    (address : ∀ r : RamState, x.addr r = BitVec.add (r.GPR[gprIndex reg]) (BitVec.ofNat 64 offset)) (other : x.dst ≠ reg) :
    InputAt w key v (j+1) (x.pc+BitVec.ofNat 64 x.length) live reg (s.regValue .rsi) := by
  have next : BodyAt w key v (j+1) (x.pc+BitVec.ofNat 64 x.length) live := by
    apply RegisterEffect.AtPC.loadReachedOperand key v rc ep call machine valid fp src x row start.base
    intro r p k here
    rw [address,start.source here]
    exact here.regionOperand entered earlier bounded allocated covered within
  obtain ⟨measured,found,link,_⟩ := row.row
  refine ⟨next,RegisterEffect.AtPC.keepRegister src start.base next start.source ⟨measured,found,?_⟩⟩
  intro k
  rw [link.kernelEffect]
  simp [ScalarLoad.effect,Effect.components,Ne.symm other]

end ProvableZdr.Gate.CryptoBridge.P256Body.Sec1
