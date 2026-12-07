import ProvableZdr.Gate.CryptoBridge.Walk.P256TableFacts
import ProvableZdr.Gate.CryptoBridge.Walk.LocatedLoad
import ProvableZdr.Gate.CryptoBridge.Walk.P256Sec1.NestedPush
import ProvableZdr.Gate.CryptoBridge.Walk.ScalarLoad

namespace ProvableZdr.Gate.CryptoBridge.P256Body.Sec1
open Proof Proof.Crypto Spec Spec.Gate X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs
attribute [local instance] bodyBindings

theorem inP256Table {F : ∀ {text : _}, BodyTable text → Prop} {w : Wrapper}
    {key : (operation w).2.image ≠ .aesGcm} (image : (operation w).2.image = .p256)
    (measured : F table) : F (keyBodyTable w key) := by
  exact forWrapper image F measured

theorem load {h e ret state initial f g n m tick live s} {w : Wrapper} {args : (operation w).1}
    (key : (operation w).2.image ≠ .aesGcm) (v : EntryView e.after initial) (rc : Reached installed h e.before)
    (ep : Endpoint installed h e.before state) (call : CryptoCall (operation w).2.image e ret)
    (machine : MachineReady initial) (valid : (operation w).2.valid initial args) (fp : Footprint v (operation w).2.image)
    (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)
    (x : ScalarLoad) (row : x.Registered (keyBodyTable w key)) (base : BodyAt w key v tick x.pc live)
    (path : Advances (returnBoundary initial) tick initial s) (read : MemReadable s (x.addr s) (x.bits/8))
    (watch : ∀ j < x.bits/8, v.watch (x.addr s + BitVec.ofNat 64 j)) :
    BodyAt w key v (tick+1) (x.pc+BitVec.ofNat 64 x.length) live := by
  apply RegisterEffect.AtPC.loadReachedOperand key v rc ep call machine valid fp src x row base
  intro r p k here
  cases Option.some.inj (here.rawAdvances.1.symm.trans path)
  exact ⟨read,watch⟩

end ProvableZdr.Gate.CryptoBridge.P256Body.Sec1
