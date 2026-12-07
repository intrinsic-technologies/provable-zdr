import ProvableZdr.Gate.Proof.Crypto.Hkdf.CopyZero
import ProvableZdr.Gate.CryptoBridge.Walk.CopyRepeat

namespace ProvableZdr.Gate.Proof.Crypto.HkdfRows
open Prelude X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.Lift CryptoBridge LinuxUser LinuxUserProofs LinuxUserProofs.Bridge
open Hkdf.Proofs Hkdf.Spec.Program Spec Spec.Gate
open CryptoBridge.P256Body (CopySite)
attribute [local instance] bodyBindings

private abbrev frame (w : Wrapper) (e : Edge) := w.writeFootprint ((operation w).2.image.output e.after)
  (stackPtr e.after).toNat (stackPtr e.after).toNat

private theorem nextInProgram (site : CopySite) : InProgram (copyPC site + BitVec.ofNat 64 site.length) := by
  cases site with
  | headBytes => exact Common.Memory.memcpy_inProgram 25 (by decide)
  | words => exact Common.Memory.memcpy_inProgram 38 (by decide)
  | tailBytes => exact Common.Memory.memcpy_inProgram 46 (by decide)

theorem copyPhasePrefix {w h e ret state initial f g n m tick start count live} {args : (operation w).1}
    (key : (operation w).2.image ≠ .aesGcm) (v : EntryView e.after initial)
    (dep : Reached installed h e.before) (ep : Endpoint installed h e.before state)
    (call : CryptoCall (operation w).2.image e ret) (machine : MachineReady initial)
    (valid : (operation w).2.valid initial args) (fp : Footprint v (operation w).2.image)
    (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)
    (site : CopySite) (reg : CopyRepeatRow (keyBodyTable w key) site)
    (base : RegisterEffect.AtPC (keyBodyTable w key) (frame w e) (returnBoundary initial) v.watch initial (runnerRAM v)
      e.after tick (copyPC site) live)
    (path : Advances (returnBoundary initial) tick initial start) (pc : start.RIP = copyPC site)
    (cnt : rcx.read start = BitVec.ofNat 64 count) (loop : 0 < count → site.loop start count)
    (outside : ¬ InProgram (returnBoundary initial).rip)
    (source : ∀ j < site.width*count, v.watch (rsi.read start + BitVec.ofNat 64 j))
    (dest : ∀ j < site.width*count, frame w e (rdi.read start + BitVec.ofNat 64 j).toNat) :
    RegisterEffect.AtPC (keyBodyTable w key) (frame w e) (returnBoundary initial) v.watch initial (runnerRAM v)
      e.after (tick+max count 1) (copyPC site + BitVec.ofNat 64 site.length) live :=
  CopyRepeat.copyPhasePrefix key v dep ep call machine valid fp src site ⟨reg.row⟩ base path pc cnt loop
    (fun eq => outside (eq ▸ copyInProgram site)) (fun eq => outside (eq ▸ nextInProgram site)) source dest

end ProvableZdr.Gate.Proof.Crypto.HkdfRows
