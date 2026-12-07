import ProvableZdr.Gate.CryptoBridge.AesGcm.ProtectedWrites
import ProvableZdr.Gate.CryptoBridge.Footprint
import AesGcm.Proofs.Machine.Core.Encrypt
import AesGcm.Proofs.Machine.Core.Decrypt
import AesGcm.Proofs.Machine.Runtime.Root.Program

namespace ProvableZdr.Gate.CryptoBridge.AesGcm
open X86 X86.Machine X86.UserProcess _root_.X86Proofs _root_.AesGcm.CFG
open _root_.AesGcm.CFG.CFG _root_.AesGcm.CFG.Lift _root_.AesGcm.CFG.Refine
open _root_.AesGcm.Proofs.Machine _root_.AesGcm.Proofs.Machine.LIR _root_.AesGcm.Spec.Program
open _root_.AesGcm.Proofs.Machine.Runtime

theorem protect_atoms {code a args mem atoms}
    (before : Atom.All code args mem atoms)
    (apart : ∀ b n, Atom.writable b n ∈ atoms → ∀ i < n, a ≠ b + BitVec.ofNat 64 i) :
    Atom.All (protect code a) args mem atoms := by
  induction atoms with
  | nil => trivial
  | cons hd tl ih =>
    refine ⟨?_, ih before.2 (fun b n h => apart b n (.tail _ h))⟩
    cases hd <;> first | exact before.1 | exact writable_protect before.1 (apart _ _ (.head _))

end ProvableZdr.Gate.CryptoBridge.AesGcm
