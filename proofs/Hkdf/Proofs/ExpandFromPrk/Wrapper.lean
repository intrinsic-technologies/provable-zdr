import Hkdf.Contracts
import Hkdf.Proofs.ExpandFromPrk.ArrayPre
import Hkdf.Proofs.ExpandFromPrk.Assemble
import Hkdf.Proofs.ExpandFromPrk.EnterBody
import Hkdf.Proofs.ExpandFromPrk.ReturnFromBody
import Hkdf.Proofs.ExpandFromPrk.RejectShort

set_option autoImplicit false
namespace Hkdf.Proofs.ExpandFromPrk
open Hkdf.Spec Hkdf.Spec.Program Hkdf.Proofs.Program Hkdf.Proofs.Common Hkdf.Proofs.Common.Machine
open Prelude X86 X86.Machine X86.UserProcess X86Proofs

theorem accepts_of_callees [bindings : Bindings] {initial : RamState} {prk : ByteArray}
    {info : Array Input} {length : Nat}
    (env : MachineRamUnitStrideDecodable bindings initial) (supported : SupportedIntegerMachineState bindings.processor initial)
    (call : ValidExpandCall Extracted.hkdfSha256ExpandAddress hkdfSha256ExpandMinStackBytes initial prk info length)
    (enough : 32 ≤ prk.size)
    (normalize : ∀ {c : RamState}, Key.Context c (returnBoundary initial) prk →
      ∃ u, CalleeResult c u (returnBoundary initial) 64 720 ∧
        (registerRegion c .rdi 64).HasBytes u.external (HMAC.keyBlock prk))
    (compress : ∀ {c : RamState} {block : ByteArray},
      SHA256.CompressionPre c (returnBoundary initial) SHA256.initialHash block 1 →
      ∃ t, SHA256.CompressionResult c t (returnBoundary initial) SHA256.initialHash block)
    (expand : ∀ {c : RamState}, NewExpand.ArrayPre c (returnBoundary initial) prk info length →
      ∃ d, NewExpand.ExpandResult c d (returnBoundary initial) prk (concatenation info) length) :
    CallResult initial prk info length := by
  have machine := SupportedMachine.of_root bindings initial supported env
  have outside : ¬ InProgram (returnBoundary initial).rip := by
    obtain ⟨address, word, _, notProgram⟩ := call.returnAddress
    have eq := Memory.memLoad_of_loadBytes64 word.2
    change memLoad initial.external (BitVec.ofNat 64 (stackPtr initial).toNat) 64 = address at eq
    change ¬ InProgram (memLoad initial.external (stackPtr initial) 64)
    simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq] at eq
    rwa [eq]
  have avoid := (call.stackSeparation.2 _ (Vector.mem_singleton_self _)).2
  obtain ⟨s,runS,argsS,spS,pcS,digests⟩ := prepareDigests env machine call enough outside
    normalize compress
  obtain ⟨u,runU,argsU,spU,pcU,hmac⟩ :=
    assembleHmac call.stack avoid outside env.stringStride runS argsS spS pcS digests
  obtain ⟨c,core⟩ := enterBody call.stack avoid outside runU argsU spU pcU hmac
  obtain ⟨d,result⟩ := expand (bodyArrayPre call enough env.stringStride outside core)
  exact returnFromBody env supported call enough outside core.toBodyEntry result
end Hkdf.Proofs.ExpandFromPrk
