import Hkdf.Proofs.NewExpand.Expand.Positive.Iteration
import ProvableZdr.Gate.Proof.Crypto.Hkdf.ExpandAssembly
import ProvableZdr.Gate.Proof.Crypto.Hkdf.ExpandBodyDispatch
import ProvableZdr.Gate.Proof.Crypto.Hkdf.ExpandLoopSetup
import ProvableZdr.Gate.Proof.Crypto.Hkdf.ExpandRoundInput
import ProvableZdr.Gate.Proof.Crypto.Hkdf.ExpandFinalize
import ProvableZdr.Gate.Proof.Crypto.Hkdf.ExpandOutput
import ProvableZdr.Gate.Proof.Crypto.Hkdf.ExpandBodyReturn

namespace ProvableZdr.Gate.Proof.Crypto.HkdfRows.Expand
open Prelude X86 X86.Machine X86.UserProcess X86Proofs CryptoBridge
open Hkdf.Proofs Hkdf.Spec Hkdf.Spec.Program Common Common.Machine NewExpand NewExpand.Expand Spec Spec.Gate
attribute [local instance] bodyBindings

/-- The gate's three output sizes consume exactly one SHA-256 expansion round. -/
theorem bodyRows : BodyRows := by
  intro args h e ret state initial v facts entry core p inputs valid pre atEntry
  have sizes : args.length ∈ [12,16,32] := facts.observed.2.2.2.2.2.2
  simp only [List.mem_cons,List.not_mem_nil,or_false] at sizes
  have pos : 0 < args.length := by omega
  have small : args.length ≤ 32 := by omega
  have bound : args.length ≤ 8160 := by omega
  obtain ⟨a,entered,guard⟩ := dispatch v facts atEntry core.rsp pre.toBodyPre.entryPre
  obtain ⟨s,atS,head⟩ := loopSetup (info := concatenation inputs) v facts entered core.rsp pre.toBodyPre guard pos bound
  obtain ⟨_,u,start,atU⟩ := digestEntry v facts core p valid pre head pos small atS
  obtain ⟨d,result,_,atD⟩ := finalize v facts atU core.rsp pre.toBodyPre start.saved pos bound start.pc start.hmac
  obtain ⟨t,last,j,atT⟩ := Hkdf.Proofs.NewExpand.Expand.finishDigestWith
    (outputReplay v facts core pos small) ⟨_,atD⟩ pre.toBodyPre head pos bound
    start.saved result start.slots start.memcpy start.counter start.remaining (by simpa using start.destination)
    start.size start.frame
  have stop : t.RIP = 0x2000f290 := by
    simpa only [Nat.reduceMul,if_neg (Nat.not_lt.mpr small)] using last.pc
  obtain ⟨resultState,paired,done⟩ := finishBody v facts core pre.toBodyPre.entryPre last.toSavedFrame stop (by
    intro _
    let info := concatenation inputs
    have rounds : (args.length+32-1)/32 = 1 := by omega
    refine ⟨(blocks .sha256 args.prk info 1).1.extract 0 args.length,?_,?_⟩
    · simpa only [rounds] using expandFromPrk_sha256_blocks (info := info) pre.keySize bound
    · simpa only [Nat.reduceMul,Nat.min_eq_right small] using last.output) atT
  exact ⟨_,resultState,paired,done⟩

end ProvableZdr.Gate.Proof.Crypto.HkdfRows.Expand
