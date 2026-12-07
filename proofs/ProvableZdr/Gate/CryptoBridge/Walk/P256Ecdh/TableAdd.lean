import ProvableZdr.Gate.CryptoBridge.Walk.P256Ecdh.Providers.PointAdd
import P256.Proofs.Ecdh.Table.Support
import ProvableZdr.Gate.CryptoBridge.Walk.P256Ecdh.StackMoves
import ProvableZdr.Gate.CryptoBridge.Walk.P256Ecdh.DhPush

namespace ProvableZdr.Gate.CryptoBridge.P256Body
open Proof Proof.Crypto Prelude Spec Spec.Gate X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs
open P256.Spec P256.Spec.Program P256.Spec.Program.Routines P256.Proofs P256.Proofs.Program
open P256.Proofs.Projective.Multiply.Machine.Loop
attribute [local instance] bodyBindings

/-- Invoke the shared point-add routine for an ECDH table entry. The raw result
and the physical continuation use the same callee return state and tick. -/
theorem ecdh_table_add {h e ret outer initial args f g n m before tick s t live left right dstOff srcOff}
    (provider : EcdhPointAddRows)
    (v : EntryView e.after initial) (rc : Reached installed h e.before)
    (ep : Endpoint installed h e.before outer) (call : CryptoCall .p256 e ret)
    (machine : MachineReady initial) (valid : ecdhOp.valid initial args) (fp : Footprint v .p256)
    (cursor : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)
    (site : CallSite 0x1051f0)
    (registered : StackPush.Registered table (Extracted.textAddress + BitVec.ofNat 64 site.offset)
      0x1051f0 (.imm site.returnRip))
    (base : EcdhAt v tick (Extracted.textAddress + BitVec.ofNat 64 site.offset) live)
    (path : Advances (returnBoundary initial) tick initial t)
    (enter : Advances (returnBoundary initial) before initial s) (past : before ≤ tick)
    (pre : Ecdh.Pre s (returnBoundary initial)) (st : Ecdh.Frame s t)
    (start : stackPtr s = stackPtr initial-512) (rip : t.RIP = Extracted.textAddress + BitVec.ofNat 64 site.offset)
    (dstBound : dstOff ≤ 2056) (dstSaved : 144 ≤ dstOff) (srcBound : srcOff ≤ 2056) (srcLen : 96 ≤ srcOff+8)
    (apart : dstOff+96 ≤ srcOff ∨ srcOff+96 ≤ dstOff)
    (dst : t.regValue .rdi = stackPtr s-BitVec.ofNat 64 dstOff)
    (src : t.regValue .rsi = stackPtr s-BitVec.ofNat 64 srcOff)
    (lhs : ProjectiveAt t (stackPtr s-BitVec.ofNat 64 dstOff) left)
    (rhs : ProjectiveAt t (stackPtr s-BitVec.ofNat 64 srcOff) right) :
    ∃ n u, Advances (returnBoundary initial) (1+n) t u ∧
      Ecdh.Table.PointCallResult s t u (returnBoundary initial) site.returnRip dstOff (left.add right) ∧
      EcdhAt v (tick+1+n) site.returnRip (fun _ => False) := by
  obtain ⟨a,one,ready,eff,cp,stackA,dstA,srcA,leftAt,rightAt⟩ :=
    Ecdh.Table.enter_add_call pre.toCalleePre st site rip dstBound dstSaved srcBound srcLen apart dst src lhs rhs
  have entered := ecdh_dh_push v rc ep call machine valid fp cursor enter past pre start path st registered base
  have stack : stackPtr a = stackPtr initial-2576 := by rw [stackA,start,BitVec.sub_sub]; rfl
  have out : a.regValue .rdi = stackPtr initial-BitVec.ofNat 64 (512+dstOff) := by
    rw [dstA,start,BitVec.sub_sub,BitVec.ofNat_add]; rfl
  have input : a.regValue .rsi = stackPtr initial-BitVec.ofNat 64 (512+srcOff) := by
    rw [srcA,start,BitVec.sub_sub,BitVec.ofNat_add]; rfl
  have dest := ecdh_nested_dest v call valid (bytes := 96) (reserve := 920) out stack
    (by decide) (by omega) (by omega)
  have readDst := ecdh_nested_reads v rc ep call valid fp cursor (bytes := 96) out (by omega) (by omega)
  have readSrc := ecdh_nested_reads v rc ep call valid fp cursor (bytes := 96) input (by omega) (by omega)
  obtain ⟨n,u,run,result,point,after⟩ := provider left right .ecdh rfl args v rc ep call machine valid fp
    cursor (path.trans one) (nestedEntry entered) ⟨cp,leftAt,rightAt⟩ (by
      intro region member
      simp only [List.mem_cons,List.not_mem_nil,or_false] at member
      rcases member with rfl | rfl
      · exact readDst
      · exact readSrc) dest
  have retA : (returnBoundary a).rip = site.returnRip := (callEffect_stack eff).1
  rw [retA] at after
  exact ⟨n,u,one.trans run,Projective.Multiply.Machine.Basepoint.TableSteps.finish_call
    pre.toCalleePre st one ready eff dstA dstBound dstSaved (by decide) result point,after⟩

end ProvableZdr.Gate.CryptoBridge.P256Body
