import ProvableZdr.Gate.CryptoBridge.Walk.P256Ecdh.Providers.Radix
import P256.Proofs.Ecdh.Prepare.Returned
import ProvableZdr.Gate.CryptoBridge.Walk.P256Ecdh.DhPush
import ProvableZdr.Gate.CryptoBridge.Walk.P256Ecdh.MemoryCalls
import ProvableZdr.Gate.CryptoBridge.Walk.P256Ecdh.Memcpy

namespace ProvableZdr.Gate.CryptoBridge.P256Body
open Proof Proof.Crypto Prelude Spec Spec.Gate X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs
open P256.Spec P256.Spec.Program P256.Spec.Program.Routines P256.Proofs P256.Proofs.Program
open P256.Proofs.Projective.Multiply
attribute [local instance] bodyBindings

section
variable {h e ret outer initial args f g n m}
variable (v : EntryView e.after initial) (rc : Reached installed h e.before) (ep : Endpoint installed h e.before outer)
  (call : CryptoCall .p256 e ret) (machine : MachineReady initial) (valid : ecdhOp.valid initial args)
  (fp : Footprint v .p256) (cursor : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)

include v rc ep call machine valid fp cursor in
/-- Convert the original 32-byte scalar to the 65 signed digits used by the shared loop. -/
theorem ecdh_radix_call {before tick s t d live} (provider : EcdhRadixRows)
    (base : EcdhAt v tick 0x1002ff live) (path : Advances (returnBoundary initial) tick initial t)
    (enter : Advances (returnBoundary initial) before initial s) (past : before ≤ tick)
    (pre : Ecdh.Pre s (returnBoundary initial)) (start : stackPtr s = stackPtr initial-512)
    (input : s.regValue .rsi = stackPtr initial-160) (frame : Ecdh.Frame s t) (rip : t.RIP = 0x1002ff)
    (src : t.regValue .rsi = s.regValue .rsi) (dst : t.regValue .rdi = stackPtr s-1976)
    (value : SecretKeyFromBytes.Scalar.Nat256At t (s.regValue .rsi) d) :
    ∃ k u, Advances (returnBoundary initial) (1+k) t u ∧ Ecdh.Prepare.RadixReturned s t u d ∧
      EcdhAt v (tick+1+k) 0x100304 (fun _ => False) := by
  obtain ⟨a,one,_,effect,frameA,sp,srcA,dstA,cp,scalar⟩ := Ecdh.Prepare.radix_entry pre.toCalleePre frame rip src dst value
  have entered := ecdh_dh_push v rc ep call machine valid fp cursor enter past pre start path frame
    (value := .imm 0x100304) (StackPush.register rfl rfl rfl) base (target := 0x10b720)
  have out : a.regValue .rdi = stackPtr initial-2488 := by rw [dstA,start,BitVec.sub_sub]; rfl
  have stack : stackPtr a = stackPtr initial-2576 := by rw [sp,start,BitVec.sub_sub]; rfl
  have read := ecdh_nested_reads v rc ep call valid fp cursor (offset := 160) (bytes := 32) (srcA.trans input) (by decide) (by decide)
  have inside := ecdh_nested_dest v call valid (offset := 2488) (depth := 2576) (bytes := 65) (reserve := 136)
    out stack (by decide) (by decide) (by decide)
  obtain ⟨k,u,run,result,digits,after⟩ := provider d .ecdh rfl args v rc ep call machine valid fp cursor
    (path.trans one) (nestedEntry entered) ⟨cp,scalar⟩ (by simpa using read) inside
  have retA : (returnBoundary a).rip = 0x100304 := (callEffect_stack effect).1
  exact ⟨k,u,one.trans run,Ecdh.Prepare.radix_returned pre.toCalleePre frame effect frameA dstA result digits,retA ▸ after⟩

include v rc ep call machine valid fp cursor in
/-- Copy the eight 96-byte entries to the multiplication input at RSP + 248. -/
theorem ecdh_table_memcpy {tick s t live} (base : EcdhAt v tick 0x10031c live)
    (path : Advances (returnBoundary initial) tick initial t) (pre : Ecdh.Pre s (returnBoundary initial))
    (start : stackPtr s = stackPtr initial-512) (frame : Ecdh.Frame s t) (rip : t.RIP = 0x10031c)
    (src : t.regValue .rsi = stackPtr s-1040) (dst : t.regValue .rdi = stackPtr s-1808) (count : t.regValue .rdx = 768) :
    ∃ k u, Advances (returnBoundary initial) (1+k) t u ∧ Ecdh.Prepare.CopyReturned s t u ∧
      EcdhAt v (tick+1+k) 0x100322 (fun _ => False) := by
  obtain ⟨a,one,_,effect,frameA,sp,srcA,dstA,cp,len⟩ := Ecdh.Prepare.copy_entry pre.toCalleePre frame rip src dst count
  have depth : stackPtr t = stackPtr initial-2568 := by rw [frame.rsp,start,BitVec.sub_sub]; rfl
  have stack : stackPtr a = stackPtr initial-2576 := by rw [sp,start,BitVec.sub_sub]; rfl
  have input : a.regValue .rsi = stackPtr initial-1552 := by rw [srcA,start,BitVec.sub_sub]; rfl
  have output : a.regValue .rdi = stackPtr initial-2320 := by rw [dstA,start,BitVec.sub_sub]; rfl
  have entered := ecdh_indirect_call v rc ep call machine valid fp cursor ⟨0x10031c,0x1041d6,0x11c930⟩ (by decide)
    (ecdh_locate v base path rip (depth := 2568) depth) (by decide) (by decide)
  have read := ecdh_nested_reads v rc ep call valid fp cursor (offset := 1552) (bytes := 768) input (by decide) (by decide)
  obtain ⟨k,u,run,result,values,_,after⟩ := ecdh_memcpy v rc ep call machine valid fp cursor entered (path.trans one)
    cp len (by decide) (depth := 2568) stack (by decide) (by
      intro j hj
      have h := read ⟨j,hj⟩
      simpa only [registerRegion,BitVec.ofNat_add,BitVec.ofNat_toNat,BitVec.setWidth_eq] using h) (by
      intro j hj
      rw [output]
      exact stackBytesInsideEntry (im := .p256) .ecdh v (stackOfValid .ecdh valid) (offset := 2320) (bytes := 768)
        (by decide) (by decide) ⟨j,hj,rfl⟩)
  have retA : (returnBoundary a).rip = 0x100322 := (callEffect_stack effect).1
  exact ⟨k,u,one.trans run,Ecdh.Prepare.copy_returned pre.toCalleePre frame effect frameA srcA dstA result values,retA ▸ after⟩

end
end ProvableZdr.Gate.CryptoBridge.P256Body
