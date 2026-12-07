import P256.Proofs.Ecdh.Normalize.Unary
import ProvableZdr.Gate.CryptoBridge.Walk.P256Ecdh.DhPush

namespace ProvableZdr.Gate.CryptoBridge.P256Body
open Proof Proof.Crypto Prelude Spec Spec.Gate X86 X86.Machine X86.UserProcess X86Proofs LinuxUser LinuxUserProofs
open P256.Proofs.Program.ScalarFrame
open P256.Spec P256.Spec.Program P256.Spec.Program.Routines P256.Proofs P256.Proofs.Program P256.Proofs.Field
attribute [local instance] bodyBindings

/-- Run a shared unary field operation from a concrete CALL in the DH frame. -/
theorem ecdh_unary {h e ret outer initial args f g n m before tick s t live entry outputBytes reserve x}
    {resultAt : RamState → BitVec 64 → Prop}
    (provider : NestedRows entry outputBytes reserve (fun a => [registerRegion a .rsi 32])
      (fun a b => CalleePre a b entry 32 outputBytes reserve ∧ MontgomeryAt a (a.regValue .rsi) x)
      (fun a u => resultAt u (a.regValue .rdi)))
    (v : EntryView e.after initial) (rc : Reached installed h e.before) (ep : Endpoint installed h e.before outer)
    (call : CryptoCall .p256 e ret) (machine : MachineReady initial) (valid : ecdhOp.valid initial args)
    (fp : Footprint v .p256) (cursor : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)
    (enter : Advances (returnBoundary initial) before initial s) (past : before ≤ tick)
    (path : Advances (returnBoundary initial) tick initial t) (pre : Ecdh.Pre s (returnBoundary initial))
    (start : stackPtr s = stackPtr initial-512) (state : Ecdh.Frame s t)
    (layout : StackCallLayout 3464 32 outputBytes reserve) (layoutStack : layout.stackOffset = 2064)
    (outputSaved : outputBytes + 48 ≤ layout.outputOffset)
    (codeOffset : Nat) (disp : BitVec 32) (codeBound : codeOffset + 5 < 118431)
    (bytes : Extracted.textBytes.toListFrom codeOffset 5 = encodeCallRel32 disp)
    (target : branchTarget (Extracted.textAddress + BitVec.ofNat 64 codeOffset) 5 (disp.signExtend 64) = entry)
    (entryLow : entry.toNat < 2^32) (entryProgram : InProgram entry)
    (registered : StackPush.Registered table (Extracted.textAddress+BitVec.ofNat 64 codeOffset) entry
      (.imm (Extracted.textAddress+BitVec.ofNat 64 codeOffset+5)))
    (base : EcdhAt v tick (Extracted.textAddress+BitVec.ofNat 64 codeOffset) live)
    (rip : t.RIP = Extracted.textAddress + BitVec.ofNat 64 codeOffset)
    (input : t.regValue .rsi = stackPtr s - BitVec.ofNat 64 layout.inputOffset)
    (output : t.regValue .rdi = stackPtr s - BitVec.ofNat 64 layout.outputOffset)
    (hx : MontgomeryAt t (stackPtr s - BitVec.ofNat 64 layout.inputOffset) x) :
    ∃ k u, Advances (returnBoundary initial) k t u ∧
      EcdhAt v (tick+k) (Extracted.textAddress+BitVec.ofNat 64 codeOffset+5) (fun _ => False) ∧ FrameState s u 32 3464 2056 ∧
      u.RIP = Extracted.textAddress + BitVec.ofNat 64 codeOffset + (5 : BitVec 64) ∧
      resultAt u (stackPtr s - BitVec.ofNat 64 layout.outputOffset) ∧
      (∀ r ∈ [Syntax.Reg.rbx, .rbp, .r12, .r13, .r14, .r15], u.regValue r = t.regValue r) ∧
      (∀ offset len : Nat, offset ≤ 2056 → len ≤ offset + 8 →
        (offset + outputBytes ≤ layout.outputOffset ∨ layout.outputOffset + len ≤ offset) →
        ∀ i < len, u.external[stackPtr s - BitVec.ofNat 64 offset + BitVec.ofNat 64 i]? =
          t.external[stackPtr s - BitVec.ofNat 64 offset + BitVec.ofNat 64 i]?) ∧
      MemoryWriteFrame t u #v[workRegion s 3464] := by
  let after := fun (j : Nat) (_ : RamState) => EcdhAt v (tick+j) (Extracted.textAddress+BitVec.ofNat 64 codeOffset+5) (fun _ => False)
  apply Ecdh.Normalize.unary_tracked (atStep := after) pre.toCalleePre state layout layoutStack outputSaved codeOffset disp
    codeBound bytes target entryLow entryProgram _ rip input output hx
  intro a one effect sp si di cp scalar
  have pushed := ecdh_dh_push v rc ep call machine valid fp cursor enter past pre start path state registered base
  have source : a.regValue .rsi = stackPtr initial-BitVec.ofNat 64 (512+layout.inputOffset) := by
    rw [si,start,BitVec.sub_sub,BitVec.ofNat_add]; rfl
  have dest : a.regValue .rdi = stackPtr initial-BitVec.ofNat 64 (512+layout.outputOffset) := by
    rw [di,start,BitVec.sub_sub,BitVec.ofNat_add]; rfl
  have stack : stackPtr a = stackPtr initial-2576 := by rw [sp,start,BitVec.sub_sub]; rfl
  have ib := layout.inputAbove
  have ob := layout.outputAbove
  have rb := layout.capacity
  rw [layoutStack] at ib ob rb
  have read := ecdh_nested_reads v rc ep call valid fp cursor (bytes := 32) source (by omega) (by omega)
  have inside := ecdh_nested_dest v call valid (bytes := outputBytes) (reserve := reserve) dest stack
    (by change 2576+reserve ≤ 4104; omega) (by omega) (by have h := layout.outputEnd; omega)
  obtain ⟨k,u,run,result,value,atU⟩ := provider .ecdh rfl args v rc ep call machine valid fp cursor
    (path.trans one) (nestedEntry pushed) ⟨cp,scalar⟩ (by simpa using read) inside
  have pc : (returnBoundary a).rip = Extracted.textAddress+BitVec.ofNat 64 codeOffset+(5 : BitVec 64) :=
    (callEffect_stack effect).1
  refine ⟨k,u,run,result,value,?_⟩
  change EcdhAt v ((tick+1)+k) (returnBoundary a).rip (fun _ => False) at atU
  simpa only [after,pc,Nat.add_assoc] using atU

end ProvableZdr.Gate.CryptoBridge.P256Body
