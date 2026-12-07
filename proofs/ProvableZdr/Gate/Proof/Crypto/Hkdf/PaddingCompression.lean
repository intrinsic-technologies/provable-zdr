import Hkdf.Proofs.Common.StreamPadding.Execution.Calls
import ProvableZdr.Gate.Proof.Crypto.Hkdf.Compression.StackCall

namespace ProvableZdr.Gate.Proof.Crypto.HkdfRows.Padding
open Prelude X86 X86.Machine X86.UserProcess X86Proofs CryptoBridge LinuxUser LinuxUserProofs
open Hkdf.Proofs Hkdf.Spec.Program Common.Machine Common.SHA256 Common.StreamPadding Spec Spec.Gate
attribute [local instance] bodyBindings

private abbrev frame (e : Edge) := Wrapper.extract.writeFootprint (CryptoImage.hkdf.output e.after)
  (stackPtr e.after).toNat (stackPtr e.after).toNat

/-- The optional first and mandatory last padding calls both compress one block
in the helper's scratch space. Return the raw SHA result on the physical successor. -/
theorem compressPrefix {h e ret state initial f g n m tick s c hash bytes args} (last : Bool)
    (v : EntryView e.after initial) (dep : Reached installed h e.before) (ep : Endpoint installed h e.before state)
    (call : CryptoCall .hkdf e ret) (machine : MachineReady initial) (valid : extractOp.valid initial args)
    (fp : Footprint v .hkdf) (src : KeyCursor (returnBoundary initial) v.watch f g n m initial (runnerRAM v) e.after)
    (path : Advances (returnBoundary initial) tick initial s) (one : Advances (returnBoundary initial) 1 s c)
    (write : MemWritable s (pushAddr s) 8) (stack : stackPtr s = stackPtr initial-904)
    (sp : stackPtr c = stackPtr s-8) (dst : c.regValue .rdi = stackPtr s+128)
    (input : c.regValue .rsi = stackPtr s+168)
    (back : (returnBoundary c).rip = Variant.key.pc (if last then .exit else .zero))
    (pre : CompressionPre c (returnBoundary initial) hash bytes 1)
    (base : RegisterEffect.AtPC HkdfBody.table (frame e) (returnBoundary initial) v.watch initial (runnerRAM v) e.after
      tick (Variant.key.pc (if last then .lastCall else .firstCall)) GuardOp.live) :
    ∃ t, Advances (returnBoundary initial) (1+Compression.nonemptySteps 1) s t ∧
      CompressionResult c t (returnBoundary initial) hash bytes ∧
      StackPush.Located HkdfBody.table (frame e) (returnBoundary initial) v.watch initial (runnerRAM v) e.after
        (tick+(1+Compression.nonemptySteps 1)) GuardOp.live (Variant.key.pc (if last then .exit else .zero)) 904 := by
  let pc := Variant.key.pc (if last then .lastCall else .firstCall)
  have row : StackPush.Registered HkdfBody.table pc 0x200095c0 (.imm (pc+5)) := by
    cases last <;> exact StackPush.register rfl rfl rfl
  have push : pushAddr s = stackPtr initial-912 := by change stackPtr s-8=_; rw [stack,BitVec.sub_sub]; rfl
  have stackC : stackPtr c = stackPtr initial-912 := sp.trans push
  have hashAddr : c.regValue .rdi = stackPtr initial-776 := by rw [dst,stack]; bv_omega
  have inputAddr : c.regValue .rsi = stackPtr initial-736 := by rw [input,stack]; bv_omega
  have validCopy := valid
  obtain ⟨_,wrapper⟩ := validCopy
  have pages : (Stack.region initial Wrapper.extract.stackBudget).Avoids P256.Spec.Program.Routines.InPageTables :=
    fun a ha page => (wrapper.stackSeparation.2 _ (by simp <;> rfl)).2 a ha (.inr page)
  obtain ⟨t,steps,res,finished⟩ := Compression.stackCall (w := .extract) (by decide) rfl v dep ep call
    machine valid fp src path one write (depth := 904) push stackC (hashOff := 776) hashAddr (inputOff := 736) inputAddr
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) pages pre row base
  rw [back] at finished
  exact ⟨t,steps,res,finished⟩

end ProvableZdr.Gate.Proof.Crypto.HkdfRows.Padding
