import Hkdf.Proofs.NewExpand.Expand.Positive.Iteration.Finalize.Block

set_option autoImplicit false
namespace Hkdf.Proofs.NewExpand.Expand.Finalize
open Hkdf.Spec.Program Hkdf.Proofs.Common.CallFrame Hkdf.Proofs.Common.Machine
open Hkdf.Proofs.Common.SHA256 Prelude X86 X86.Machine X86.UserProcess X86Proofs

/-- The selected final-block compression preserves a predicate of the physical machine state. -/
def SelectBlock [Bindings] (entry : RamState) (boundary : ReturnBoundary) (P : RamState → Prop) : Prop :=
  ∀ {s : RamState} {block : ByteArray} {hash : Array UInt32}
    {n : Nat} {regions : Vector MemoryRegion n}
    (frame : Running entry boundary regions s)
    (inStack : Stack.region entry 2264 ∈ regions) (avoid : ∀ r ∈ regions, r.Avoids InProgram)
    (sp : stackPtr s = stackPtr entry - 536) (site : CompressionSite)
    (pc : s.RIP = Extracted.textAddress + BitVec.ofNat 64 site.copyOffset)
    (src : site = .outer → s.regValue .r13 = stackPtr s + 16)
    (bytes : (⟨(stackPtr s + 80).toNat,64⟩ : MemoryRegion).HasBytes s.external block)
    (eighth : slot s 72 = slot s 136)
    (words : HashStateAt s (stackPtr s + BitVec.ofNat 64 site.hashOffset) hash) (paired : P s),
    ∃ t, Running s boundary (site.blockWrites (stackPtr s)) t ∧ t.RIP = site.pc + (5 : BitVec 64) ∧
      stackPtr t = stackPtr s ∧
      (∀ r ∈ ([.rbx,.rbp,.r12,.r13,.r14,.r15] : List Syntax.Reg), t.regValue r = site.savedReg s r) ∧
      t.MXCSR = s.MXCSR ∧ t.FP87_Control = s.FP87_Control ∧
      HashStateAt t (stackPtr s + BitVec.ofNat 64 site.hashOffset)
        (Hkdf.Proofs.NIST.SHA256.compress hash (Hkdf.Proofs.NIST.Encoding.octetsToBits block)) ∧ P t

theorem SelectBlock.any [Bindings] {entry boundary key length} (pre : BodyPre entry boundary key length) :
    SelectBlock entry boundary (fun _ => True) := by
  intro s block hash n regions frame inStack avoids sp site pc src bytes eighth words _
  obtain ⟨t,run,ip,sp,regs,mx,fcw,h⟩ := compressBlock pre frame inStack avoids sp site pc src bytes eighth words
  exact ⟨t,run,ip,sp,regs,mx,fcw,h,trivial⟩

end Hkdf.Proofs.NewExpand.Expand.Finalize
