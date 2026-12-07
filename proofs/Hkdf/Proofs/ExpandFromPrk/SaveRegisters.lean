import Hkdf.Proofs.Common.CallFrame.Push

namespace Hkdf.Proofs.ExpandFromPrk

open Hkdf.Spec Hkdf.Spec.Program Hkdf.Proofs.Program Hkdf.Proofs.Common
open Hkdf.Proofs.Common.CallFrame Hkdf.Proofs.Common.Machine
open Prelude X86 X86.Machine X86.UserProcess X86Proofs

abbrev Running [Bindings] (initial s : RamState) :=
  CallFrame.Running initial (returnBoundary initial)
    #v[Stack.region initial hkdfSha256ExpandMinStackBytes] s

structure SavedRegisters (initial s : RamState) : Prop where
  rbp : memLoad s.external (stackPtr initial - 8) 64 = initial.regValue .rbp
  r15 : memLoad s.external (stackPtr initial - 16) 64 = initial.regValue .r15
  r14 : memLoad s.external (stackPtr initial - 24) 64 = initial.regValue .r14
  r13 : memLoad s.external (stackPtr initial - 32) 64 = initial.regValue .r13
  r12 : memLoad s.external (stackPtr initial - 40) 64 = initial.regValue .r12
  rbx : memLoad s.external (stackPtr initial - 48) 64 = initial.regValue .rbx
  ret : memLoad s.external (stackPtr initial) 64 = memLoad initial.external (stackPtr initial) 64

/-- The six pushes at the exported expand entry save the caller's registers
in their ABI slots and leave the return word at the initial stack pointer. -/
theorem saveRegisters_exact [bindings : Bindings] {initial : RamState}
    {prk : ByteArray} {info : Array Input} {length : Nat}
    (call : ValidExpandCall Extracted.hkdfSha256ExpandAddress hkdfSha256ExpandMinStackBytes
      initial prk info length) (machine : SupportedMachine bindings initial)
    (outside : ¬ InProgram (returnBoundary initial).rip) :
    ∃ t, Advances (returnBoundary initial) 6 initial t ∧ Running initial t ∧ t.RIP = 0x2000122a ∧ stackPtr t = stackPtr initial - 48 ∧
      SavedRegisters initial t ∧ UnchangedNonstackRegisters initial t := by
  have avoid := (call.stackSeparation.2 _ (Vector.mem_singleton_self _)).2
  have start : Running initial initial :=
    CallFrame.Running.initial machine call.programLoaded call.directionFlagUnset
  obtain ⟨s1, step1, run1, regs1, pc1, sp1, mem1⟩ :=
    pushRegister_exact (by decide) call.stack avoid outside start (fun _ _ => rfl) .rbp (by decide) 0 0x1220
      (by simp) call.entry (by decide) (by decide) (by decide) (by decide +kernel)
  obtain ⟨s2, step2, run2, regs2, pc2, sp2, mem2⟩ :=
    pushRegister_exact (by decide) call.stack avoid outside run1 regs1 .r15 (by decide) 8 0x1221
      sp1 pc1 (by decide) (by decide) (by decide) (by decide +kernel)
  obtain ⟨s3, step3, run3, regs3, pc3, sp3, mem3⟩ :=
    pushRegister_exact (by decide) call.stack avoid outside run2 regs2 .r14 (by decide) 16 0x1223
      sp2 pc2 (by decide) (by decide) (by decide) (by decide +kernel)
  obtain ⟨s4, step4, run4, regs4, pc4, sp4, mem4⟩ :=
    pushRegister_exact (by decide) call.stack avoid outside run3 regs3 .r13 (by decide) 24 0x1225
      sp3 pc3 (by decide) (by decide) (by decide) (by decide +kernel)
  obtain ⟨s5, step5, run5, regs5, pc5, sp5, mem5⟩ :=
    pushRegister_exact (by decide) call.stack avoid outside run4 regs4 .r12 (by decide) 32 0x1227
      sp4 pc4 (by decide) (by decide) (by decide) (by decide +kernel)
  obtain ⟨s6, step6, run6, regs6, pc6, sp6, mem6⟩ :=
    pushRegister_exact (by decide) call.stack avoid outside run5 regs5 .rbx (by decide) 40 0x1229
      sp5 pc5 (by decide) (by decide) (by decide) (by decide +kernel)
  refine ⟨s6, ((((step1.trans step2).trans step3).trans step4).trans step5).trans step6, run6, pc6, sp6, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, regs6⟩
  all_goals
    rw [mem6, mem5, mem4, mem3, mem2, mem1]
    simp only [BitVec.sub_eq_add_neg, Nat.reduceAdd]
  case refine_7 =>
    change memLoad _ _ 64 = memLoad initial.external (stackPtr initial) 64
    repeat rw [memLoad_memStore_apart_right _ _ _ _ 64
      (by unfold OffsetsApart; decide +kernel) (by decide) (by decide)]
  all_goals
    repeat rw [memLoad_memStore_apart _ _ _ _ _ 64
      (by unfold OffsetsApart; decide +kernel) (by decide) (by decide)]
    exact memLoad_memStore _ _ (by decide) (by decide) _

end Hkdf.Proofs.ExpandFromPrk
