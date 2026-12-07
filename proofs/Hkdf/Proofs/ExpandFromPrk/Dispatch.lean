import Hkdf.Proofs.ExpandFromPrk.LengthBranch
import Hkdf.Proofs.ExpandFromPrk.SaveRegisters
import X86Proofs.Instructions.Sub.Generated.Imm32.Triple

namespace Hkdf.Proofs.ExpandFromPrk

open Hkdf.Spec Hkdf.Spec.Program Hkdf.Proofs.Program Hkdf.Proofs.Common
open Hkdf.Proofs.Common.Machine Hkdf.Proofs.Common.CallFrame
open Prelude X86 X86.Machine X86.UserProcess X86Proofs

theorem SavedRegisters.of_agrees {s t initial : RamState} {cs : List Component}
    (saved : SavedRegisters initial s) (frame : AgreesExcept cs s t)
    (noMem : ∀ a c, c ∈ cs → ¬ c.Covers a) : SavedRegisters initial t := by
  have same (a : BitVec 64) : memLoad t.external a 64 = memLoad s.external a 64 :=
    agrees_memLoad (fun _ _ => Crypto.Compat.ram_byte_unchanged frame _ (noMem _))
  exact ⟨(same _).trans saved.rbp, (same _).trans saved.r15, (same _).trans saved.r14,
    (same _).trans saved.r13, (same _).trans saved.r12, (same _).trans saved.rbx,
    (same _).trans saved.ret⟩

/-- ABI arguments carried across the entry guard, including the table pointer
saved in R12 and the PRK length copied into RDX for the key-block helper. -/
structure DispatchArgs (initial current : RamState) : Prop where
  prk : current.regValue .rdi = initial.regValue .rdi
  length : current.regValue .rdx = initial.regValue .rsi
  table : current.regValue .r12 = initial.regValue .rdx
  count : current.regValue .rcx = initial.regValue .rcx
  output : current.regValue .r8 = initial.regValue .r8
  outputLength : current.regValue .r9 = initial.regValue .r9

/-- From a valid call at the exported entry, reach the first length dispatch
with the full stack frame, saved caller registers and the initial failure status. -/
theorem dispatch_with_arguments_traced [bindings : Bindings] {initial : RamState}
    {prk : ByteArray} {info : Array Input} {length : Nat}
    (call : ValidExpandCall Extracted.hkdfSha256ExpandAddress hkdfSha256ExpandMinStackBytes
      initial prk info length) (machine : SupportedMachine bindings initial)
    (outside : ¬ InProgram (returnBoundary initial).rip) :
    ∃ u t, Advances (returnBoundary initial) 7 initial u ∧ Advances (returnBoundary initial) 5 u t ∧
      _root_.Crypto.SiteTrace (returnBoundary initial) u 5 dispatchPCs ∧ Running initial t ∧ SavedRegisters initial t ∧ stackPtr t = stackPtr initial - 376 ∧
      DispatchArgs initial t ∧ t.regValue .rax = 1 ∧ t.RIP = (if prk.size < 32 then 0x20001406 else 0x20001246) := by
  obtain ⟨s, saves, runS, ipS, spS, saved, regs⟩ := saveRegisters_exact call machine outside
  have code := programLoaded_codeIn runS.loaded
  obtain ⟨u, subRun, readyU, sub⟩ :=
    (sub_r64_imm32_effect_step 0x2000122a 0x48 0xec 328 (by simp [RexWPrefix]) rfl rfl).advances
      (supportedMachine_readyToStep runS.machine)
      (programText_slice code 0x122a [0x48,0x81,0xec,0x48,1,0,0] (by decide) (by decide +kernel)) ipS
      (boundary_ne_program outside (inProgram_of_textOffset 0x1231 (by decide)))
  have sf : AgreesExcept [.reg 4, .flags, .rip] s u := sub.agrees
  have codeU := sf.codeIn (by simp [Component.Covers]) code
  obtain ⟨v, moveRun, readyV, mv⟩ :=
    (mov_r64_r64_effect_step 0x20001231 0x49 0xd4 (by simp [RexWPrefix]) rfl).advances
      readyU (programText_slice codeU 0x1231 [0x49,0x89,0xd4] (by decide) (by decide +kernel)) sub.rip
      (boundary_ne_program outside (inProgram_of_textOffset 0x1234 (by decide)))
  have mf : AgreesExcept [.reg 12, .rip] u v := mv.agrees
  obtain ⟨w, copyRun, readyW, cp⟩ :=
    (mov_r64_r64_effect_step 0x20001234 0x48 0xf2 (by simp [RexWPrefix]) rfl).advances
      readyV (programText_slice (mf.codeIn (by simp [Component.Covers]) codeU)
        0x1234 [0x48,0x89,0xf2] (by decide) (by decide +kernel)) mv.rip
      (boundary_ne_program outside (inProgram_of_textOffset 0x1237 (by decide)))
  have cf : AgreesExcept [.reg 2, .rip] v w := cp.agrees
  have prep : AgreesExcept [.reg 4, .reg 12, .reg 2, .flags, .rip] s w :=
    ((sf.trans mf).trans cf).mono (by simp)
  have loadedW : ProgramLoaded w := fun a b inside =>
    (Crypto.Compat.ram_byte_unchanged prep a (by simp [Component.Covers])).trans (runS.loaded a b inside)
  obtain ⟨t, guard, tail, readyT, status, ipT, gf⟩ :=
    prk_status_and_length_branch_traced readyW loadedW cp.rip outside
  have allFrame : AgreesExcept [.reg 0, .reg 2, .reg 4, .reg 12, .flags, .rip] s t :=
    (prep.trans gf).mono (by simp)
  have noMem : ∀ (a : BitVec 64) c, c ∈ [.reg 0, .reg 2, .reg 4, .reg 12, .flags, .rip] →
      ¬ Component.Covers c a := by simp [Component.Covers]
  have avoid := (call.stackSeparation.2 _ (Vector.mem_singleton_self _)).2
  have runT := runS.of_agrees (((subRun.trans moveRun).trans copyRun).trans guard) readyT allFrame
    (fun c hc a covered => (noMem a c hc covered).elim) (stack_avoids avoid) (by simp)
  have spU : stackPtr u = stackPtr s - 328 := sub.writes
  have later : AgreesExcept [.reg 12, .reg 2, .reg 0, .flags, .rip] u t :=
    ((mf.trans cf).trans gf).mono (by simp)
  have spT : stackPtr t = stackPtr u := later.read (n := 64) (r := 4) (by simp)
  have len : w.regValue .rsi = initial.regValue .rsi :=
    (prep.read (n := 64) (r := 6) (by simp)).trans (regs .rsi (by decide))
  have keyLen : w.regValue .rdx = v.regValue .rsi := cp.writes
  have table : v.regValue .r12 = u.regValue .rdx := mv.writes
  have args : DispatchArgs initial t := {
    prk := (allFrame.read (n := 64) (r := 7) (by decide)).trans (regs .rdi (by decide))
    length := (gf.read (n := 64) (r := 2) (by decide)).trans
      (keyLen.trans ((cf.read (n := 64) (r := 6) (by decide)).symm.trans len))
    table := ((cf.trans gf).read (n := 64) (r := 12) (by decide)).trans
      (table.trans ((sf.read (n := 64) (r := 2) (by decide)).trans (regs .rdx (by decide))))
    count := (allFrame.read (n := 64) (r := 1) (by decide)).trans (regs .rcx (by decide))
    output := (allFrame.read (n := 64) (r := 8) (by decide)).trans (regs .r8 (by decide))
    outputLength := (allFrame.read (n := 64) (r := 9) (by decide)).trans (regs .r9 (by decide)) }
  have before : u.RIP = 0x20001231 := sub.rip
  have after : v.RIP = 0x20001234 := mv.rip
  have first : _root_.Crypto.SiteTrace (returnBoundary initial) u 1 dispatchPCs :=
    .one (before ▸ (by decide : (0x20001231 : BitVec 64) ∈ dispatchPCs))
  have second : _root_.Crypto.SiteTrace (returnBoundary initial) v 1 dispatchPCs :=
    .one (after ▸ (by decide : (0x20001234 : BitVec 64) ∈ dispatchPCs))
  refine ⟨u, t, saves.trans subRun, (moveRun.trans copyRun).trans guard,
    (first.append moveRun second).append (moveRun.trans copyRun) tail, runT, saved.of_agrees allFrame noMem, ?_, args, status, ?_⟩
  · rw [spT, spU, spS, BitVec.sub_sub]
    rfl
  · simpa only [len, call.prkLengthArgumentMatchesPrk] using ipT

theorem dispatch_with_arguments_exact [bindings : Bindings] {initial : RamState}
    {prk : ByteArray} {info : Array Input} {length : Nat}
    (call : ValidExpandCall Extracted.hkdfSha256ExpandAddress hkdfSha256ExpandMinStackBytes
      initial prk info length) (machine : SupportedMachine bindings initial)
    (outside : ¬ InProgram (returnBoundary initial).rip) :
    ∃ t, Advances (returnBoundary initial) 12 initial t ∧ Running initial t ∧ SavedRegisters initial t ∧ stackPtr t = stackPtr initial - 376 ∧
      DispatchArgs initial t ∧ t.regValue .rax = 1 ∧ t.RIP = (if prk.size < 32 then 0x20001406 else 0x20001246) := by
  obtain ⟨_, t, entry, rest, _, post⟩ := dispatch_with_arguments_traced call machine outside
  exact ⟨t, entry.trans rest, post⟩

theorem dispatch_with_arguments [bindings : Bindings] {initial : RamState}
    {prk : ByteArray} {info : Array Input} {length : Nat}
    (call : ValidExpandCall Extracted.hkdfSha256ExpandAddress hkdfSha256ExpandMinStackBytes
      initial prk info length) (machine : SupportedMachine bindings initial)
    (outside : ¬ InProgram (returnBoundary initial).rip) :
    ∃ t, Running initial t ∧ SavedRegisters initial t ∧ stackPtr t = stackPtr initial - 376 ∧
      DispatchArgs initial t ∧ t.regValue .rax = 1 ∧ t.RIP = (if prk.size < 32 then 0x20001406 else 0x20001246) := by
  obtain ⟨t, _, result⟩ := dispatch_with_arguments_exact call machine outside
  exact ⟨t, result⟩

/-- From a valid call at the exported entry, reach the first length dispatch
with the full stack frame, saved caller registers and the initial failure status. -/
theorem dispatch [bindings : Bindings] {initial : RamState}
    {prk : ByteArray} {info : Array Input} {length : Nat}
    (call : ValidExpandCall Extracted.hkdfSha256ExpandAddress hkdfSha256ExpandMinStackBytes
      initial prk info length) (machine : SupportedMachine bindings initial)
    (outside : ¬ InProgram (returnBoundary initial).rip) :
    ∃ t, Running initial t ∧ SavedRegisters initial t ∧ stackPtr t = stackPtr initial - 376 ∧
      t.regValue .rax = 1 ∧ t.RIP = (if prk.size < 32 then 0x20001406 else 0x20001246) := by
  obtain ⟨t, running, saved, sp, _, status, pc⟩ := dispatch_with_arguments call machine outside
  exact ⟨t, running, saved, sp, status, pc⟩

end Hkdf.Proofs.ExpandFromPrk
