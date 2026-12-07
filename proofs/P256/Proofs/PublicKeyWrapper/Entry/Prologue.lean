import P256.Proofs.PublicKeyWrapper.Entry.Initialize
import P256.Proofs.Program.WrapperInput
import P256.Proofs.PublicKeyWrapper.Entry.Guards
import P256.Proofs.PublicKeyWrapper.Model

set_option autoImplicit false

namespace P256.Proofs.PublicKeyWrapper.Entry

open P256.Spec P256.Spec.Program P256.Spec.Program.Routines P256.Proofs.Program
open Prelude X86 X86.Machine X86.UserProcess X86Proofs

def guardComponents : List Component := [.reg 0, .reg 1, .reg 3, .reg 14, .flags, .rip]

structure GuardedEntry [Bindings] (initial s : RamState) (input : ByteArray) : Prop where
  execution : ∃ fuel, Advances (returnBoundary initial) fuel initial s
  ready : ReadyToStep s
  loaded : ProgramLoaded s
  rip : s.RIP = 0x101d80
  rsp : stackPtr s = stackPtr initial - 344
  output : s.regValue .rbx = initial.regValue .rcx
  capacity : s.regValue .r14 = initial.regValue .r8
  sourceAddress : s.regValue .rcx = memLoad initial.external (initial.regValue .rdi) 64
  sourceNonzero : s.regValue .rcx ≠ 0
  sourceBounded : (registerRegion s .rcx input.size).Bounded
  sourceBytes : (registerRegion s .rcx input.size).HasBytes s.external input
  length : s.regValue .rax = BitVec.ofNat 64 input.size
  savedRbx : memLoad s.external (stackPtr initial - 48) 64 = initial.regValue .rbx
  savedR14 : memLoad s.external (stackPtr initial - 24) 64 = initial.regValue .r14
  savedR15 : memLoad s.external (stackPtr initial - 16) 64 = initial.regValue .r15
  otherRegisters : ∀ r ∈ [Syntax.Reg.rbp, .r12, .r13],
    memLoad s.external (stackPtr initial -
      (if r = .rbp then 8 else if r = .r12 then 40 else 32)) 64 = initial.regValue r
  returnAddress : memLoad s.external (stackPtr initial) 64 = (returnBoundary initial).rip
  heapBase : memLoad s.external 0x300000 64 = initial.regValue .r9
  heapCapacity : memLoad s.external 0x300008 64 =
    memLoad initial.external (stackPtr initial+8) 64
  heapUsed : memLoad s.external 0x300010 64 = 0
  agrees : AgreesExcept (saveComponents initial ++ arenaComponents ++ guardComponents) initial s
  frame : MemoryWriteFrame initial s (wrapperRegions secretKeyPublicKey initial)

theorem guards_correct_exact [bindings : Bindings] {initial : RamState} {input : ByteArray}
    {slices : Array Input} (hb : MachineRamUnitStrideDecodable bindings initial)
    (hm : SupportedIntegerMachineState bindings.processor initial)
    (hcall : ValidCallWithSlices secretKeyPublicKey initial [input] slices) :
    ∃ t, Advances (returnBoundary initial) 23 initial t ∧ GuardedEntry initial t input ∧
      (∃ a, Advances (returnBoundary initial) 15 initial a ∧ a.RIP = 0x101d61 ∧
        a.regValue .rdi = initial.regValue .rdi ∧ a.regValue .rdx = initial.regValue .rdx) ∧
      (∃ u, Advances (returnBoundary initial) 20 initial u ∧ u.RIP = 0x101d73) ∧
      (∃ mid, Advances (returnBoundary initial) 22 initial mid ∧ mid.RIP = 0x101d7d) := by
  obtain ⟨s, run, hs⟩ := initialize_correct_exact hb hm hcall
  have hcount : s.regValue .rsi = 1 := by
    have hi : initial.regValue .rsi = 1 := by
      have hc := hcall.countArgumentMatchesInputs
      apply BitVec.eq_of_toNat_eq
      exact hc
    exact (hs.agrees.read (n := 64) (r := 6) (by simp [saveComponents, arenaComponents])).trans hi
  have hout := outer_boundary hcall hm hb
  obtain ⟨a, ha, ra, ipa, fa⟩ := count_guard hs.ready hs.loaded hout hs.rip hcount
  have ma := fa.external (by simp [Component.Covers])
  have loadedA : ProgramLoaded a := by simpa only [ProgramLoaded, ma] using hs.loaded
  have frameA : MemoryWriteFrame initial a (wrapperRegions secretKeyPublicKey initial) := by
    intro address hr
    rw [ma]
    exact hs.frame address hr
  have agA := hs.agrees.trans fa
  obtain ⟨address, originalPointer, hn, hbound, hbytes, hp, hl, mp, ml⟩ := preserved_input hcall frameA
  have rdiA : a.regValue .rdi = initial.regValue .rdi :=
    agA.read (n := 64) (r := 7) (by simp [saveComponents, arenaComponents])
  have rdxA : a.regValue .rdx = initial.regValue .rdx :=
    agA.read (n := 64) (r := 2) (by simp [saveComponents, arenaComponents])
  obtain ⟨b, hab, rb, _, eb, _⟩ :=
    load_arguments_checked (returnBoundary initial) hout _ (_root_.Crypto.BlockRow.ignore loadArgumentRows).checked a ra
      (programText_slice (programLoaded_codeIn loadedA) 0x1d61 loadArgumentsBytes
        (by decide +kernel) (by decide +kernel))
      ⟨ipa, by rw [rdiA]; exact hp, by rw [rdxA]; exact hl⟩
  have fb : AgreesExcept [.reg 3, .reg 1, .reg 0, .rip] a b := by
    simpa [loadArgumentsEffect, Effect.components, Write.component, Operand.component] using eb.agrees
  have mb := fb.external (by simp [Component.Covers])
  have loadedB : ProgramLoaded b := by simpa only [ProgramLoaded, mb] using loadedA
  have hrcx : b.regValue .rcx = address := by
    have hw : b.regValue .rbx = a.regValue .rcx ∧
        b.regValue .rcx = memLoad a.external (a.regValue .rdi) 64 ∧
        b.regValue .rax = memLoad a.external (a.regValue .rdx) 64 := eb.writes
    exact hw.2.1.trans (rdiA ▸ mp)
  have hrax : b.regValue .rax = BitVec.ofNat 64 input.size := by
    have hw : b.regValue .rbx = a.regValue .rcx ∧
        b.regValue .rcx = memLoad a.external (a.regValue .rdi) 64 ∧
        b.regValue .rax = memLoad a.external (a.regValue .rdx) 64 := eb.writes
    exact hw.2.2.trans (rdxA ▸ ml)
  obtain ⟨u, hbu, ru, ipu, fu⟩ := input_guard rb loadedB hout eb.rip
    (by rw [hrcx]; exact hn)
  have mu := fu.external (by simp [Component.Covers])
  have loadedU : ProgramLoaded u := by simpa only [ProgramLoaded, mu] using loadedB
  have inputSize : input.size = 32 :=
    ((arguments_iff input).mp hcall.argumentsValid).1
  have sizeU : u.regValue .rax = 32 := by
    exact (fu.read (n := 64) (r := 0) (by simp)).trans (hrax.trans (by rw [inputSize]; rfl))
  obtain ⟨t, ⟨mid,twoMid,ipMid⟩, hut, rt, ipt, fut, cap⟩ := length_guard_exact ru loadedU hout ipu sizeU
  have hbt : Advances (returnBoundary initial) 5 b t := hbu.trans hut
  have ft : AgreesExcept [.reg 14, .flags, .rip] b t := (fu.trans fut).mono (by simp)
  have mt := ft.external (by simp [Component.Covers])
  have loadedT : ProgramLoaded t := by simpa only [ProgramLoaded, mt] using loadedB
  have tailAgrees : AgreesExcept guardComponents s t :=
    ((fa.trans fb).trans ft).mono (by simp [guardComponents])
  have tailMemory := tailAgrees.external (by simp [guardComponents, Component.Covers])
  have fullAgrees := hs.agrees.trans tailAgrees
  have rcxT : t.regValue .rcx = address :=
    (ft.read (n := 64) (r := 1) (by simp)).trans hrcx
  have atA := run.trans ha
  have atB := atA.trans hab
  have atU := atB.trans hbu
  have atT := atB.trans hbt
  refine ⟨t, atT, ?_, ⟨a,atA,ipa,rdiA,rdxA⟩, ⟨u,atU,ipu⟩, ⟨mid,atU.trans twoMid,ipMid⟩⟩
  refine ⟨⟨23, atT⟩, rt, loadedT, ipt,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (tailAgrees.read (n := 64) (r := 4) (by simp [guardComponents])).trans hs.rsp
  · have hw : b.regValue .rbx = a.regValue .rcx := eb.writes.1
    exact (ft.read (n := 64) (r := 3) (by simp)).trans (hw.trans
      (agA.read (n := 64) (r := 1) (by simp [saveComponents, arenaComponents])))
  · exact cap.trans ((fu.read (n := 64) (r := 8) (by simp)).trans
      ((fb.read (n := 64) (r := 8) (by simp)).trans
        (agA.read (n := 64) (r := 8) (by simp [saveComponents,arenaComponents]))))
  · exact rcxT.trans originalPointer.symm
  · rw [rcxT]
    exact hn
  · change (MemoryRegion.mk (t.regValue .rcx).toNat input.size).Bounded
    rw [rcxT]
    exact hbound
  · change (MemoryRegion.mk (t.regValue .rcx).toNat input.size).HasBytes t.external input
    rw [rcxT, mt, mb]
    exact hbytes
  · exact (ft.read (n := 64) (r := 0) (by simp)).trans hrax
  · simpa only [tailMemory] using hs.savedRbx
  · simpa only [tailMemory] using hs.savedR14
  · simpa only [tailMemory] using hs.savedR15
  · simpa only [tailMemory] using hs.otherRegisters
  · simpa only [tailMemory] using hs.returnAddress
  · simpa only [tailMemory] using hs.heapBase
  · simpa only [tailMemory] using hs.heapCapacity
  · simpa only [tailMemory] using hs.heapUsed
  · simpa only [List.append_assoc] using fullAgrees
  · intro addr haddr
    rw [mt, mb]
    exact frameA addr haddr

end P256.Proofs.PublicKeyWrapper.Entry
