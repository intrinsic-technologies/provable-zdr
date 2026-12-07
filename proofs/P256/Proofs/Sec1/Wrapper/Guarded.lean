import P256.Proofs.Sec1.Wrapper.Initialize
import P256.Proofs.Program.WrapperInput
import P256.Proofs.Sec1.Wrapper.Guards

set_option autoImplicit false

namespace P256.Proofs.Sec1.Wrapper

open P256.Spec P256.Spec.Program P256.Spec.Program.Routines P256.Proofs.Program
open Prelude X86 X86.Machine X86.UserProcess X86Proofs

def guardComponents : List Component := [.reg 0, .reg 6, .reg 3, .reg 14, .flags, .rip]

structure GuardedEntry [Bindings] (initial s : RamState) (input : ByteArray) : Prop where
  execution : ∃ fuel, Advances (returnBoundary initial) fuel initial s
  ready : ReadyToStep s
  loaded : ProgramLoaded s
  rip : s.RIP = 0x101831
  rsp : stackPtr s = stackPtr initial - 232
  output : s.regValue .rbx = initial.regValue .rcx
  capacity : s.regValue .r14 = initial.regValue .r8
  sourceAddress : s.regValue .rsi = memLoad initial.external (initial.regValue .rdi) 64
  sourceNonzero : s.regValue .rsi ≠ 0
  sourceBounded : (registerRegion s .rsi input.size).Bounded
  sourceBytes : (registerRegion s .rsi input.size).HasBytes s.external input
  length : s.regValue .rax = BitVec.ofNat 64 input.size
  savedRbx : memLoad s.external (stackPtr initial - 24) 64 = initial.regValue .rbx
  savedR14 : memLoad s.external (stackPtr initial - 16) 64 = initial.regValue .r14
  savedR15 : memLoad s.external (stackPtr initial - 8) 64 = initial.regValue .r15
  returnAddress : memLoad s.external (stackPtr initial) 64 = (returnBoundary initial).rip
  agrees : AgreesExcept (saveComponents initial ++ arenaComponents ++ guardComponents) initial s
  frame : MemoryWriteFrame initial s (wrapperRegions publicKeyFromSec1Bytes initial)

def argumentGuardPCs : List (BitVec 64) :=
  [0x101813, 0x101816, 0x10181c, 0x10181f, 0x101822, 0x101825, 0x10182b, 0x10182e]

theorem guards_after [bindings : Bindings] {initial : RamState} {input : ByteArray}
    {slices : Array Input} {s : RamState} {tick : Nat} (hb : MachineRamUnitStrideDecodable bindings initial)
    (hm : SupportedIntegerMachineState bindings.processor initial)
    (hcall : ValidCallWithSlices publicKeyFromSec1Bytes initial [input] slices)
    (prior : Advances (returnBoundary initial) tick initial s) (hs : Initialized initial s) :
    ∃ t, Advances (returnBoundary initial) 8 s t ∧ GuardedEntry initial t input ∧
      _root_.Crypto.SiteTrace (returnBoundary initial) s 8 argumentGuardPCs := by
  have hcount : s.regValue .rsi = 1 := by
    have hi : initial.regValue .rsi = 1 := by
      have hc := hcall.countArgumentMatchesInputs
      apply BitVec.eq_of_toNat_eq
      exact hc
    exact (hs.agrees.read (n := 64) (r := 6) (by simp [saveComponents, pushSequenceFrame, savedRegisters, arenaComponents])).trans hi
  have hout := outer_boundary hcall hm hb
  obtain ⟨a, ha, ra, ipa, fa, countSites⟩ := count_guard_sites hs.ready hs.loaded hout hs.rip hcount
  have ma := fa.external (by simp [Component.Covers])
  have loadedA : ProgramLoaded a := by simpa only [ProgramLoaded, ma] using hs.loaded
  have frameA : MemoryWriteFrame initial a (wrapperRegions publicKeyFromSec1Bytes initial) := by
    intro address hr
    rw [ma]
    exact hs.frame address hr
  have agA := hs.agrees.trans fa
  obtain ⟨address, originalPointer, hn, hbound, hbytes, hp, hl, mp, ml⟩ := preserved_input hcall frameA
  have rdiA : a.regValue .rdi = initial.regValue .rdi :=
    agA.read (n := 64) (r := 7) (by simp [saveComponents, pushSequenceFrame, savedRegisters, arenaComponents])
  have rdxA : a.regValue .rdx = initial.regValue .rdx :=
    agA.read (n := 64) (r := 2) (by simp [saveComponents, pushSequenceFrame, savedRegisters, arenaComponents])
  obtain ⟨b, hab, rb, _, eb, loadSites⟩ :=
    load_arguments_checked (returnBoundary initial) hout _
      (_root_.Crypto.BlockRow.ignore load_argumentsRows).checked.restrict a ra
      (programText_slice (programLoaded_codeIn loadedA) 0x181c loadArgumentsBytes
        (by decide +kernel) (by decide +kernel))
      ⟨ipa, by rw [rdiA]; exact hp, by rw [rdxA]; exact hl⟩
  have fb : AgreesExcept [.reg 6, .reg 0, .rip] a b := by
    simpa [loadArgumentsEffect, Effect.components, Write.component, Operand.component] using eb.agrees
  have mb := fb.external (by simp [Component.Covers])
  have loadedB : ProgramLoaded b := by simpa only [ProgramLoaded, mb] using loadedA
  have hrsi : b.regValue .rsi = address := by
    have hw : b.regValue .rsi = memLoad a.external (a.regValue .rdi) 64 ∧
        b.regValue .rax = memLoad a.external (a.regValue .rdx) 64 := eb.writes
    exact hw.1.trans (rdiA ▸ mp)
  have hrax : b.regValue .rax = BitVec.ofNat 64 input.size := by
    have hw : b.regValue .rsi = memLoad a.external (a.regValue .rdi) 64 ∧
        b.regValue .rax = memLoad a.external (a.regValue .rdx) 64 := eb.writes
    exact hw.2.trans (rdxA ▸ ml)
  obtain ⟨t, hbt, rt, ipt, capT, outT, ft, inputSites⟩ := input_guard_sites rb loadedB hout eb.rip
    (by rw [hrsi]; exact hn)
  have mt := ft.external (by simp [Component.Covers])
  have loadedT : ProgramLoaded t := by simpa only [ProgramLoaded, mt] using loadedB
  have tailAgrees : AgreesExcept guardComponents s t :=
    ((fa.trans fb).trans ft).mono (by simp [guardComponents])
  have tailMemory := tailAgrees.external (by simp [guardComponents, Component.Covers])
  have fullAgrees := hs.agrees.trans tailAgrees
  have rsiT : t.regValue .rsi = address :=
    (ft.read (n := 64) (r := 6) (by simp)).trans hrsi
  have all := (ha.trans hab).trans hbt
  have incl {xs : List (BitVec 64)} (checked : xs.all (fun pc => decide (pc ∈ argumentGuardPCs)) = true) :
      ∀ pc ∈ xs, pc ∈ argumentGuardPCs := fun pc mem => of_decide_eq_true (List.all_eq_true.mp checked pc mem)
  have sites := (countSites.mono (incl rfl)).append ha
    (((_root_.Crypto.SiteTrace.ofMarked loadSites).mono (incl rfl)).append hab (inputSites.mono (incl rfl)))
  refine ⟨t, all, ⟨⟨tick + 8, prior.trans all⟩, rt, loadedT, ipt,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, sites⟩
  · exact (tailAgrees.read (n := 64) (r := 4) (by simp [guardComponents])).trans hs.rsp
  · exact outT.trans ((agA.trans fb).read (n := 64) (r := 1)
      (by simp [saveComponents, pushSequenceFrame, savedRegisters, arenaComponents]))
  · exact capT.trans ((agA.trans fb).read (n := 64) (r := 8)
      (by simp [saveComponents, pushSequenceFrame, savedRegisters, arenaComponents]))
  · exact rsiT.trans originalPointer.symm
  · rw [rsiT]
    exact hn
  · change (MemoryRegion.mk (t.regValue .rsi).toNat input.size).Bounded
    rw [rsiT]
    exact hbound
  · change (MemoryRegion.mk (t.regValue .rsi).toNat input.size).HasBytes t.external input
    rw [rsiT, mt, mb]
    exact hbytes
  · exact (ft.read (n := 64) (r := 0) (by simp)).trans hrax
  · simpa only [tailMemory] using hs.savedRbx
  · simpa only [tailMemory] using hs.savedR14
  · simpa only [tailMemory] using hs.savedR15
  · simpa only [tailMemory] using hs.returnAddress
  · simpa only [List.append_assoc] using fullAgrees
  · intro addr haddr
    rw [mt, mb]
    exact frameA addr haddr

theorem guards_correct [bindings : Bindings] {initial : RamState} {input : ByteArray}
    {slices : Array Input} (hb : MachineRamUnitStrideDecodable bindings initial)
    (hm : SupportedIntegerMachineState bindings.processor initial)
    (hcall : ValidCallWithSlices publicKeyFromSec1Bytes initial [input] slices) :
    ∃ t, GuardedEntry initial t input := by
  obtain ⟨s, hs⟩ := initialize_correct hb hm hcall
  obtain ⟨tick, prior⟩ := hs.execution
  obtain ⟨t, _, post, _⟩ := guards_after hb hm hcall prior hs
  exact ⟨t, post⟩

end P256.Proofs.Sec1.Wrapper
