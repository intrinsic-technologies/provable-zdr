import P256.Proofs.SecretKeyWrapper.Entry.Initialize
import P256.Proofs.Program.WrapperInput
import P256.Proofs.SecretKeyWrapper.Guards

set_option autoImplicit false

namespace P256.Proofs.SecretKeyWrapper

open P256.Spec P256.Spec.Program P256.Spec.Program.Routines P256.Proofs.Program
open Prelude X86 X86.Machine X86.UserProcess X86Proofs

def guardComponents : List Component := [.reg 0, .reg 6, .reg 3, .reg 14, .flags, .rip]

structure GuardedEntry [Bindings] (initial s : RamState) (input : ByteArray) : Prop where
  execution : ∃ fuel, Advances (returnBoundary initial) fuel initial s
  ready : ReadyToStep s
  loaded : ProgramLoaded s
  rip : s.RIP = 0x101a60
  rsp : stackPtr s = stackPtr initial - 216
  output : s.regValue .rbx = initial.regValue .rcx
  capacity : s.regValue .r14 = initial.regValue .r8
  sourceAddress : s.regValue .rsi = memLoad initial.external (initial.regValue .rdi) 64
  sourceNonzero : s.regValue .rsi ≠ 0
  sourceBounded : (registerRegion s .rsi 32).Bounded
  sourceBytes : (registerRegion s .rsi 32).HasBytes s.external input
  saved : ∀ entry ∈ savedRegisters,
    memLoad s.external (stackPtr initial - BitVec.ofNat 64 entry.2) 64 = initial.regValue entry.1
  returnAddress : memLoad s.external (stackPtr initial) 64 = (returnBoundary initial).rip
  agrees : AgreesExcept (saveComponents initial ++ arenaComponents ++ guardComponents) initial s
  frame : MemoryWriteFrame initial s (wrapperRegions secretKeyFromBytes initial)

def argumentGuardPCs : List (BitVec 64) := [0x101a38, 0x101a3b, 0x101a41, 0x101a44, 0x101a47, 0x101a4a, 0x101a50, 0x101a54, 0x101a5a, 0x101a5d]

theorem guards_marked [bindings : Bindings] {initial : RamState} {input : ByteArray}
    {slices : Array Input} (hb : MachineRamUnitStrideDecodable bindings initial)
    (hm : SupportedIntegerMachineState bindings.processor initial)
    (hcall : ValidCallWithSlices secretKeyFromBytes initial [input] slices) :
    ∃ s t, Advances (returnBoundary initial) 13 initial s ∧ Initialized initial s ∧
      _root_.Crypto.SiteTrace (returnBoundary initial) s 10 argumentGuardPCs ∧
      Advances (returnBoundary initial) 23 initial t ∧ GuardedEntry initial t input := by
  obtain ⟨s, run, hs⟩ := initialize_exact hb hm hcall
  have hcount : s.regValue .rsi = 1 := by
    have hi : initial.regValue .rsi = 1 := by
      have hc := hcall.countArgumentMatchesInputs
      apply BitVec.eq_of_toNat_eq
      exact hc
    exact (hs.agrees.read (n := 64) (r := 6) (by simp [saveComponents, saveFrame, arenaComponents])).trans hi
  have hout := outer_boundary hcall hm hb
  obtain ⟨a, ha, ra, ipa, fa, countSites⟩ := count_guard_sites hs.ready hs.loaded hout hs.rip hcount
  have ma := fa.external (by simp [Component.Covers])
  have loadedA : ProgramLoaded a := by simpa only [ProgramLoaded, ma] using hs.loaded
  have frameA : MemoryWriteFrame initial a (wrapperRegions secretKeyFromBytes initial) := by
    intro address hr
    rw [ma]
    exact hs.frame address hr
  have agA := hs.agrees.trans fa
  obtain ⟨address, originalPointer, hn, hbound, hbytes, hp, hl, mp, ml⟩ := preserved_input hcall frameA
  have hi := input_size hcall
  rw [hi] at hbound hbytes ml
  have rdiA : a.regValue .rdi = initial.regValue .rdi :=
    agA.read (n := 64) (r := 7) (by simp [saveComponents, saveFrame, arenaComponents])
  have rdxA : a.regValue .rdx = initial.regValue .rdx :=
    agA.read (n := 64) (r := 2) (by simp [saveComponents, saveFrame, arenaComponents])
  obtain ⟨b, hab, rb, _, eb, load_argumentsSites⟩ :=
    load_arguments_checked (returnBoundary initial) hout _
      (_root_.Crypto.BlockRow.ignore load_argumentsRows).checked.restrict a ra
      (programText_slice (programLoaded_codeIn loadedA) 0x1a41 loadArgumentsBytes
        (by decide +kernel) (by decide +kernel))
      ⟨ipa, by rw [rdiA]; exact hp, by rw [rdxA]; exact hl⟩
  have fb : AgreesExcept [.reg 6, .reg 0, .rip] a b := by
    simpa [loadArgumentsEffect, Effect.components, Write.component, Operand.component] using eb.agrees
  have mb := fb.external (by simp [Component.Covers])
  have loadedB : ProgramLoaded b := by simpa only [ProgramLoaded, mb] using loadedA
  have hrcx : b.regValue .rsi = address := eb.writes.1.trans (rdiA ▸ mp)
  have hrax : b.regValue .rax = 32 := eb.writes.2.trans (rdxA ▸ ml)
  obtain ⟨u, hbu, ru, ipu, fu, testSites⟩ := input_guard_sites rb loadedB hout eb.rip
    (by rw [hrcx]; exact hn) hrax
  have mu := fu.external (by simp [Component.Covers])
  have loadedU : ProgramLoaded u := by simpa only [ProgramLoaded, mu] using loadedB
  obtain ⟨t, hut, rt, _, et, save_argumentsSites⟩ := save_arguments_checked (returnBoundary initial) hout _
    (_root_.Crypto.BlockRow.ignore save_argumentsRows).checked.restrict u ru
    (programText_slice (programLoaded_codeIn loadedU) 0x1a5a saveArgumentsBytes
      (by decide +kernel) (by decide +kernel)) ipu
  have ft : AgreesExcept [.reg 14, .reg 3, .rip] u t := by
    simpa [saveArgumentsEffect, Effect.components, Write.component, Operand.component] using et.agrees
  have mt := ft.external (by simp [Component.Covers])
  have loadedT : ProgramLoaded t := by simpa only [ProgramLoaded, mt] using loadedU
  have tailAgrees : AgreesExcept guardComponents s t :=
    (((fa.trans fb).trans fu).trans ft).mono (by simp [guardComponents])
  have tailMemory := tailAgrees.external (by simp [guardComponents, Component.Covers])
  have fullAgrees := hs.agrees.trans tailAgrees
  have rcxT : t.regValue .rsi = address :=
    ((ft.read (n := 64) (r := 6) (by simp)).trans
      (fu.read (n := 64) (r := 6) (by simp))).trans hrcx
  have agU := ((hs.agrees.trans fa).trans fb).trans fu
  have all : Advances (returnBoundary initial) 23 initial t := (((run.trans ha).trans hab).trans hbu).trans hut
  have incl {xs : List (BitVec 64)} (checked : xs.all (fun pc => decide (pc ∈ argumentGuardPCs)) = true) :
      ∀ pc ∈ xs, pc ∈ argumentGuardPCs := fun pc mem => of_decide_eq_true (List.all_eq_true.mp checked pc mem)
  have trace := (countSites.mono (incl rfl)).append ha
    (((_root_.Crypto.SiteTrace.ofMarked load_argumentsSites).mono (incl rfl)).append hab
      ((testSites.mono (incl rfl)).append hbu ((_root_.Crypto.SiteTrace.ofMarked save_argumentsSites).mono (incl rfl))))
  refine ⟨s, t, run, hs, trace, all, ⟨⟨23, all⟩,
    rt, loadedT, et.rip, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · exact (tailAgrees.read (n := 64) (r := 4) (by simp [guardComponents])).trans hs.rsp
  · exact et.writes.2.trans (agU.read (n := 64) (r := 1)
      (by simp [saveComponents, saveFrame, arenaComponents]))
  · exact et.writes.1.trans (agU.read (n := 64) (r := 8)
      (by simp [saveComponents, saveFrame, arenaComponents]))
  · exact rcxT.trans originalPointer.symm
  · rw [rcxT]
    exact hn
  · change (MemoryRegion.mk (t.regValue .rsi).toNat 32).Bounded
    rw [rcxT]
    exact hbound
  · change (MemoryRegion.mk (t.regValue .rsi).toNat 32).HasBytes t.external input
    rw [rcxT, mt, mu, mb]
    exact hbytes
  · simpa only [tailMemory] using hs.saved
  · simpa only [tailMemory] using hs.returnAddress
  · simpa only [List.append_assoc] using fullAgrees
  · intro addr haddr
    rw [mt, mu, mb]
    exact frameA addr haddr

theorem guards_exact [bindings : Bindings] {initial : RamState} {input : ByteArray}
    {slices : Array Input} (hb : MachineRamUnitStrideDecodable bindings initial)
    (hm : SupportedIntegerMachineState bindings.processor initial)
    (hcall : ValidCallWithSlices secretKeyFromBytes initial [input] slices) :
    ∃ t, Advances (returnBoundary initial) 23 initial t ∧ GuardedEntry initial t input := by
  obtain ⟨_, t, _, _, _, run, guarded⟩ := guards_marked hb hm hcall
  exact ⟨t, run, guarded⟩

theorem guards_correct [bindings : Bindings] {initial : RamState} {input : ByteArray}
    {slices : Array Input} (hb : MachineRamUnitStrideDecodable bindings initial)
    (hm : SupportedIntegerMachineState bindings.processor initial)
    (hcall : ValidCallWithSlices secretKeyFromBytes initial [input] slices) :
    ∃ t, GuardedEntry initial t input := by
  obtain ⟨t, _, result⟩ := guards_exact hb hm hcall
  exact ⟨t, result⟩

end P256.Proofs.SecretKeyWrapper
