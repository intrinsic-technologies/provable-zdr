import Hkdf.Proofs.Common.Pad.Model
import Hkdf.Proofs.ExpandFromPrk.StartHash
import Hkdf.Proofs.ExpandFromPrk.HashSetup
import X86Proofs.Instructions.Nop.Triple

set_option autoImplicit false
namespace Hkdf.Proofs.ExpandFromPrk
open Hkdf.Spec.Program Hkdf.Proofs.Program Hkdf.Proofs.Common Hkdf.Proofs.Common.Machine
open Hkdf.Proofs.Common.CallFrame Hkdf.Proofs.Common.StackSlots
open Prelude X86 X86.Machine X86.UserProcess X86Proofs

theorem outerPadObserved [Bindings] {initial s : RamState} {block : ByteArray}
    (stack : Stack.Valid initial 2648) (avoid : (Stack.region initial 2648).Avoids
      (fun a => InProgram a ∨ InPageTables a))
    (running : Running initial s) (args : Arguments initial s)
    (outside : ¬ InProgram (returnBoundary initial).rip) (rsp : stackPtr s = slot initial 376)
    (rip : s.RIP = 0x200012ea) (iv : padIV s)
    (stored : (slotRegion initial 192 64).HasBytes s.external (HMAC.xorPad block 0x36)) :
    ∃ u t, Advances (returnBoundary initial) 2 s u ∧
      Pad.Pre .v1012f0 (returnBoundary initial) u (slot initial 192) (HMAC.xorPad block 0x36) ∧
      Advances (returnBoundary initial) 112 u t ∧ Running initial t ∧ Arguments initial t ∧ stackPtr t = slot initial 376 ∧
      t.RIP = 0x2000131a ∧ padIV t ∧ MemoryWriteFrame s t #v[slotRegion initial 192 64] ∧
      (slotRegion initial 192 64).HasBytes t.external (HMAC.xorPad block 0x5c) := by
  let pointer := slot initial 192
  obtain ⟨u, enter, readyU, machineU, loadedU, ripU, index, entered, memory⟩ :=
    ExtractCaller.PadEntry.mov_eax_three_nop (offset := 0x12ea) (padding := [0x90])
      (nop_effect_step (σ := Ram) 0x200012ef) (supportedMachine_readyToStep running.machine)
      running.machine running.loaded outside rip (by decide) (by decide +kernel) (by decide +kernel)
  have readable : MemReadable u pointer 64 :=
    stack_readable stack (fun a ha => entered.grow a (running.allocated a ha)) (by decide) (by decide)
  have conditions : Pad.Pre .v1012f0 (returnBoundary initial) u pointer (HMAC.xorPad block 0x36) := {
    machine := machineU, loaded := loadedU, directionFlag := entered.directionFlagClear (by simp) running.directionFlag,
    outside := outside, rip := ripU, index := index,
    base := by
      have spU : stackPtr u = slot initial 376 := (entered.read (n := 64) (r := 4) (by simp)).trans rsp
      change pointer = stackPtr u + 184
      rw [spU]
      exact (slot_add initial (offset := 376) (delta := 184) (by decide)).symm
    bytes := by rw [memory]; exact stored
    writable := ⟨⟨readable.low,readable.mem⟩, ?_, ?_⟩ }
  case refine_1 =>
    apply tables_of_not_reserved (by decide) readable.low
    intro i hi hp
    exact avoid (pointer + BitVec.ofNat 64 i) (stackRegion_contains_sub stack.2.2.1
      (offset := 192) (len := 64) (by decide) (by decide) ⟨i,hi,rfl⟩) (.inr hp)
  case refine_2 =>
    intro pair isCode i hi same
    apply avoid (pointer + BitVec.ofNat 64 i) (stackRegion_contains_sub stack.2.2.1 (offset := 192) (len := 64)
      (by decide) (by decide) ⟨i,hi,rfl⟩)
    exact .inl ⟨pair.2, by simpa only [← same, Prod.eta] using isCode⟩
  obtain ⟨t,loop,readyT,pc,_,loopFrame,output⟩ := Pad.contract_exact conditions readyU outside
  have frame := Pad.agrees_trans (entered.mono (by simp [Pad.components])) loopFrame
  obtain ⟨runT,argsT,spT,footprint⟩ := keepPad stack avoid running args (enter.trans loop) readyT frame
  obtain ⟨v3,v2,v1,v0⟩ := iv
  have keep (r : BitVec 5) (h : .reg r ∉ Pad.components pointer) := frame.read (n := 64) (r := r) h
  have pad := Pad.xorPad_inner_to_outer block
  exact ⟨u,t,enter,conditions,loop,runT,argsT,spT.trans rsp,pc,
    ⟨(keep 13 (by simp [Pad.components])).trans v3,(keep 5 (by simp [Pad.components])).trans v2,
     (keep 3 (by simp [Pad.components])).trans v1,(keep 14 (by simp [Pad.components])).trans v0⟩,
    footprint, pad ▸ output⟩
theorem outerPad [Bindings] {initial s : RamState} {block : ByteArray}
    (stack : Stack.Valid initial 2648) (avoid : (Stack.region initial 2648).Avoids
      (fun a => InProgram a ∨ InPageTables a))
    (running : Running initial s) (args : Arguments initial s)
    (outside : ¬ InProgram (returnBoundary initial).rip) (rsp : stackPtr s = slot initial 376)
    (rip : s.RIP = 0x200012ea) (iv : padIV s)
    (stored : (slotRegion initial 192 64).HasBytes s.external (HMAC.xorPad block 0x36)) :
    ∃ t, Running initial t ∧ Arguments initial t ∧ stackPtr t = slot initial 376 ∧
      t.RIP = 0x2000131a ∧ padIV t ∧ MemoryWriteFrame s t #v[slotRegion initial 192 64] ∧
      (slotRegion initial 192 64).HasBytes t.external (HMAC.xorPad block 0x5c) := by
  obtain ⟨_,t,_,_,_,post⟩ := outerPadObserved stack avoid running args outside rsp rip iv stored
  exact ⟨t,post⟩

end Hkdf.Proofs.ExpandFromPrk
