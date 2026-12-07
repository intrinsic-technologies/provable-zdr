-- Generated from the linked ECDH Select instructions.
import ProvableZdr.Gate.CryptoBridge.Walk.SafeGcd.Forms

namespace ProvableZdr.Gate.CryptoBridge.P256Body.EcdhRegisters.Select
open X86 X86.Helpers X86.Machine X86.UserProcess X86Proofs X86Proofs.Lift
open Proof Proof.Crypto Spec Spec.Gate Prelude LinuxUser LinuxUserProofs
attribute [local instance] bodyBindings

private theorem coordCondCarry (f : StatusFlags) : condHolds 2 f = f.CF := rfl
open InverseWalk
open scoped InverseWalk

set_option linter.unusedSimpArgs false
scoped macro "safe_subR64Imm8_plain0_none_none " eff:term:max : tactic => `(tactic| (
  apply ScalarRow.ofMatched (proc := $eff) (StackRow.register rfl rfl rfl)
  · inverse_raw_guard
  · inverse_kernel_guard
  · intro r k regs word flags
    constructor
    · simp only [atFlags, subR64Imm8Effect, storeEffect, storeAddrAt, pushEffect, callEffect, stackTop, stackPtr, pushAddr, Operand.read, AddrMode.addr, AddrMode.reg64, coordCondCarry, condHolds_3, condHolds_4, condHolds_5, ← regs] <;> rfl
    · simp only [atFlags, subR64Imm8Effect, storeEffect, storeAddrAt, pushEffect, callEffect, stackTop, stackPtr, pushAddr, Operand.read, AddrMode.addr, AddrMode.reg64, coordCondCarry, condHolds_3, condHolds_4, condHolds_5, ← regs] <;> rfl
    · intro f hf
      exact hf.elim
  · intro r
    apply Window.checkWrites
    repeat' constructor
    all_goals first | change 0 % 8 = 0; decide | change 0 / 8 = 0; decide | rfl))

scoped macro "safe_movR64R64_plain0_none_none " eff:term:max : tactic => `(tactic| (
  apply ScalarRow.ofMatched (proc := $eff) (StackRow.register rfl rfl rfl)
  · inverse_raw_guard
  · inverse_kernel_guard
  · intro r k regs word flags
    constructor
    · simp only [atFlags, movR64R64Effect, storeEffect, storeAddrAt, pushEffect, callEffect, stackTop, stackPtr, pushAddr, Operand.read, AddrMode.addr, AddrMode.reg64, coordCondCarry, condHolds_3, condHolds_4, condHolds_5, ← regs] <;> rfl
    · simp only [atFlags, movR64R64Effect, storeEffect, storeAddrAt, pushEffect, callEffect, stackTop, stackPtr, pushAddr, Operand.read, AddrMode.addr, AddrMode.reg64, coordCondCarry, condHolds_3, condHolds_4, condHolds_5, ← regs] <;> rfl
    · intro f hf
      exact hf.elim
  · intro r
    apply Window.checkWrites
    repeat' constructor
    all_goals first | change 0 % 8 = 0; decide | change 0 / 8 = 0; decide | rfl))

scoped macro "safe_movR64M64_read8_none_none " eff:term:max addr:term : tactic => `(tactic| (
  apply ScalarRow.ofMatched (proc := $eff) (StackRow.register rfl rfl rfl)
  · inverse_raw_guard
  · inverse_kernel_guard
  · intro r k regs word flags
    change memLoad r.external (($addr : Address).eval r) 64 = memLoad k.external (($addr : Address).eval k) 64 at word
    simp only [Address.eval,AddrMode.addr,AddrMode.reg64,Operand.read,stackPtr,← regs] at word
    constructor
    · simp only [atFlags, movR64M64Effect, storeEffect, storeAddrAt, pushEffect, callEffect, stackTop, stackPtr, pushAddr, Operand.read, AddrMode.addr, AddrMode.reg64, coordCondCarry, condHolds_3, condHolds_4, condHolds_5, ← regs, ← word] <;> rfl
    · simp only [atFlags, movR64M64Effect, storeEffect, storeAddrAt, pushEffect, callEffect, stackTop, stackPtr, pushAddr, Operand.read, AddrMode.addr, AddrMode.reg64, coordCondCarry, condHolds_3, condHolds_4, condHolds_5, ← regs, ← word] <;> rfl
    · intro f hf
      exact hf.elim
  · intro r
    apply Window.checkWrites
    repeat' constructor
    all_goals first | change 64 % 8 = 0; decide | change 64 / 8 = 8; decide | rfl))

scoped macro "safe_movM8R8_write1_none_none " eff:term:max : tactic => `(tactic| (
  apply ScalarRow.ofMatched (proc := $eff) (StackRow.register rfl rfl rfl)
  · inverse_raw_guard
  · inverse_kernel_guard
  · intro r k regs word flags
    constructor
    · simp only [atFlags, movM8R8Effect, storeEffect, storeAddrAt, pushEffect, callEffect, stackTop, stackPtr, pushAddr, Operand.read, AddrMode.addr, AddrMode.reg64, coordCondCarry, condHolds_3, condHolds_4, condHolds_5, ← regs] <;> rfl
    · simp only [atFlags, movM8R8Effect, storeEffect, storeAddrAt, pushEffect, callEffect, stackTop, stackPtr, pushAddr, Operand.read, AddrMode.addr, AddrMode.reg64, coordCondCarry, condHolds_3, condHolds_4, condHolds_5, ← regs] <;> rfl
    · intro f hf
      exact hf.elim
  · intro r
    apply Window.checkWrites
    repeat' constructor
    all_goals first | change 8 % 8 = 0; decide | change 8 / 8 = 1; decide | rfl))

scoped macro "safe_movzxR32M8_read1_none_none " eff:term:max addr:term : tactic => `(tactic| (
  apply ScalarRow.ofMatched (proc := $eff) (StackRow.register rfl rfl rfl)
  · inverse_raw_guard
  · inverse_kernel_guard
  · intro r k regs word flags
    change memLoad r.external (($addr : Address).eval r) 8 = memLoad k.external (($addr : Address).eval k) 8 at word
    simp only [Address.eval,AddrMode.addr,AddrMode.reg64,Operand.read,stackPtr,← regs] at word
    constructor
    · simp only [atFlags, movzxR32M8Effect, storeEffect, storeAddrAt, pushEffect, callEffect, stackTop, stackPtr, pushAddr, Operand.read, AddrMode.addr, AddrMode.reg64, coordCondCarry, condHolds_3, condHolds_4, condHolds_5, ← regs, ← word] <;> rfl
    · simp only [atFlags, movzxR32M8Effect, storeEffect, storeAddrAt, pushEffect, callEffect, stackTop, stackPtr, pushAddr, Operand.read, AddrMode.addr, AddrMode.reg64, coordCondCarry, condHolds_3, condHolds_4, condHolds_5, ← regs, ← word] <;> rfl
    · intro f hf
      exact hf.elim
  · intro r
    apply Window.checkWrites
    repeat' constructor
    all_goals first | change 8 % 8 = 0; decide | change 8 / 8 = 1; decide | rfl))

scoped macro "safe_testR8R8_plain0_none_zero " eff:term:max : tactic => `(tactic| (
  apply ScalarRow.ofMatched (proc := $eff) (StackRow.register rfl rfl rfl)
  · inverse_raw_guard
  · inverse_kernel_guard
  · intro r k regs word flags
    constructor
    · simp only [atFlags, testR8R8Effect, storeEffect, storeAddrAt, pushEffect, callEffect, stackTop, stackPtr, pushAddr, Operand.read, AddrMode.addr, AddrMode.reg64, coordCondCarry, condHolds_3, condHolds_4, condHolds_5, ← regs] <;> rfl
    · simp only [atFlags, testR8R8Effect, storeEffect, storeAddrAt, pushEffect, callEffect, stackTop, stackPtr, pushAddr, Operand.read, AddrMode.addr, AddrMode.reg64, coordCondCarry, condHolds_3, condHolds_4, condHolds_5, ← regs] <;> rfl
    · intro f hf
      have atFlag : f = .ZF := hf
      subst f
      all_goals
        refine ⟨_,rfl,?_⟩
        first | rfl | simp only [Effect.flag, StatusFlags.get, StatusFlagsOutcome.get, StatusFlagsOutcome.ofStatusFlags, decSpec, atFlags, testR8R8Effect, storeEffect, storeAddrAt, pushEffect, callEffect, stackTop, stackPtr, pushAddr, Operand.read, AddrMode.addr, AddrMode.reg64, coordCondCarry, condHolds_3, condHolds_4, condHolds_5, ← regs] <;> rfl
  · intro r
    apply Window.checkWrites
    repeat' constructor
    all_goals first | change 0 % 8 = 0; decide | change 0 / 8 = 0; decide | rfl))

scoped macro "safe_cmovR64R64_plain0_zero_none " eff:term:max : tactic => `(tactic| (
  apply ScalarRow.ofMatched (proc := $eff) (StackRow.register rfl rfl rfl)
  · inverse_raw_guard
  · inverse_kernel_guard
  · intro r k regs word flags
    have z : (StatusFlags.ofRFLAGS r.RFLAGS).ZF = (StatusFlags.ofRFLAGS k.RFLAGS).ZF := flags .ZF rfl
    constructor
    · simp only [atFlags, cmovR64R64Effect, storeEffect, storeAddrAt, pushEffect, callEffect, stackTop, stackPtr, pushAddr, Operand.read, AddrMode.addr, AddrMode.reg64, coordCondCarry, condHolds_3, condHolds_4, condHolds_5, ← regs, ← z] <;> rfl
    · simp only [atFlags, cmovR64R64Effect, storeEffect, storeAddrAt, pushEffect, callEffect, stackTop, stackPtr, pushAddr, Operand.read, AddrMode.addr, AddrMode.reg64, coordCondCarry, condHolds_3, condHolds_4, condHolds_5, ← regs, ← z] <;> rfl
    · intro f hf
      exact hf.elim
  · intro r
    apply Window.checkWrites
    repeat' constructor
    all_goals first | change 0 % 8 = 0; decide | change 0 / 8 = 0; decide | rfl))

scoped macro "safe_movM64R64_write8_none_none " eff:term:max : tactic => `(tactic| (
  apply ScalarRow.ofMatched (proc := $eff) (StackRow.register rfl rfl rfl)
  · inverse_raw_guard
  · inverse_kernel_guard
  · intro r k regs word flags
    constructor
    · simp only [atFlags, movM64R64Effect, storeEffect, storeAddrAt, pushEffect, callEffect, stackTop, stackPtr, pushAddr, Operand.read, AddrMode.addr, AddrMode.reg64, coordCondCarry, condHolds_3, condHolds_4, condHolds_5, ← regs] <;> rfl
    · simp only [atFlags, movM64R64Effect, storeEffect, storeAddrAt, pushEffect, callEffect, stackTop, stackPtr, pushAddr, Operand.read, AddrMode.addr, AddrMode.reg64, coordCondCarry, condHolds_3, condHolds_4, condHolds_5, ← regs] <;> rfl
    · intro f hf
      exact hf.elim
  · intro r
    apply Window.checkWrites
    repeat' constructor
    all_goals first | change 64 % 8 = 0; decide | change 64 / 8 = 8; decide | rfl))

scoped macro "safe_addR64Imm8_plain0_none_none " eff:term:max : tactic => `(tactic| (
  apply ScalarRow.ofMatched (proc := $eff) (StackRow.register rfl rfl rfl)
  · inverse_raw_guard
  · inverse_kernel_guard
  · intro r k regs word flags
    constructor
    · simp only [atFlags, addR64Imm8Effect, storeEffect, storeAddrAt, pushEffect, callEffect, stackTop, stackPtr, pushAddr, Operand.read, AddrMode.addr, AddrMode.reg64, coordCondCarry, condHolds_3, condHolds_4, condHolds_5, ← regs] <;> rfl
    · simp only [atFlags, addR64Imm8Effect, storeEffect, storeAddrAt, pushEffect, callEffect, stackTop, stackPtr, pushAddr, Operand.read, AddrMode.addr, AddrMode.reg64, coordCondCarry, condHolds_3, condHolds_4, condHolds_5, ← regs] <;> rfl
    · intro f hf
      exact hf.elim
  · intro r
    apply Window.checkWrites
    repeat' constructor
    all_goals first | change 0 % 8 = 0; decide | change 0 / 8 = 0; decide | rfl))


end ProvableZdr.Gate.CryptoBridge.P256Body.EcdhRegisters.Select
