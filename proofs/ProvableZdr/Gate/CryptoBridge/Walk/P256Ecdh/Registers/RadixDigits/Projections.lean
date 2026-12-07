-- Generated from the linked ECDH RadixDigits instructions.
import ProvableZdr.Gate.CryptoBridge.Walk.SafeGcd.Forms

namespace ProvableZdr.Gate.CryptoBridge.P256Body.EcdhRegisters.RadixDigits
open X86 X86.Helpers X86.Machine X86.UserProcess X86Proofs X86Proofs.Lift
open Proof Proof.Crypto Spec Spec.Gate Prelude LinuxUser LinuxUserProofs
attribute [local instance] bodyBindings

private theorem coordCondCarry (f : StatusFlags) : condHolds 2 f = f.CF := rfl
open InverseWalk
open scoped InverseWalk

set_option linter.unusedSimpArgs false
scoped macro "safe_leaR32_plain0_none_none " eff:term:max : tactic => `(tactic| (
  apply ScalarRow.ofMatched (proc := $eff) (StackRow.register rfl rfl rfl)
  · inverse_raw_guard
  · inverse_kernel_guard
  · intro r k regs word flags
    constructor
    · simp only [atFlags, leaR32Effect, storeEffect, storeAddrAt, pushEffect, callEffect, stackTop, stackPtr, pushAddr, Operand.read, AddrMode.addr, AddrMode.reg64, coordCondCarry, condHolds_3, condHolds_4, condHolds_5, ← regs] <;> rfl
    · simp only [atFlags, leaR32Effect, storeEffect, storeAddrAt, pushEffect, callEffect, stackTop, stackPtr, pushAddr, Operand.read, AddrMode.addr, AddrMode.reg64, coordCondCarry, condHolds_3, condHolds_4, condHolds_5, ← regs] <;> rfl
    · intro f hf
      exact hf.elim
  · intro r
    apply Window.checkWrites
    repeat' constructor
    all_goals first | change 0 % 8 = 0; decide | change 0 / 8 = 0; decide | rfl))

scoped macro "safe_movR32R32_plain0_none_none " eff:term:max : tactic => `(tactic| (
  apply ScalarRow.ofMatched (proc := $eff) (StackRow.register rfl rfl rfl)
  · inverse_raw_guard
  · inverse_kernel_guard
  · intro r k regs word flags
    constructor
    · simp only [atFlags, movR32R32Effect, storeEffect, storeAddrAt, pushEffect, callEffect, stackTop, stackPtr, pushAddr, Operand.read, AddrMode.addr, AddrMode.reg64, coordCondCarry, condHolds_3, condHolds_4, condHolds_5, ← regs] <;> rfl
    · simp only [atFlags, movR32R32Effect, storeEffect, storeAddrAt, pushEffect, callEffect, stackTop, stackPtr, pushAddr, Operand.read, AddrMode.addr, AddrMode.reg64, coordCondCarry, condHolds_3, condHolds_4, condHolds_5, ← regs] <;> rfl
    · intro f hf
      exact hf.elim
  · intro r
    apply Window.checkWrites
    repeat' constructor
    all_goals first | change 0 % 8 = 0; decide | change 0 / 8 = 0; decide | rfl))

scoped macro "safe_andR8Imm8_plain0_none_none " eff:term:max : tactic => `(tactic| (
  apply ScalarRow.ofMatched (proc := $eff) (StackRow.register rfl rfl rfl)
  · inverse_raw_guard
  · inverse_kernel_guard
  · intro r k regs word flags
    constructor
    · simp only [atFlags, andR8Imm8Effect, storeEffect, storeAddrAt, pushEffect, callEffect, stackTop, stackPtr, pushAddr, Operand.read, AddrMode.addr, AddrMode.reg64, coordCondCarry, condHolds_3, condHolds_4, condHolds_5, ← regs] <;> rfl
    · simp only [atFlags, andR8Imm8Effect, storeEffect, storeAddrAt, pushEffect, callEffect, stackTop, stackPtr, pushAddr, Operand.read, AddrMode.addr, AddrMode.reg64, coordCondCarry, condHolds_3, condHolds_4, condHolds_5, ← regs] <;> rfl
    · intro f hf
      exact hf.elim
  · intro r
    apply Window.checkWrites
    repeat' constructor
    all_goals first | change 0 % 8 = 0; decide | change 0 / 8 = 0; decide | rfl))

scoped macro "safe_subR8R8_plain0_none_none " eff:term:max : tactic => `(tactic| (
  apply ScalarRow.ofMatched (proc := $eff) (StackRow.register rfl rfl rfl)
  · inverse_raw_guard
  · inverse_kernel_guard
  · intro r k regs word flags
    constructor
    · simp only [atFlags, subR8R8Effect, storeEffect, storeAddrAt, pushEffect, callEffect, stackTop, stackPtr, pushAddr, Operand.read, AddrMode.addr, AddrMode.reg64, coordCondCarry, condHolds_3, condHolds_4, condHolds_5, ← regs] <;> rfl
    · simp only [atFlags, subR8R8Effect, storeEffect, storeAddrAt, pushEffect, callEffect, stackTop, stackPtr, pushAddr, Operand.read, AddrMode.addr, AddrMode.reg64, coordCondCarry, condHolds_3, condHolds_4, condHolds_5, ← regs] <;> rfl
    · intro f hf
      exact hf.elim
  · intro r
    apply Window.checkWrites
    repeat' constructor
    all_goals first | change 0 % 8 = 0; decide | change 0 / 8 = 0; decide | rfl))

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

scoped macro "safe_sarR8_plain0_none_none " eff:term:max : tactic => `(tactic| (
  apply ScalarRow.ofMatched (proc := $eff) (StackRow.register rfl rfl rfl)
  · inverse_raw_guard
  · inverse_kernel_guard
  · intro r k regs word flags
    constructor
    · simp only [atFlags, sarR8Effect, storeEffect, storeAddrAt, pushEffect, callEffect, stackTop, stackPtr, pushAddr, Operand.read, AddrMode.addr, AddrMode.reg64, coordCondCarry, condHolds_3, condHolds_4, condHolds_5, ← regs] <;> rfl
    · simp only [atFlags, sarR8Effect, storeEffect, storeAddrAt, pushEffect, callEffect, stackTop, stackPtr, pushAddr, Operand.read, AddrMode.addr, AddrMode.reg64, coordCondCarry, condHolds_3, condHolds_4, condHolds_5, ← regs] <;> rfl
    · intro f hf
      exact hf.elim
  · intro r
    apply Window.checkWrites
    repeat' constructor
    all_goals first | change 0 % 8 = 0; decide | change 0 / 8 = 0; decide | rfl))

scoped macro "safe_addR8M8_read1_none_none " eff:term:max addr:term : tactic => `(tactic| (
  apply ScalarRow.ofMatched (proc := $eff) (StackRow.register rfl rfl rfl)
  · inverse_raw_guard
  · inverse_kernel_guard
  · intro r k regs word flags
    change memLoad r.external (($addr : Address).eval r) 8 = memLoad k.external (($addr : Address).eval k) 8 at word
    simp only [Address.eval,AddrMode.addr,AddrMode.reg64,Operand.read,stackPtr,← regs] at word
    constructor
    · simp only [atFlags, addR8M8Effect, storeEffect, storeAddrAt, pushEffect, callEffect, stackTop, stackPtr, pushAddr, Operand.read, AddrMode.addr, AddrMode.reg64, coordCondCarry, condHolds_3, condHolds_4, condHolds_5, ← regs, ← word] <;> rfl
    · simp only [atFlags, addR8M8Effect, storeEffect, storeAddrAt, pushEffect, callEffect, stackTop, stackPtr, pushAddr, Operand.read, AddrMode.addr, AddrMode.reg64, coordCondCarry, condHolds_3, condHolds_4, condHolds_5, ← regs, ← word] <;> rfl
    · intro f hf
      exact hf.elim
  · intro r
    apply Window.checkWrites
    repeat' constructor
    all_goals first | change 8 % 8 = 0; decide | change 8 / 8 = 1; decide | rfl))


end ProvableZdr.Gate.CryptoBridge.P256Body.EcdhRegisters.RadixDigits
