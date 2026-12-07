-- Generated from the linked ECDH Convert instructions.
import ProvableZdr.Gate.CryptoBridge.Walk.SafeGcd.Forms

namespace ProvableZdr.Gate.CryptoBridge.P256Body.EcdhRegisters.Convert
open X86 X86.Helpers X86.Machine X86.UserProcess X86Proofs X86Proofs.Lift
open Proof Proof.Crypto Spec Spec.Gate Prelude LinuxUser LinuxUserProofs
attribute [local instance] bodyBindings

private theorem coordCondCarry (f : StatusFlags) : condHolds 2 f = f.CF := rfl
open InverseWalk
open scoped InverseWalk

set_option linter.unusedSimpArgs false
scoped macro "safe_pushR64_write8_none_none " eff:term:max : tactic => `(tactic| (
  apply ScalarRow.ofMatched (proc := $eff) (StackRow.register rfl rfl rfl)
  · inverse_raw_guard
  · inverse_kernel_guard
  · intro r k regs word flags
    constructor
    · simp only [atFlags, pushR64Effect, storeEffect, storeAddrAt, pushEffect, callEffect, stackTop, stackPtr, pushAddr, Operand.read, AddrMode.addr, AddrMode.reg64, coordCondCarry, condHolds_3, condHolds_4, condHolds_5, ← regs] <;> rfl
    · simp only [atFlags, pushR64Effect, storeEffect, storeAddrAt, pushEffect, callEffect, stackTop, stackPtr, pushAddr, Operand.read, AddrMode.addr, AddrMode.reg64, coordCondCarry, condHolds_3, condHolds_4, condHolds_5, ← regs] <;> rfl
    · intro f hf
      exact hf.elim
  · intro r
    apply Window.checkWrites
    repeat' constructor
    all_goals first | change 64 % 8 = 0; decide | change 64 / 8 = 8; decide | rfl))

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

scoped macro "safe_shlR64_plain0_none_none " eff:term:max : tactic => `(tactic| (
  apply ScalarRow.ofMatched (proc := $eff) (StackRow.register rfl rfl rfl)
  · inverse_raw_guard
  · inverse_kernel_guard
  · intro r k regs word flags
    constructor
    · simp only [atFlags, shlR64Effect, storeEffect, storeAddrAt, pushEffect, callEffect, stackTop, stackPtr, pushAddr, Operand.read, AddrMode.addr, AddrMode.reg64, coordCondCarry, condHolds_3, condHolds_4, condHolds_5, ← regs] <;> rfl
    · simp only [atFlags, shlR64Effect, storeEffect, storeAddrAt, pushEffect, callEffect, stackTop, stackPtr, pushAddr, Operand.read, AddrMode.addr, AddrMode.reg64, coordCondCarry, condHolds_3, condHolds_4, condHolds_5, ← regs] <;> rfl
    · intro f hf
      exact hf.elim
  · intro r
    apply Window.checkWrites
    repeat' constructor
    all_goals first | change 0 % 8 = 0; decide | change 0 / 8 = 0; decide | rfl))

scoped macro "safe_movR64Imm64_plain0_none_none " eff:term:max : tactic => `(tactic| (
  apply ScalarRow.ofMatched (proc := $eff) (StackRow.register rfl rfl rfl)
  · inverse_raw_guard
  · inverse_kernel_guard
  · intro r k regs word flags
    constructor
    · simp only [atFlags, movR64Imm64Effect, storeEffect, storeAddrAt, pushEffect, callEffect, stackTop, stackPtr, pushAddr, Operand.read, AddrMode.addr, AddrMode.reg64, coordCondCarry, condHolds_3, condHolds_4, condHolds_5, ← regs] <;> rfl
    · simp only [atFlags, movR64Imm64Effect, storeEffect, storeAddrAt, pushEffect, callEffect, stackTop, stackPtr, pushAddr, Operand.read, AddrMode.addr, AddrMode.reg64, coordCondCarry, condHolds_3, condHolds_4, condHolds_5, ← regs] <;> rfl
    · intro f hf
      exact hf.elim
  · intro r
    apply Window.checkWrites
    repeat' constructor
    all_goals first | change 0 % 8 = 0; decide | change 0 / 8 = 0; decide | rfl))

scoped macro "safe_mulR64_plain0_none_none " eff:term:max : tactic => `(tactic| (
  apply ScalarRow.ofMatched (proc := $eff) (StackRow.register rfl rfl rfl)
  · inverse_raw_guard
  · inverse_kernel_guard
  · intro r k regs word flags
    constructor
    · simp only [atFlags, mulR64Effect, storeEffect, storeAddrAt, pushEffect, callEffect, stackTop, stackPtr, pushAddr, Operand.read, AddrMode.addr, AddrMode.reg64, coordCondCarry, condHolds_3, condHolds_4, condHolds_5, ← regs] <;> rfl
    · simp only [atFlags, mulR64Effect, storeEffect, storeAddrAt, pushEffect, callEffect, stackTop, stackPtr, pushAddr, Operand.read, AddrMode.addr, AddrMode.reg64, coordCondCarry, condHolds_3, condHolds_4, condHolds_5, ← regs] <;> rfl
    · intro f hf
      exact hf.elim
  · intro r
    apply Window.checkWrites
    repeat' constructor
    all_goals first | change 0 % 8 = 0; decide | change 0 / 8 = 0; decide | rfl))

scoped macro "safe_shrR64_plain0_none_none " eff:term:max : tactic => `(tactic| (
  apply ScalarRow.ofMatched (proc := $eff) (StackRow.register rfl rfl rfl)
  · inverse_raw_guard
  · inverse_kernel_guard
  · intro r k regs word flags
    constructor
    · simp only [atFlags, shrR64Effect, storeEffect, storeAddrAt, pushEffect, callEffect, stackTop, stackPtr, pushAddr, Operand.read, AddrMode.addr, AddrMode.reg64, coordCondCarry, condHolds_3, condHolds_4, condHolds_5, ← regs] <;> rfl
    · simp only [atFlags, shrR64Effect, storeEffect, storeAddrAt, pushEffect, callEffect, stackTop, stackPtr, pushAddr, Operand.read, AddrMode.addr, AddrMode.reg64, coordCondCarry, condHolds_3, condHolds_4, condHolds_5, ← regs] <;> rfl
    · intro f hf
      exact hf.elim
  · intro r
    apply Window.checkWrites
    repeat' constructor
    all_goals first | change 0 % 8 = 0; decide | change 0 / 8 = 0; decide | rfl))

scoped macro "safe_xorR32R32_plain0_none_none " eff:term:max : tactic => `(tactic| (
  apply ScalarRow.ofMatched (proc := $eff) (StackRow.register rfl rfl rfl)
  · inverse_raw_guard
  · inverse_kernel_guard
  · intro r k regs word flags
    constructor
    · simp only [atFlags, xorR32R32Effect, storeEffect, storeAddrAt, pushEffect, callEffect, stackTop, stackPtr, pushAddr, Operand.read, AddrMode.addr, AddrMode.reg64, coordCondCarry, condHolds_3, condHolds_4, condHolds_5, ← regs] <;> rfl
    · simp only [atFlags, xorR32R32Effect, storeEffect, storeAddrAt, pushEffect, callEffect, stackTop, stackPtr, pushAddr, Operand.read, AddrMode.addr, AddrMode.reg64, coordCondCarry, condHolds_3, condHolds_4, condHolds_5, ← regs] <;> rfl
    · intro f hf
      exact hf.elim
  · intro r
    apply Window.checkWrites
    repeat' constructor
    all_goals first | change 0 % 8 = 0; decide | change 0 / 8 = 0; decide | rfl))

scoped macro "safe_addR64M64_read8_none_carry " eff:term:max addr:term : tactic => `(tactic| (
  apply ScalarRow.ofMatched (proc := $eff) (StackRow.register rfl rfl rfl)
  · inverse_raw_guard
  · inverse_kernel_guard
  · intro r k regs word flags
    change memLoad r.external (($addr : Address).eval r) 64 = memLoad k.external (($addr : Address).eval k) 64 at word
    simp only [Address.eval,AddrMode.addr,AddrMode.reg64,Operand.read,stackPtr,← regs] at word
    constructor
    · simp only [atFlags, addR64M64Effect, storeEffect, storeAddrAt, pushEffect, callEffect, stackTop, stackPtr, pushAddr, Operand.read, AddrMode.addr, AddrMode.reg64, coordCondCarry, condHolds_3, condHolds_4, condHolds_5, ← regs, ← word] <;> rfl
    · simp only [atFlags, addR64M64Effect, storeEffect, storeAddrAt, pushEffect, callEffect, stackTop, stackPtr, pushAddr, Operand.read, AddrMode.addr, AddrMode.reg64, coordCondCarry, condHolds_3, condHolds_4, condHolds_5, ← regs, ← word] <;> rfl
    · intro f hf
      have atFlag : f = .CF := hf
      subst f
      all_goals
        refine ⟨_,rfl,?_⟩
        first | rfl | simp only [Effect.flag, StatusFlags.get, StatusFlagsOutcome.get, StatusFlagsOutcome.ofStatusFlags, decSpec, atFlags, addR64M64Effect, storeEffect, storeAddrAt, pushEffect, callEffect, stackTop, stackPtr, pushAddr, Operand.read, AddrMode.addr, AddrMode.reg64, coordCondCarry, condHolds_3, condHolds_4, condHolds_5, ← regs, ← word] <;> rfl
  · intro r
    apply Window.checkWrites
    repeat' constructor
    all_goals first | change 64 % 8 = 0; decide | change 64 / 8 = 8; decide | rfl))

scoped macro "safe_setccR8_plain0_carry_none " eff:term:max : tactic => `(tactic| (
  apply ScalarRow.ofMatched (proc := $eff) (StackRow.register rfl rfl rfl)
  · inverse_raw_guard
  · inverse_kernel_guard
  · intro r k regs word flags
    have c : (StatusFlags.ofRFLAGS r.RFLAGS).CF = (StatusFlags.ofRFLAGS k.RFLAGS).CF := flags .CF rfl
    constructor
    · simp only [atFlags, setccR8Effect, storeEffect, storeAddrAt, pushEffect, callEffect, stackTop, stackPtr, pushAddr, Operand.read, AddrMode.addr, AddrMode.reg64, coordCondCarry, condHolds_3, condHolds_4, condHolds_5, ← regs, ← c] <;> rfl
    · simp only [atFlags, setccR8Effect, storeEffect, storeAddrAt, pushEffect, callEffect, stackTop, stackPtr, pushAddr, Operand.read, AddrMode.addr, AddrMode.reg64, coordCondCarry, condHolds_3, condHolds_4, condHolds_5, ← regs, ← c] <;> rfl
    · intro f hf
      exact hf.elim
  · intro r
    apply Window.checkWrites
    repeat' constructor
    all_goals first | change 0 % 8 = 0; decide | change 0 / 8 = 0; decide | rfl))

scoped macro "safe_movR64Imm32_plain0_none_none " eff:term:max : tactic => `(tactic| (
  apply ScalarRow.ofMatched (proc := $eff) (StackRow.register rfl rfl rfl)
  · inverse_raw_guard
  · inverse_kernel_guard
  · intro r k regs word flags
    constructor
    · simp only [atFlags, movR64Imm32Effect, storeEffect, storeAddrAt, pushEffect, callEffect, stackTop, stackPtr, pushAddr, Operand.read, AddrMode.addr, AddrMode.reg64, coordCondCarry, condHolds_3, condHolds_4, condHolds_5, ← regs] <;> rfl
    · simp only [atFlags, movR64Imm32Effect, storeEffect, storeAddrAt, pushEffect, callEffect, stackTop, stackPtr, pushAddr, Operand.read, AddrMode.addr, AddrMode.reg64, coordCondCarry, condHolds_3, condHolds_4, condHolds_5, ← regs] <;> rfl
    · intro f hf
      exact hf.elim
  · intro r
    apply Window.checkWrites
    repeat' constructor
    all_goals first | change 0 % 8 = 0; decide | change 0 / 8 = 0; decide | rfl))

scoped macro "safe_addR64R64_plain0_none_carry " eff:term:max : tactic => `(tactic| (
  apply ScalarRow.ofMatched (proc := $eff) (StackRow.register rfl rfl rfl)
  · inverse_raw_guard
  · inverse_kernel_guard
  · intro r k regs word flags
    constructor
    · simp only [atFlags, addR64R64Effect, storeEffect, storeAddrAt, pushEffect, callEffect, stackTop, stackPtr, pushAddr, Operand.read, AddrMode.addr, AddrMode.reg64, coordCondCarry, condHolds_3, condHolds_4, condHolds_5, ← regs] <;> rfl
    · simp only [atFlags, addR64R64Effect, storeEffect, storeAddrAt, pushEffect, callEffect, stackTop, stackPtr, pushAddr, Operand.read, AddrMode.addr, AddrMode.reg64, coordCondCarry, condHolds_3, condHolds_4, condHolds_5, ← regs] <;> rfl
    · intro f hf
      have atFlag : f = .CF := hf
      subst f
      all_goals
        refine ⟨_,rfl,?_⟩
        first | rfl | simp only [Effect.flag, StatusFlags.get, StatusFlagsOutcome.get, StatusFlagsOutcome.ofStatusFlags, decSpec, atFlags, addR64R64Effect, storeEffect, storeAddrAt, pushEffect, callEffect, stackTop, stackPtr, pushAddr, Operand.read, AddrMode.addr, AddrMode.reg64, coordCondCarry, condHolds_3, condHolds_4, condHolds_5, ← regs] <;> rfl
  · intro r
    apply Window.checkWrites
    repeat' constructor
    all_goals first | change 0 % 8 = 0; decide | change 0 / 8 = 0; decide | rfl))

scoped macro "safe_adcR64R64_plain0_carry_none " eff:term:max : tactic => `(tactic| (
  apply ScalarRow.ofMatched (proc := $eff) (StackRow.register rfl rfl rfl)
  · inverse_raw_guard
  · inverse_kernel_guard
  · intro r k regs word flags
    have c : (StatusFlags.ofRFLAGS r.RFLAGS).CF = (StatusFlags.ofRFLAGS k.RFLAGS).CF := flags .CF rfl
    constructor
    · simp only [atFlags, adcR64R64Effect, storeEffect, storeAddrAt, pushEffect, callEffect, stackTop, stackPtr, pushAddr, Operand.read, AddrMode.addr, AddrMode.reg64, coordCondCarry, condHolds_3, condHolds_4, condHolds_5, ← regs, ← c] <;> rfl
    · simp only [atFlags, adcR64R64Effect, storeEffect, storeAddrAt, pushEffect, callEffect, stackTop, stackPtr, pushAddr, Operand.read, AddrMode.addr, AddrMode.reg64, coordCondCarry, condHolds_3, condHolds_4, condHolds_5, ← regs, ← c] <;> rfl
    · intro f hf
      exact hf.elim
  · intro r
    apply Window.checkWrites
    repeat' constructor
    all_goals first | change 0 % 8 = 0; decide | change 0 / 8 = 0; decide | rfl))

scoped macro "safe_movR32Imm32_plain0_none_none " eff:term:max : tactic => `(tactic| (
  apply ScalarRow.ofMatched (proc := $eff) (StackRow.register rfl rfl rfl)
  · inverse_raw_guard
  · inverse_kernel_guard
  · intro r k regs word flags
    constructor
    · simp only [atFlags, movR32Imm32Effect, storeEffect, storeAddrAt, pushEffect, callEffect, stackTop, stackPtr, pushAddr, Operand.read, AddrMode.addr, AddrMode.reg64, coordCondCarry, condHolds_3, condHolds_4, condHolds_5, ← regs] <;> rfl
    · simp only [atFlags, movR32Imm32Effect, storeEffect, storeAddrAt, pushEffect, callEffect, stackTop, stackPtr, pushAddr, Operand.read, AddrMode.addr, AddrMode.reg64, coordCondCarry, condHolds_3, condHolds_4, condHolds_5, ← regs] <;> rfl
    · intro f hf
      exact hf.elim
  · intro r
    apply Window.checkWrites
    repeat' constructor
    all_goals first | change 0 % 8 = 0; decide | change 0 / 8 = 0; decide | rfl))

scoped macro "safe_adcR64Imm8_plain0_carry_none " eff:term:max : tactic => `(tactic| (
  apply ScalarRow.ofMatched (proc := $eff) (StackRow.register rfl rfl rfl)
  · inverse_raw_guard
  · inverse_kernel_guard
  · intro r k regs word flags
    have c : (StatusFlags.ofRFLAGS r.RFLAGS).CF = (StatusFlags.ofRFLAGS k.RFLAGS).CF := flags .CF rfl
    constructor
    · simp only [atFlags, adcR64Imm8Effect, storeEffect, storeAddrAt, pushEffect, callEffect, stackTop, stackPtr, pushAddr, Operand.read, AddrMode.addr, AddrMode.reg64, coordCondCarry, condHolds_3, condHolds_4, condHolds_5, ← regs, ← c] <;> rfl
    · simp only [atFlags, adcR64Imm8Effect, storeEffect, storeAddrAt, pushEffect, callEffect, stackTop, stackPtr, pushAddr, Operand.read, AddrMode.addr, AddrMode.reg64, coordCondCarry, condHolds_3, condHolds_4, condHolds_5, ← regs, ← c] <;> rfl
    · intro f hf
      exact hf.elim
  · intro r
    apply Window.checkWrites
    repeat' constructor
    all_goals first | change 0 % 8 = 0; decide | change 0 / 8 = 0; decide | rfl))

scoped macro "safe_adcR64R64_plain0_carry_carry " eff:term:max : tactic => `(tactic| (
  apply ScalarRow.ofMatched (proc := $eff) (StackRow.register rfl rfl rfl)
  · inverse_raw_guard
  · inverse_kernel_guard
  · intro r k regs word flags
    have c : (StatusFlags.ofRFLAGS r.RFLAGS).CF = (StatusFlags.ofRFLAGS k.RFLAGS).CF := flags .CF rfl
    constructor
    · simp only [atFlags, adcR64R64Effect, storeEffect, storeAddrAt, pushEffect, callEffect, stackTop, stackPtr, pushAddr, Operand.read, AddrMode.addr, AddrMode.reg64, coordCondCarry, condHolds_3, condHolds_4, condHolds_5, ← regs, ← c] <;> rfl
    · simp only [atFlags, adcR64R64Effect, storeEffect, storeAddrAt, pushEffect, callEffect, stackTop, stackPtr, pushAddr, Operand.read, AddrMode.addr, AddrMode.reg64, coordCondCarry, condHolds_3, condHolds_4, condHolds_5, ← regs, ← c] <;> rfl
    · intro f hf
      have atFlag : f = .CF := hf
      subst f
      all_goals
        refine ⟨_,rfl,?_⟩
        first | rfl | simp only [Effect.flag, StatusFlags.get, StatusFlagsOutcome.get, StatusFlagsOutcome.ofStatusFlags, decSpec, atFlags, adcR64R64Effect, storeEffect, storeAddrAt, pushEffect, callEffect, stackTop, stackPtr, pushAddr, Operand.read, AddrMode.addr, AddrMode.reg64, coordCondCarry, condHolds_3, condHolds_4, condHolds_5, ← regs, ← c] <;> rfl
  · intro r
    apply Window.checkWrites
    repeat' constructor
    all_goals first | change 0 % 8 = 0; decide | change 0 / 8 = 0; decide | rfl))

scoped macro "safe_adcR64Imm8_plain0_carry_carry " eff:term:max : tactic => `(tactic| (
  apply ScalarRow.ofMatched (proc := $eff) (StackRow.register rfl rfl rfl)
  · inverse_raw_guard
  · inverse_kernel_guard
  · intro r k regs word flags
    have c : (StatusFlags.ofRFLAGS r.RFLAGS).CF = (StatusFlags.ofRFLAGS k.RFLAGS).CF := flags .CF rfl
    constructor
    · simp only [atFlags, adcR64Imm8Effect, storeEffect, storeAddrAt, pushEffect, callEffect, stackTop, stackPtr, pushAddr, Operand.read, AddrMode.addr, AddrMode.reg64, coordCondCarry, condHolds_3, condHolds_4, condHolds_5, ← regs, ← c] <;> rfl
    · simp only [atFlags, adcR64Imm8Effect, storeEffect, storeAddrAt, pushEffect, callEffect, stackTop, stackPtr, pushAddr, Operand.read, AddrMode.addr, AddrMode.reg64, coordCondCarry, condHolds_3, condHolds_4, condHolds_5, ← regs, ← c] <;> rfl
    · intro f hf
      have atFlag : f = .CF := hf
      subst f
      all_goals
        refine ⟨_,rfl,?_⟩
        first | rfl | simp only [Effect.flag, StatusFlags.get, StatusFlagsOutcome.get, StatusFlagsOutcome.ofStatusFlags, decSpec, atFlags, adcR64Imm8Effect, storeEffect, storeAddrAt, pushEffect, callEffect, stackTop, stackPtr, pushAddr, Operand.read, AddrMode.addr, AddrMode.reg64, coordCondCarry, condHolds_3, condHolds_4, condHolds_5, ← regs, ← c] <;> rfl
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

scoped macro "safe_popR64_read8_none_none " eff:term:max addr:term : tactic => `(tactic| (
  apply ScalarRow.ofMatched (proc := $eff) (StackRow.register rfl rfl rfl)
  · inverse_raw_guard
  · inverse_kernel_guard
  · intro r k regs word flags
    change memLoad r.external (($addr : Address).eval r) 64 = memLoad k.external (($addr : Address).eval k) 64 at word
    simp only [Address.eval,AddrMode.addr,AddrMode.reg64,Operand.read,stackPtr,← regs] at word
    constructor
    · simp only [atFlags, popR64Effect, storeEffect, storeAddrAt, pushEffect, callEffect, stackTop, stackPtr, pushAddr, Operand.read, AddrMode.addr, AddrMode.reg64, coordCondCarry, condHolds_3, condHolds_4, condHolds_5, ← regs, ← word] <;> rfl
    · simp only [atFlags, popR64Effect, storeEffect, storeAddrAt, pushEffect, callEffect, stackTop, stackPtr, pushAddr, Operand.read, AddrMode.addr, AddrMode.reg64, coordCondCarry, condHolds_3, condHolds_4, condHolds_5, ← regs, ← word] <;> rfl
    · intro f hf
      exact hf.elim
  · intro r
    apply Window.checkWrites
    repeat' constructor
    all_goals first | change 64 % 8 = 0; decide | change 64 / 8 = 8; decide | rfl))


end ProvableZdr.Gate.CryptoBridge.P256Body.EcdhRegisters.Convert
