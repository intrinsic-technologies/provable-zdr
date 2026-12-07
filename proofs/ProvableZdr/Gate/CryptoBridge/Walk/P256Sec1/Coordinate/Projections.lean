-- Generated from the linked coordinate Montgomery multiplier.
import ProvableZdr.Gate.CryptoBridge.Walk.SafeGcd.Forms

namespace ProvableZdr.Gate.CryptoBridge.P256Body.Sec1.Coordinate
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

scoped macro "safe_imulR64R64_plain0_none_none " eff:term:max : tactic => `(tactic| (
  apply ScalarRow.ofMatched (proc := $eff) (StackRow.register rfl rfl rfl)
  · inverse_raw_guard
  · inverse_kernel_guard
  · intro r k regs word flags
    constructor
    · simp only [atFlags, imulR64R64Effect, storeEffect, storeAddrAt, pushEffect, callEffect, stackTop, stackPtr, pushAddr, Operand.read, AddrMode.addr, AddrMode.reg64, coordCondCarry, condHolds_3, condHolds_4, condHolds_5, ← regs] <;> rfl
    · simp only [atFlags, imulR64R64Effect, storeEffect, storeAddrAt, pushEffect, callEffect, stackTop, stackPtr, pushAddr, Operand.read, AddrMode.addr, AddrMode.reg64, coordCondCarry, condHolds_3, condHolds_4, condHolds_5, ← regs] <;> rfl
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

scoped macro "safe_movR64M64_read8_carry_carry " eff:term:max addr:term : tactic => `(tactic| (
  apply ScalarRow.ofMatched (proc := $eff) (StackRow.register rfl rfl rfl)
  · inverse_raw_guard
  · inverse_kernel_guard
  · intro r k regs word flags
    have c : (StatusFlags.ofRFLAGS r.RFLAGS).CF = (StatusFlags.ofRFLAGS k.RFLAGS).CF := flags .CF rfl
    change memLoad r.external (($addr : Address).eval r) 64 = memLoad k.external (($addr : Address).eval k) 64 at word
    simp only [Address.eval,AddrMode.addr,AddrMode.reg64,Operand.read,stackPtr,← regs] at word
    constructor
    · simp only [atFlags, movR64M64Effect, storeEffect, storeAddrAt, pushEffect, callEffect, stackTop, stackPtr, pushAddr, Operand.read, AddrMode.addr, AddrMode.reg64, coordCondCarry, condHolds_3, condHolds_4, condHolds_5, ← regs, ← c, ← word] <;> rfl
    · simp only [atFlags, movR64M64Effect, storeEffect, storeAddrAt, pushEffect, callEffect, stackTop, stackPtr, pushAddr, Operand.read, AddrMode.addr, AddrMode.reg64, coordCondCarry, condHolds_3, condHolds_4, condHolds_5, ← regs, ← c, ← word] <;> rfl
    · intro f hf
      have atFlag : f = .CF := hf
      subst f
      all_goals
        refine ⟨_,rfl,?_⟩
        first | rfl | simp only [Effect.flag, StatusFlags.get, StatusFlagsOutcome.get, StatusFlagsOutcome.ofStatusFlags, decSpec, atFlags, movR64M64Effect, storeEffect, storeAddrAt, pushEffect, callEffect, stackTop, stackPtr, pushAddr, Operand.read, AddrMode.addr, AddrMode.reg64, coordCondCarry, condHolds_3, condHolds_4, condHolds_5, ← regs, ← c, ← word] <;> rfl
  · intro r
    apply Window.checkWrites
    repeat' constructor
    all_goals first | change 64 % 8 = 0; decide | change 64 / 8 = 8; decide | rfl))

scoped macro "safe_movM64R64_write8_carry_carry " eff:term:max : tactic => `(tactic| (
  apply ScalarRow.ofMatched (proc := $eff) (StackRow.register rfl rfl rfl)
  · inverse_raw_guard
  · inverse_kernel_guard
  · intro r k regs word flags
    have c : (StatusFlags.ofRFLAGS r.RFLAGS).CF = (StatusFlags.ofRFLAGS k.RFLAGS).CF := flags .CF rfl
    constructor
    · simp only [atFlags, movM64R64Effect, storeEffect, storeAddrAt, pushEffect, callEffect, stackTop, stackPtr, pushAddr, Operand.read, AddrMode.addr, AddrMode.reg64, coordCondCarry, condHolds_3, condHolds_4, condHolds_5, ← regs, ← c] <;> rfl
    · simp only [atFlags, movM64R64Effect, storeEffect, storeAddrAt, pushEffect, callEffect, stackTop, stackPtr, pushAddr, Operand.read, AddrMode.addr, AddrMode.reg64, coordCondCarry, condHolds_3, condHolds_4, condHolds_5, ← regs, ← c] <;> rfl
    · intro f hf
      have atFlag : f = .CF := hf
      subst f
      all_goals
        refine ⟨_,rfl,?_⟩
        first | rfl | simp only [Effect.flag, StatusFlags.get, StatusFlagsOutcome.get, StatusFlagsOutcome.ofStatusFlags, decSpec, atFlags, movM64R64Effect, storeEffect, storeAddrAt, pushEffect, callEffect, stackTop, stackPtr, pushAddr, Operand.read, AddrMode.addr, AddrMode.reg64, coordCondCarry, condHolds_3, condHolds_4, condHolds_5, ← regs, ← c] <;> rfl
  · intro r
    apply Window.checkWrites
    repeat' constructor
    all_goals first | change 64 % 8 = 0; decide | change 64 / 8 = 8; decide | rfl))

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

scoped macro "safe_addR8Imm8_plain0_none_carry " eff:term:max : tactic => `(tactic| (
  apply ScalarRow.ofMatched (proc := $eff) (StackRow.register rfl rfl rfl)
  · inverse_raw_guard
  · inverse_kernel_guard
  · intro r k regs word flags
    constructor
    · simp only [atFlags, addR8Imm8Effect, storeEffect, storeAddrAt, pushEffect, callEffect, stackTop, stackPtr, pushAddr, Operand.read, AddrMode.addr, AddrMode.reg64, coordCondCarry, condHolds_3, condHolds_4, condHolds_5, ← regs] <;> rfl
    · simp only [atFlags, addR8Imm8Effect, storeEffect, storeAddrAt, pushEffect, callEffect, stackTop, stackPtr, pushAddr, Operand.read, AddrMode.addr, AddrMode.reg64, coordCondCarry, condHolds_3, condHolds_4, condHolds_5, ← regs] <;> rfl
    · intro f hf
      have atFlag : f = .CF := hf
      subst f
      all_goals
        refine ⟨_,rfl,?_⟩
        first | rfl | simp only [Effect.flag, StatusFlags.get, StatusFlagsOutcome.get, StatusFlagsOutcome.ofStatusFlags, decSpec, atFlags, addR8Imm8Effect, storeEffect, storeAddrAt, pushEffect, callEffect, stackTop, stackPtr, pushAddr, Operand.read, AddrMode.addr, AddrMode.reg64, coordCondCarry, condHolds_3, condHolds_4, condHolds_5, ← regs] <;> rfl
  · intro r
    apply Window.checkWrites
    repeat' constructor
    all_goals first | change 0 % 8 = 0; decide | change 0 / 8 = 0; decide | rfl))

scoped macro "safe_setccM8_write1_carry_none " eff:term:max : tactic => `(tactic| (
  apply ScalarRow.ofMatched (proc := $eff) (StackRow.register rfl rfl rfl)
  · inverse_raw_guard
  · inverse_kernel_guard
  · intro r k regs word flags
    have c : (StatusFlags.ofRFLAGS r.RFLAGS).CF = (StatusFlags.ofRFLAGS k.RFLAGS).CF := flags .CF rfl
    constructor
    · simp only [atFlags, setccM8Effect, storeEffect, storeAddrAt, pushEffect, callEffect, stackTop, stackPtr, pushAddr, Operand.read, AddrMode.addr, AddrMode.reg64, coordCondCarry, condHolds_3, condHolds_4, condHolds_5, ← regs, ← c] <;> rfl
    · simp only [atFlags, setccM8Effect, storeEffect, storeAddrAt, pushEffect, callEffect, stackTop, stackPtr, pushAddr, Operand.read, AddrMode.addr, AddrMode.reg64, coordCondCarry, condHolds_3, condHolds_4, condHolds_5, ← regs, ← c] <;> rfl
    · intro f hf
      exact hf.elim
  · intro r
    apply Window.checkWrites
    repeat' constructor
    all_goals first | change 8 % 8 = 0; decide | change 8 / 8 = 1; decide | rfl))

scoped macro "safe_mulM64_read8_none_none " eff:term:max addr:term : tactic => `(tactic| (
  apply ScalarRow.ofMatched (proc := $eff) (StackRow.register rfl rfl rfl)
  · inverse_raw_guard
  · inverse_kernel_guard
  · intro r k regs word flags
    change memLoad r.external (($addr : Address).eval r) 64 = memLoad k.external (($addr : Address).eval k) 64 at word
    simp only [Address.eval,AddrMode.addr,AddrMode.reg64,Operand.read,stackPtr,← regs] at word
    constructor
    · simp only [atFlags, mulM64Effect, storeEffect, storeAddrAt, pushEffect, callEffect, stackTop, stackPtr, pushAddr, Operand.read, AddrMode.addr, AddrMode.reg64, coordCondCarry, condHolds_3, condHolds_4, condHolds_5, ← regs, ← word] <;> rfl
    · simp only [atFlags, mulM64Effect, storeEffect, storeAddrAt, pushEffect, callEffect, stackTop, stackPtr, pushAddr, Operand.read, AddrMode.addr, AddrMode.reg64, coordCondCarry, condHolds_3, condHolds_4, condHolds_5, ← regs, ← word] <;> rfl
    · intro f hf
      exact hf.elim
  · intro r
    apply Window.checkWrites
    repeat' constructor
    all_goals first | change 64 % 8 = 0; decide | change 64 / 8 = 8; decide | rfl))

scoped macro "safe_leaR64_plain0_none_none " eff:term:max : tactic => `(tactic| (
  apply ScalarRow.ofMatched (proc := $eff) (StackRow.register rfl rfl rfl)
  · inverse_raw_guard
  · inverse_kernel_guard
  · intro r k regs word flags
    constructor
    · simp only [atFlags, leaR64Effect, storeEffect, storeAddrAt, pushEffect, callEffect, stackTop, stackPtr, pushAddr, Operand.read, AddrMode.addr, AddrMode.reg64, coordCondCarry, condHolds_3, condHolds_4, condHolds_5, ← regs] <;> rfl
    · simp only [atFlags, leaR64Effect, storeEffect, storeAddrAt, pushEffect, callEffect, stackTop, stackPtr, pushAddr, Operand.read, AddrMode.addr, AddrMode.reg64, coordCondCarry, condHolds_3, condHolds_4, condHolds_5, ← regs] <;> rfl
    · intro f hf
      exact hf.elim
  · intro r
    apply Window.checkWrites
    repeat' constructor
    all_goals first | change 0 % 8 = 0; decide | change 0 / 8 = 0; decide | rfl))

scoped macro "safe_imulR64M64_read8_none_none " eff:term:max addr:term : tactic => `(tactic| (
  apply ScalarRow.ofMatched (proc := $eff) (StackRow.register rfl rfl rfl)
  · inverse_raw_guard
  · inverse_kernel_guard
  · intro r k regs word flags
    change memLoad r.external (($addr : Address).eval r) 64 = memLoad k.external (($addr : Address).eval k) 64 at word
    simp only [Address.eval,AddrMode.addr,AddrMode.reg64,Operand.read,stackPtr,← regs] at word
    constructor
    · simp only [atFlags, imulR64M64Effect, storeEffect, storeAddrAt, pushEffect, callEffect, stackTop, stackPtr, pushAddr, Operand.read, AddrMode.addr, AddrMode.reg64, coordCondCarry, condHolds_3, condHolds_4, condHolds_5, ← regs, ← word] <;> rfl
    · simp only [atFlags, imulR64M64Effect, storeEffect, storeAddrAt, pushEffect, callEffect, stackTop, stackPtr, pushAddr, Operand.read, AddrMode.addr, AddrMode.reg64, coordCondCarry, condHolds_3, condHolds_4, condHolds_5, ← regs, ← word] <;> rfl
    · intro f hf
      exact hf.elim
  · intro r
    apply Window.checkWrites
    repeat' constructor
    all_goals first | change 64 % 8 = 0; decide | change 64 / 8 = 8; decide | rfl))

scoped macro "safe_adcR64M64_read8_carry_carry " eff:term:max addr:term : tactic => `(tactic| (
  apply ScalarRow.ofMatched (proc := $eff) (StackRow.register rfl rfl rfl)
  · inverse_raw_guard
  · inverse_kernel_guard
  · intro r k regs word flags
    have c : (StatusFlags.ofRFLAGS r.RFLAGS).CF = (StatusFlags.ofRFLAGS k.RFLAGS).CF := flags .CF rfl
    change memLoad r.external (($addr : Address).eval r) 64 = memLoad k.external (($addr : Address).eval k) 64 at word
    simp only [Address.eval,AddrMode.addr,AddrMode.reg64,Operand.read,stackPtr,← regs] at word
    constructor
    · simp only [atFlags, adcR64M64Effect, storeEffect, storeAddrAt, pushEffect, callEffect, stackTop, stackPtr, pushAddr, Operand.read, AddrMode.addr, AddrMode.reg64, coordCondCarry, condHolds_3, condHolds_4, condHolds_5, ← regs, ← c, ← word] <;> rfl
    · simp only [atFlags, adcR64M64Effect, storeEffect, storeAddrAt, pushEffect, callEffect, stackTop, stackPtr, pushAddr, Operand.read, AddrMode.addr, AddrMode.reg64, coordCondCarry, condHolds_3, condHolds_4, condHolds_5, ← regs, ← c, ← word] <;> rfl
    · intro f hf
      have atFlag : f = .CF := hf
      subst f
      all_goals
        refine ⟨_,rfl,?_⟩
        first | rfl | simp only [Effect.flag, StatusFlags.get, StatusFlagsOutcome.get, StatusFlagsOutcome.ofStatusFlags, decSpec, atFlags, adcR64M64Effect, storeEffect, storeAddrAt, pushEffect, callEffect, stackTop, stackPtr, pushAddr, Operand.read, AddrMode.addr, AddrMode.reg64, coordCondCarry, condHolds_3, condHolds_4, condHolds_5, ← regs, ← c, ← word] <;> rfl
  · intro r
    apply Window.checkWrites
    repeat' constructor
    all_goals first | change 64 % 8 = 0; decide | change 64 / 8 = 8; decide | rfl))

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

scoped macro "safe_movzxR32M8_read1_carry_carry " eff:term:max addr:term : tactic => `(tactic| (
  apply ScalarRow.ofMatched (proc := $eff) (StackRow.register rfl rfl rfl)
  · inverse_raw_guard
  · inverse_kernel_guard
  · intro r k regs word flags
    have c : (StatusFlags.ofRFLAGS r.RFLAGS).CF = (StatusFlags.ofRFLAGS k.RFLAGS).CF := flags .CF rfl
    change memLoad r.external (($addr : Address).eval r) 8 = memLoad k.external (($addr : Address).eval k) 8 at word
    simp only [Address.eval,AddrMode.addr,AddrMode.reg64,Operand.read,stackPtr,← regs] at word
    constructor
    · simp only [atFlags, movzxR32M8Effect, storeEffect, storeAddrAt, pushEffect, callEffect, stackTop, stackPtr, pushAddr, Operand.read, AddrMode.addr, AddrMode.reg64, coordCondCarry, condHolds_3, condHolds_4, condHolds_5, ← regs, ← c, ← word] <;> rfl
    · simp only [atFlags, movzxR32M8Effect, storeEffect, storeAddrAt, pushEffect, callEffect, stackTop, stackPtr, pushAddr, Operand.read, AddrMode.addr, AddrMode.reg64, coordCondCarry, condHolds_3, condHolds_4, condHolds_5, ← regs, ← c, ← word] <;> rfl
    · intro f hf
      have atFlag : f = .CF := hf
      subst f
      all_goals
        refine ⟨_,rfl,?_⟩
        first | rfl | simp only [Effect.flag, StatusFlags.get, StatusFlagsOutcome.get, StatusFlagsOutcome.ofStatusFlags, decSpec, atFlags, movzxR32M8Effect, storeEffect, storeAddrAt, pushEffect, callEffect, stackTop, stackPtr, pushAddr, Operand.read, AddrMode.addr, AddrMode.reg64, coordCondCarry, condHolds_3, condHolds_4, condHolds_5, ← regs, ← c, ← word] <;> rfl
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

scoped macro "safe_setccM8_write1_carry_carry " eff:term:max : tactic => `(tactic| (
  apply ScalarRow.ofMatched (proc := $eff) (StackRow.register rfl rfl rfl)
  · inverse_raw_guard
  · inverse_kernel_guard
  · intro r k regs word flags
    have c : (StatusFlags.ofRFLAGS r.RFLAGS).CF = (StatusFlags.ofRFLAGS k.RFLAGS).CF := flags .CF rfl
    constructor
    · simp only [atFlags, setccM8Effect, storeEffect, storeAddrAt, pushEffect, callEffect, stackTop, stackPtr, pushAddr, Operand.read, AddrMode.addr, AddrMode.reg64, coordCondCarry, condHolds_3, condHolds_4, condHolds_5, ← regs, ← c] <;> rfl
    · simp only [atFlags, setccM8Effect, storeEffect, storeAddrAt, pushEffect, callEffect, stackTop, stackPtr, pushAddr, Operand.read, AddrMode.addr, AddrMode.reg64, coordCondCarry, condHolds_3, condHolds_4, condHolds_5, ← regs, ← c] <;> rfl
    · intro f hf
      have atFlag : f = .CF := hf
      subst f
      all_goals
        refine ⟨_,rfl,?_⟩
        first | rfl | simp only [Effect.flag, StatusFlags.get, StatusFlagsOutcome.get, StatusFlagsOutcome.ofStatusFlags, decSpec, atFlags, setccM8Effect, storeEffect, storeAddrAt, pushEffect, callEffect, stackTop, stackPtr, pushAddr, Operand.read, AddrMode.addr, AddrMode.reg64, coordCondCarry, condHolds_3, condHolds_4, condHolds_5, ← regs, ← c] <;> rfl
  · intro r
    apply Window.checkWrites
    repeat' constructor
    all_goals first | change 8 % 8 = 0; decide | change 8 / 8 = 1; decide | rfl))

scoped macro "safe_movR64R64_plain0_carry_carry " eff:term:max : tactic => `(tactic| (
  apply ScalarRow.ofMatched (proc := $eff) (StackRow.register rfl rfl rfl)
  · inverse_raw_guard
  · inverse_kernel_guard
  · intro r k regs word flags
    have c : (StatusFlags.ofRFLAGS r.RFLAGS).CF = (StatusFlags.ofRFLAGS k.RFLAGS).CF := flags .CF rfl
    constructor
    · simp only [atFlags, movR64R64Effect, storeEffect, storeAddrAt, pushEffect, callEffect, stackTop, stackPtr, pushAddr, Operand.read, AddrMode.addr, AddrMode.reg64, coordCondCarry, condHolds_3, condHolds_4, condHolds_5, ← regs, ← c] <;> rfl
    · simp only [atFlags, movR64R64Effect, storeEffect, storeAddrAt, pushEffect, callEffect, stackTop, stackPtr, pushAddr, Operand.read, AddrMode.addr, AddrMode.reg64, coordCondCarry, condHolds_3, condHolds_4, condHolds_5, ← regs, ← c] <;> rfl
    · intro f hf
      have atFlag : f = .CF := hf
      subst f
      all_goals
        refine ⟨_,rfl,?_⟩
        first | rfl | simp only [Effect.flag, StatusFlags.get, StatusFlagsOutcome.get, StatusFlagsOutcome.ofStatusFlags, decSpec, atFlags, movR64R64Effect, storeEffect, storeAddrAt, pushEffect, callEffect, stackTop, stackPtr, pushAddr, Operand.read, AddrMode.addr, AddrMode.reg64, coordCondCarry, condHolds_3, condHolds_4, condHolds_5, ← regs, ← c] <;> rfl
  · intro r
    apply Window.checkWrites
    repeat' constructor
    all_goals first | change 0 % 8 = 0; decide | change 0 / 8 = 0; decide | rfl))

scoped macro "safe_subR64R64_plain0_none_none " eff:term:max : tactic => `(tactic| (
  apply ScalarRow.ofMatched (proc := $eff) (StackRow.register rfl rfl rfl)
  · inverse_raw_guard
  · inverse_kernel_guard
  · intro r k regs word flags
    constructor
    · simp only [atFlags, subR64R64Effect, storeEffect, storeAddrAt, pushEffect, callEffect, stackTop, stackPtr, pushAddr, Operand.read, AddrMode.addr, AddrMode.reg64, coordCondCarry, condHolds_3, condHolds_4, condHolds_5, ← regs] <;> rfl
    · simp only [atFlags, subR64R64Effect, storeEffect, storeAddrAt, pushEffect, callEffect, stackTop, stackPtr, pushAddr, Operand.read, AddrMode.addr, AddrMode.reg64, coordCondCarry, condHolds_3, condHolds_4, condHolds_5, ← regs] <;> rfl
    · intro f hf
      exact hf.elim
  · intro r
    apply Window.checkWrites
    repeat' constructor
    all_goals first | change 0 % 8 = 0; decide | change 0 / 8 = 0; decide | rfl))

scoped macro "safe_notR64_plain0_none_none " eff:term:max : tactic => `(tactic| (
  apply ScalarRow.ofMatched (proc := $eff) (StackRow.register rfl rfl rfl)
  · inverse_raw_guard
  · inverse_kernel_guard
  · intro r k regs word flags
    constructor
    · simp only [atFlags, notR64Effect, storeEffect, storeAddrAt, pushEffect, callEffect, stackTop, stackPtr, pushAddr, Operand.read, AddrMode.addr, AddrMode.reg64, coordCondCarry, condHolds_3, condHolds_4, condHolds_5, ← regs] <;> rfl
    · simp only [atFlags, notR64Effect, storeEffect, storeAddrAt, pushEffect, callEffect, stackTop, stackPtr, pushAddr, Operand.read, AddrMode.addr, AddrMode.reg64, coordCondCarry, condHolds_3, condHolds_4, condHolds_5, ← regs] <;> rfl
    · intro f hf
      exact hf.elim
  · intro r
    apply Window.checkWrites
    repeat' constructor
    all_goals first | change 0 % 8 = 0; decide | change 0 / 8 = 0; decide | rfl))

scoped macro "safe_andR64R64_plain0_none_none " eff:term:max : tactic => `(tactic| (
  apply ScalarRow.ofMatched (proc := $eff) (StackRow.register rfl rfl rfl)
  · inverse_raw_guard
  · inverse_kernel_guard
  · intro r k regs word flags
    constructor
    · simp only [atFlags, andR64R64Effect, storeEffect, storeAddrAt, pushEffect, callEffect, stackTop, stackPtr, pushAddr, Operand.read, AddrMode.addr, AddrMode.reg64, coordCondCarry, condHolds_3, condHolds_4, condHolds_5, ← regs] <;> rfl
    · simp only [atFlags, andR64R64Effect, storeEffect, storeAddrAt, pushEffect, callEffect, stackTop, stackPtr, pushAddr, Operand.read, AddrMode.addr, AddrMode.reg64, coordCondCarry, condHolds_3, condHolds_4, condHolds_5, ← regs] <;> rfl
    · intro f hf
      exact hf.elim
  · intro r
    apply Window.checkWrites
    repeat' constructor
    all_goals first | change 0 % 8 = 0; decide | change 0 / 8 = 0; decide | rfl))

scoped macro "safe_orR64R64_plain0_none_none " eff:term:max : tactic => `(tactic| (
  apply ScalarRow.ofMatched (proc := $eff) (StackRow.register rfl rfl rfl)
  · inverse_raw_guard
  · inverse_kernel_guard
  · intro r k regs word flags
    constructor
    · simp only [atFlags, orR64R64Effect, storeEffect, storeAddrAt, pushEffect, callEffect, stackTop, stackPtr, pushAddr, Operand.read, AddrMode.addr, AddrMode.reg64, coordCondCarry, condHolds_3, condHolds_4, condHolds_5, ← regs] <;> rfl
    · simp only [atFlags, orR64R64Effect, storeEffect, storeAddrAt, pushEffect, callEffect, stackTop, stackPtr, pushAddr, Operand.read, AddrMode.addr, AddrMode.reg64, coordCondCarry, condHolds_3, condHolds_4, condHolds_5, ← regs] <;> rfl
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

scoped macro "safe_subR64M64_read8_none_none " eff:term:max addr:term : tactic => `(tactic| (
  apply ScalarRow.ofMatched (proc := $eff) (StackRow.register rfl rfl rfl)
  · inverse_raw_guard
  · inverse_kernel_guard
  · intro r k regs word flags
    change memLoad r.external (($addr : Address).eval r) 64 = memLoad k.external (($addr : Address).eval k) 64 at word
    simp only [Address.eval,AddrMode.addr,AddrMode.reg64,Operand.read,stackPtr,← regs] at word
    constructor
    · simp only [atFlags, subR64M64Effect, storeEffect, storeAddrAt, pushEffect, callEffect, stackTop, stackPtr, pushAddr, Operand.read, AddrMode.addr, AddrMode.reg64, coordCondCarry, condHolds_3, condHolds_4, condHolds_5, ← regs, ← word] <;> rfl
    · simp only [atFlags, subR64M64Effect, storeEffect, storeAddrAt, pushEffect, callEffect, stackTop, stackPtr, pushAddr, Operand.read, AddrMode.addr, AddrMode.reg64, coordCondCarry, condHolds_3, condHolds_4, condHolds_5, ← regs, ← word] <;> rfl
    · intro f hf
      exact hf.elim
  · intro r
    apply Window.checkWrites
    repeat' constructor
    all_goals first | change 64 % 8 = 0; decide | change 64 / 8 = 8; decide | rfl))

scoped macro "safe_sarR64_plain0_none_none " eff:term:max : tactic => `(tactic| (
  apply ScalarRow.ofMatched (proc := $eff) (StackRow.register rfl rfl rfl)
  · inverse_raw_guard
  · inverse_kernel_guard
  · intro r k regs word flags
    constructor
    · simp only [atFlags, sarR64Effect, storeEffect, storeAddrAt, pushEffect, callEffect, stackTop, stackPtr, pushAddr, Operand.read, AddrMode.addr, AddrMode.reg64, coordCondCarry, condHolds_3, condHolds_4, condHolds_5, ← regs] <;> rfl
    · simp only [atFlags, sarR64Effect, storeEffect, storeAddrAt, pushEffect, callEffect, stackTop, stackPtr, pushAddr, Operand.read, AddrMode.addr, AddrMode.reg64, coordCondCarry, condHolds_3, condHolds_4, condHolds_5, ← regs] <;> rfl
    · intro f hf
      exact hf.elim
  · intro r
    apply Window.checkWrites
    repeat' constructor
    all_goals first | change 0 % 8 = 0; decide | change 0 / 8 = 0; decide | rfl))

scoped macro "safe_addR64R64_plain0_none_none " eff:term:max : tactic => `(tactic| (
  apply ScalarRow.ofMatched (proc := $eff) (StackRow.register rfl rfl rfl)
  · inverse_raw_guard
  · inverse_kernel_guard
  · intro r k regs word flags
    constructor
    · simp only [atFlags, addR64R64Effect, storeEffect, storeAddrAt, pushEffect, callEffect, stackTop, stackPtr, pushAddr, Operand.read, AddrMode.addr, AddrMode.reg64, coordCondCarry, condHolds_3, condHolds_4, condHolds_5, ← regs] <;> rfl
    · simp only [atFlags, addR64R64Effect, storeEffect, storeAddrAt, pushEffect, callEffect, stackTop, stackPtr, pushAddr, Operand.read, AddrMode.addr, AddrMode.reg64, coordCondCarry, condHolds_3, condHolds_4, condHolds_5, ← regs] <;> rfl
    · intro f hf
      exact hf.elim
  · intro r
    apply Window.checkWrites
    repeat' constructor
    all_goals first | change 0 % 8 = 0; decide | change 0 / 8 = 0; decide | rfl))

scoped macro "safe_testR64R64_plain0_none_zero " eff:term:max : tactic => `(tactic| (
  apply ScalarRow.ofMatched (proc := $eff) (StackRow.register rfl rfl rfl)
  · inverse_raw_guard
  · inverse_kernel_guard
  · intro r k regs word flags
    constructor
    · simp only [atFlags, testR64R64Effect, storeEffect, storeAddrAt, pushEffect, callEffect, stackTop, stackPtr, pushAddr, Operand.read, AddrMode.addr, AddrMode.reg64, coordCondCarry, condHolds_3, condHolds_4, condHolds_5, ← regs] <;> rfl
    · simp only [atFlags, testR64R64Effect, storeEffect, storeAddrAt, pushEffect, callEffect, stackTop, stackPtr, pushAddr, Operand.read, AddrMode.addr, AddrMode.reg64, coordCondCarry, condHolds_3, condHolds_4, condHolds_5, ← regs] <;> rfl
    · intro f hf
      have atFlag : f = .ZF := hf
      subst f
      all_goals
        refine ⟨_,rfl,?_⟩
        first | rfl | simp only [Effect.flag, StatusFlags.get, StatusFlagsOutcome.get, StatusFlagsOutcome.ofStatusFlags, decSpec, atFlags, testR64R64Effect, storeEffect, storeAddrAt, pushEffect, callEffect, stackTop, stackPtr, pushAddr, Operand.read, AddrMode.addr, AddrMode.reg64, coordCondCarry, condHolds_3, condHolds_4, condHolds_5, ← regs] <;> rfl
  · intro r
    apply Window.checkWrites
    repeat' constructor
    all_goals first | change 0 % 8 = 0; decide | change 0 / 8 = 0; decide | rfl))

scoped macro "safe_setccR8_plain0_zero_none " eff:term:max : tactic => `(tactic| (
  apply ScalarRow.ofMatched (proc := $eff) (StackRow.register rfl rfl rfl)
  · inverse_raw_guard
  · inverse_kernel_guard
  · intro r k regs word flags
    have z : (StatusFlags.ofRFLAGS r.RFLAGS).ZF = (StatusFlags.ofRFLAGS k.RFLAGS).ZF := flags .ZF rfl
    constructor
    · simp only [atFlags, setccR8Effect, storeEffect, storeAddrAt, pushEffect, callEffect, stackTop, stackPtr, pushAddr, Operand.read, AddrMode.addr, AddrMode.reg64, coordCondCarry, condHolds_3, condHolds_4, condHolds_5, ← regs, ← z] <;> rfl
    · simp only [atFlags, setccR8Effect, storeEffect, storeAddrAt, pushEffect, callEffect, stackTop, stackPtr, pushAddr, Operand.read, AddrMode.addr, AddrMode.reg64, coordCondCarry, condHolds_3, condHolds_4, condHolds_5, ← regs, ← z] <;> rfl
    · intro f hf
      exact hf.elim
  · intro r
    apply Window.checkWrites
    repeat' constructor
    all_goals first | change 0 % 8 = 0; decide | change 0 / 8 = 0; decide | rfl))

scoped macro "safe_andR8R8_plain0_none_none " eff:term:max : tactic => `(tactic| (
  apply ScalarRow.ofMatched (proc := $eff) (StackRow.register rfl rfl rfl)
  · inverse_raw_guard
  · inverse_kernel_guard
  · intro r k regs word flags
    constructor
    · simp only [atFlags, andR8R8Effect, storeEffect, storeAddrAt, pushEffect, callEffect, stackTop, stackPtr, pushAddr, Operand.read, AddrMode.addr, AddrMode.reg64, coordCondCarry, condHolds_3, condHolds_4, condHolds_5, ← regs] <;> rfl
    · simp only [atFlags, andR8R8Effect, storeEffect, storeAddrAt, pushEffect, callEffect, stackTop, stackPtr, pushAddr, Operand.read, AddrMode.addr, AddrMode.reg64, coordCondCarry, condHolds_3, condHolds_4, condHolds_5, ← regs] <;> rfl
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

scoped macro "safe_decR64_plain0_none_none " eff:term:max : tactic => `(tactic| (
  apply ScalarRow.ofMatched (proc := $eff) (StackRow.register rfl rfl rfl)
  · inverse_raw_guard
  · inverse_kernel_guard
  · intro r k regs word flags
    constructor
    · simp only [atFlags, decR64Effect, storeEffect, storeAddrAt, pushEffect, callEffect, stackTop, stackPtr, pushAddr, Operand.read, AddrMode.addr, AddrMode.reg64, coordCondCarry, condHolds_3, condHolds_4, condHolds_5, ← regs] <;> rfl
    · simp only [atFlags, decR64Effect, storeEffect, storeAddrAt, pushEffect, callEffect, stackTop, stackPtr, pushAddr, Operand.read, AddrMode.addr, AddrMode.reg64, coordCondCarry, condHolds_3, condHolds_4, condHolds_5, ← regs] <;> rfl
    · intro f hf
      exact hf.elim
  · intro r
    apply Window.checkWrites
    repeat' constructor
    all_goals first | change 0 % 8 = 0; decide | change 0 / 8 = 0; decide | rfl))

scoped macro "safe_addM8Imm8_write1_none_carry " eff:term:max addr:term : tactic => `(tactic| (
  apply ScalarRow.ofMatched (proc := $eff) (StackRow.register rfl rfl rfl)
  · intro r ip h; exact ⟨ip,h,h.mem⟩
  · intro k ip h time pf
    letI := Platform.Profile.bindings time
    letI : Translate_Linear_To_Physical.Semantics KernelData := ⟨LinuxUser.Machine.Platform.translate (pageFaultPresent := pf)⟩
    letI : Handle_Vectored_Event.Semantics KernelData := ⟨LinuxUser.Machine.Platform.deliver⟩
    letI := memoryModel time pf
    letI := dataModel time pf
    exact ⟨ip,⟨h.1,h.2,trivial⟩,h.2⟩
  · intro r k regs word flags
    change memLoad r.external (($addr : Address).eval r) 8 = memLoad k.external (($addr : Address).eval k) 8 at word
    simp only [Address.eval,AddrMode.addr,AddrMode.reg64,Operand.read,stackPtr,← regs] at word
    constructor
    · simp only [atFlags, addM8Imm8Effect, storeEffect, storeAddrAt, pushEffect, callEffect, stackTop, stackPtr, pushAddr, Operand.read, AddrMode.addr, AddrMode.reg64, coordCondCarry, condHolds_3, condHolds_4, condHolds_5, ← regs, ← word] <;> rfl
    · simp only [atFlags, addM8Imm8Effect, storeEffect, storeAddrAt, pushEffect, callEffect, stackTop, stackPtr, pushAddr, Operand.read, AddrMode.addr, AddrMode.reg64, coordCondCarry, condHolds_3, condHolds_4, condHolds_5, ← regs, ← word] <;> rfl
    · intro f hf
      have atFlag : f = .CF := hf
      subst f
      all_goals
        refine ⟨_,rfl,?_⟩
        first | rfl | simp only [Effect.flag, StatusFlags.get, StatusFlagsOutcome.get, StatusFlagsOutcome.ofStatusFlags, decSpec, atFlags, addM8Imm8Effect, storeEffect, storeAddrAt, pushEffect, callEffect, stackTop, stackPtr, pushAddr, Operand.read, AddrMode.addr, AddrMode.reg64, coordCondCarry, condHolds_3, condHolds_4, condHolds_5, ← regs, ← word] <;> rfl
  · intro r
    apply Window.checkWrites
    repeat' constructor
    all_goals first | change 8 % 8 = 0; decide | change 8 / 8 = 1; decide | rfl))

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

scoped macro "safe_xorR64R64_plain0_none_none " eff:term:max : tactic => `(tactic| (
  apply ScalarRow.ofMatched (proc := $eff) (StackRow.register rfl rfl rfl)
  · inverse_raw_guard
  · inverse_kernel_guard
  · intro r k regs word flags
    constructor
    · simp only [atFlags, xorR64R64Effect, storeEffect, storeAddrAt, pushEffect, callEffect, stackTop, stackPtr, pushAddr, Operand.read, AddrMode.addr, AddrMode.reg64, coordCondCarry, condHolds_3, condHolds_4, condHolds_5, ← regs] <;> rfl
    · simp only [atFlags, xorR64R64Effect, storeEffect, storeAddrAt, pushEffect, callEffect, stackTop, stackPtr, pushAddr, Operand.read, AddrMode.addr, AddrMode.reg64, coordCondCarry, condHolds_3, condHolds_4, condHolds_5, ← regs] <;> rfl
    · intro f hf
      exact hf.elim
  · intro r
    apply Window.checkWrites
    repeat' constructor
    all_goals first | change 0 % 8 = 0; decide | change 0 / 8 = 0; decide | rfl))

scoped macro "safe_negR64_plain0_none_none " eff:term:max : tactic => `(tactic| (
  apply ScalarRow.ofMatched (proc := $eff) (StackRow.register rfl rfl rfl)
  · inverse_raw_guard
  · inverse_kernel_guard
  · intro r k regs word flags
    constructor
    · simp only [atFlags, negR64Effect, storeEffect, storeAddrAt, pushEffect, callEffect, stackTop, stackPtr, pushAddr, Operand.read, AddrMode.addr, AddrMode.reg64, coordCondCarry, condHolds_3, condHolds_4, condHolds_5, ← regs] <;> rfl
    · simp only [atFlags, negR64Effect, storeEffect, storeAddrAt, pushEffect, callEffect, stackTop, stackPtr, pushAddr, Operand.read, AddrMode.addr, AddrMode.reg64, coordCondCarry, condHolds_3, condHolds_4, condHolds_5, ← regs] <;> rfl
    · intro f hf
      exact hf.elim
  · intro r
    apply Window.checkWrites
    repeat' constructor
    all_goals first | change 0 % 8 = 0; decide | change 0 / 8 = 0; decide | rfl))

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


end ProvableZdr.Gate.CryptoBridge.P256Body.Sec1.Coordinate
