-- Generated from the measured P-256 SafeGcd routines.
import ProvableZdr.Gate.CryptoBridge.Walk.SafeGcd.Forms

namespace ProvableZdr.Gate.CryptoBridge.P256Body.InverseWalk
open X86 X86.Helpers X86.Machine X86.UserProcess X86Proofs X86Proofs.Lift
open Proof Proof.Crypto Spec Spec.Gate Prelude LinuxUser LinuxUserProofs
attribute [local instance] bodyBindings

set_option linter.unusedSimpArgs false
scoped macro "safe_pushR64_write8_none_none " eff:term:max : tactic => `(tactic| (
  apply ScalarRow.ofMatched (proc := $eff) (StackRow.register rfl rfl rfl)
  · inverse_raw_guard
  · inverse_kernel_guard
  · intro r k regs word flags
    constructor
    · simp only [atFlags, pushR64Effect, storeEffect, storeAddrAt, pushEffect, callEffect, stackTop, stackPtr, pushAddr, Operand.read, AddrMode.addr, AddrMode.reg64, condHolds_3, condHolds_4, condHolds_5, ← regs] <;> rfl
    · simp only [atFlags, pushR64Effect, storeEffect, storeAddrAt, pushEffect, callEffect, stackTop, stackPtr, pushAddr, Operand.read, AddrMode.addr, AddrMode.reg64, condHolds_3, condHolds_4, condHolds_5, ← regs] <;> rfl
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
    · simp only [atFlags, subR64Imm8Effect, storeEffect, storeAddrAt, pushEffect, callEffect, stackTop, stackPtr, pushAddr, Operand.read, AddrMode.addr, AddrMode.reg64, condHolds_3, condHolds_4, condHolds_5, ← regs] <;> rfl
    · simp only [atFlags, subR64Imm8Effect, storeEffect, storeAddrAt, pushEffect, callEffect, stackTop, stackPtr, pushAddr, Operand.read, AddrMode.addr, AddrMode.reg64, condHolds_3, condHolds_4, condHolds_5, ← regs] <;> rfl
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
    · simp only [atFlags, movR64R64Effect, storeEffect, storeAddrAt, pushEffect, callEffect, stackTop, stackPtr, pushAddr, Operand.read, AddrMode.addr, AddrMode.reg64, condHolds_3, condHolds_4, condHolds_5, ← regs] <;> rfl
    · simp only [atFlags, movR64R64Effect, storeEffect, storeAddrAt, pushEffect, callEffect, stackTop, stackPtr, pushAddr, Operand.read, AddrMode.addr, AddrMode.reg64, condHolds_3, condHolds_4, condHolds_5, ← regs] <;> rfl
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
    · simp only [atFlags, shrR64Effect, storeEffect, storeAddrAt, pushEffect, callEffect, stackTop, stackPtr, pushAddr, Operand.read, AddrMode.addr, AddrMode.reg64, condHolds_3, condHolds_4, condHolds_5, ← regs] <;> rfl
    · simp only [atFlags, shrR64Effect, storeEffect, storeAddrAt, pushEffect, callEffect, stackTop, stackPtr, pushAddr, Operand.read, AddrMode.addr, AddrMode.reg64, condHolds_3, condHolds_4, condHolds_5, ← regs] <;> rfl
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
    · simp only [atFlags, movM64R64Effect, storeEffect, storeAddrAt, pushEffect, callEffect, stackTop, stackPtr, pushAddr, Operand.read, AddrMode.addr, AddrMode.reg64, condHolds_3, condHolds_4, condHolds_5, ← regs] <;> rfl
    · simp only [atFlags, movM64R64Effect, storeEffect, storeAddrAt, pushEffect, callEffect, stackTop, stackPtr, pushAddr, Operand.read, AddrMode.addr, AddrMode.reg64, condHolds_3, condHolds_4, condHolds_5, ← regs] <;> rfl
    · intro f hf
      exact hf.elim
  · intro r
    apply Window.checkWrites
    repeat' constructor
    all_goals first | change 64 % 8 = 0; decide | change 64 / 8 = 8; decide | rfl))

scoped macro "safe_negR64_plain0_none_none " eff:term:max : tactic => `(tactic| (
  apply ScalarRow.ofMatched (proc := $eff) (StackRow.register rfl rfl rfl)
  · inverse_raw_guard
  · inverse_kernel_guard
  · intro r k regs word flags
    constructor
    · simp only [atFlags, negR64Effect, storeEffect, storeAddrAt, pushEffect, callEffect, stackTop, stackPtr, pushAddr, Operand.read, AddrMode.addr, AddrMode.reg64, condHolds_3, condHolds_4, condHolds_5, ← regs] <;> rfl
    · simp only [atFlags, negR64Effect, storeEffect, storeAddrAt, pushEffect, callEffect, stackTop, stackPtr, pushAddr, Operand.read, AddrMode.addr, AddrMode.reg64, condHolds_3, condHolds_4, condHolds_5, ← regs] <;> rfl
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
    · simp only [atFlags, movM8R8Effect, storeEffect, storeAddrAt, pushEffect, callEffect, stackTop, stackPtr, pushAddr, Operand.read, AddrMode.addr, AddrMode.reg64, condHolds_3, condHolds_4, condHolds_5, ← regs] <;> rfl
    · simp only [atFlags, movM8R8Effect, storeEffect, storeAddrAt, pushEffect, callEffect, stackTop, stackPtr, pushAddr, Operand.read, AddrMode.addr, AddrMode.reg64, condHolds_3, condHolds_4, condHolds_5, ← regs] <;> rfl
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
    · simp only [atFlags, movzxR32M8Effect, storeEffect, storeAddrAt, pushEffect, callEffect, stackTop, stackPtr, pushAddr, Operand.read, AddrMode.addr, AddrMode.reg64, condHolds_3, condHolds_4, condHolds_5, ← regs, ← word] <;> rfl
    · simp only [atFlags, movzxR32M8Effect, storeEffect, storeAddrAt, pushEffect, callEffect, stackTop, stackPtr, pushAddr, Operand.read, AddrMode.addr, AddrMode.reg64, condHolds_3, condHolds_4, condHolds_5, ← regs, ← word] <;> rfl
    · intro f hf
      exact hf.elim
  · intro r
    apply Window.checkWrites
    repeat' constructor
    all_goals first | change 8 % 8 = 0; decide | change 8 / 8 = 1; decide | rfl))

scoped macro "safe_xorR64R64_plain0_none_none " eff:term:max : tactic => `(tactic| (
  apply ScalarRow.ofMatched (proc := $eff) (StackRow.register rfl rfl rfl)
  · inverse_raw_guard
  · inverse_kernel_guard
  · intro r k regs word flags
    constructor
    · simp only [atFlags, xorR64R64Effect, storeEffect, storeAddrAt, pushEffect, callEffect, stackTop, stackPtr, pushAddr, Operand.read, AddrMode.addr, AddrMode.reg64, condHolds_3, condHolds_4, condHolds_5, ← regs] <;> rfl
    · simp only [atFlags, xorR64R64Effect, storeEffect, storeAddrAt, pushEffect, callEffect, stackTop, stackPtr, pushAddr, Operand.read, AddrMode.addr, AddrMode.reg64, condHolds_3, condHolds_4, condHolds_5, ← regs] <;> rfl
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
    · simp only [atFlags, andR64R64Effect, storeEffect, storeAddrAt, pushEffect, callEffect, stackTop, stackPtr, pushAddr, Operand.read, AddrMode.addr, AddrMode.reg64, condHolds_3, condHolds_4, condHolds_5, ← regs] <;> rfl
    · simp only [atFlags, andR64R64Effect, storeEffect, storeAddrAt, pushEffect, callEffect, stackTop, stackPtr, pushAddr, Operand.read, AddrMode.addr, AddrMode.reg64, condHolds_3, condHolds_4, condHolds_5, ← regs] <;> rfl
    · intro f hf
      exact hf.elim
  · intro r
    apply Window.checkWrites
    repeat' constructor
    all_goals first | change 0 % 8 = 0; decide | change 0 / 8 = 0; decide | rfl))

scoped macro "safe_mulM64_read8_none_none " eff:term:max addr:term : tactic => `(tactic| (
  apply ScalarRow.ofMatched (proc := $eff) (StackRow.register rfl rfl rfl)
  · inverse_raw_guard
  · inverse_kernel_guard
  · intro r k regs word flags
    change memLoad r.external (($addr : Address).eval r) 64 = memLoad k.external (($addr : Address).eval k) 64 at word
    simp only [Address.eval,AddrMode.addr,AddrMode.reg64,Operand.read,stackPtr,← regs] at word
    constructor
    · simp only [atFlags, mulM64Effect, storeEffect, storeAddrAt, pushEffect, callEffect, stackTop, stackPtr, pushAddr, Operand.read, AddrMode.addr, AddrMode.reg64, condHolds_3, condHolds_4, condHolds_5, ← regs, ← word] <;> rfl
    · simp only [atFlags, mulM64Effect, storeEffect, storeAddrAt, pushEffect, callEffect, stackTop, stackPtr, pushAddr, Operand.read, AddrMode.addr, AddrMode.reg64, condHolds_3, condHolds_4, condHolds_5, ← regs, ← word] <;> rfl
    · intro f hf
      exact hf.elim
  · intro r
    apply Window.checkWrites
    repeat' constructor
    all_goals first | change 64 % 8 = 0; decide | change 64 / 8 = 8; decide | rfl))

scoped macro "safe_addR64R64_plain0_none_carry " eff:term:max : tactic => `(tactic| (
  apply ScalarRow.ofMatched (proc := $eff) (StackRow.register rfl rfl rfl)
  · inverse_raw_guard
  · inverse_kernel_guard
  · intro r k regs word flags
    constructor
    · simp only [atFlags, addR64R64Effect, storeEffect, storeAddrAt, pushEffect, callEffect, stackTop, stackPtr, pushAddr, Operand.read, AddrMode.addr, AddrMode.reg64, condHolds_3, condHolds_4, condHolds_5, ← regs] <;> rfl
    · simp only [atFlags, addR64R64Effect, storeEffect, storeAddrAt, pushEffect, callEffect, stackTop, stackPtr, pushAddr, Operand.read, AddrMode.addr, AddrMode.reg64, condHolds_3, condHolds_4, condHolds_5, ← regs] <;> rfl
    · intro f hf
      have atFlag : f = .CF := hf
      subst f
      all_goals
        refine ⟨_,rfl,?_⟩
        first | rfl | simp only [Effect.flag, StatusFlags.get, StatusFlagsOutcome.get, StatusFlagsOutcome.ofStatusFlags, decSpec, atFlags, addR64R64Effect, storeEffect, storeAddrAt, pushEffect, callEffect, stackTop, stackPtr, pushAddr, Operand.read, AddrMode.addr, AddrMode.reg64, condHolds_3, condHolds_4, condHolds_5, ← regs] <;> rfl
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
    · simp only [atFlags, adcR64R64Effect, storeEffect, storeAddrAt, pushEffect, callEffect, stackTop, stackPtr, pushAddr, Operand.read, AddrMode.addr, AddrMode.reg64, condHolds_3, condHolds_4, condHolds_5, ← regs, ← c] <;> rfl
    · simp only [atFlags, adcR64R64Effect, storeEffect, storeAddrAt, pushEffect, callEffect, stackTop, stackPtr, pushAddr, Operand.read, AddrMode.addr, AddrMode.reg64, condHolds_3, condHolds_4, condHolds_5, ← regs, ← c] <;> rfl
    · intro f hf
      have atFlag : f = .CF := hf
      subst f
      all_goals
        refine ⟨_,rfl,?_⟩
        first | rfl | simp only [Effect.flag, StatusFlags.get, StatusFlagsOutcome.get, StatusFlagsOutcome.ofStatusFlags, decSpec, atFlags, adcR64R64Effect, storeEffect, storeAddrAt, pushEffect, callEffect, stackTop, stackPtr, pushAddr, Operand.read, AddrMode.addr, AddrMode.reg64, condHolds_3, condHolds_4, condHolds_5, ← regs, ← c] <;> rfl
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
    · simp only [atFlags, adcR64Imm8Effect, storeEffect, storeAddrAt, pushEffect, callEffect, stackTop, stackPtr, pushAddr, Operand.read, AddrMode.addr, AddrMode.reg64, condHolds_3, condHolds_4, condHolds_5, ← regs, ← c] <;> rfl
    · simp only [atFlags, adcR64Imm8Effect, storeEffect, storeAddrAt, pushEffect, callEffect, stackTop, stackPtr, pushAddr, Operand.read, AddrMode.addr, AddrMode.reg64, condHolds_3, condHolds_4, condHolds_5, ← regs, ← c] <;> rfl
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
    · simp only [atFlags, movR64M64Effect, storeEffect, storeAddrAt, pushEffect, callEffect, stackTop, stackPtr, pushAddr, Operand.read, AddrMode.addr, AddrMode.reg64, condHolds_3, condHolds_4, condHolds_5, ← regs, ← word] <;> rfl
    · simp only [atFlags, movR64M64Effect, storeEffect, storeAddrAt, pushEffect, callEffect, stackTop, stackPtr, pushAddr, Operand.read, AddrMode.addr, AddrMode.reg64, condHolds_3, condHolds_4, condHolds_5, ← regs, ← word] <;> rfl
    · intro f hf
      exact hf.elim
  · intro r
    apply Window.checkWrites
    repeat' constructor
    all_goals first | change 64 % 8 = 0; decide | change 64 / 8 = 8; decide | rfl))

scoped macro "safe_xorR8M8_read1_none_none " eff:term:max addr:term : tactic => `(tactic| (
  apply ScalarRow.ofMatched (proc := $eff) (StackRow.register rfl rfl rfl)
  · inverse_raw_guard
  · inverse_kernel_guard
  · intro r k regs word flags
    change memLoad r.external (($addr : Address).eval r) 8 = memLoad k.external (($addr : Address).eval k) 8 at word
    simp only [Address.eval,AddrMode.addr,AddrMode.reg64,Operand.read,stackPtr,← regs] at word
    constructor
    · simp only [atFlags, xorR8M8Effect, storeEffect, storeAddrAt, pushEffect, callEffect, stackTop, stackPtr, pushAddr, Operand.read, AddrMode.addr, AddrMode.reg64, condHolds_3, condHolds_4, condHolds_5, ← regs, ← word] <;> rfl
    · simp only [atFlags, xorR8M8Effect, storeEffect, storeAddrAt, pushEffect, callEffect, stackTop, stackPtr, pushAddr, Operand.read, AddrMode.addr, AddrMode.reg64, condHolds_3, condHolds_4, condHolds_5, ← regs, ← word] <;> rfl
    · intro f hf
      exact hf.elim
  · intro r
    apply Window.checkWrites
    repeat' constructor
    all_goals first | change 8 % 8 = 0; decide | change 8 / 8 = 1; decide | rfl))

scoped macro "safe_addR64M64_read8_none_carry " eff:term:max addr:term : tactic => `(tactic| (
  apply ScalarRow.ofMatched (proc := $eff) (StackRow.register rfl rfl rfl)
  · inverse_raw_guard
  · inverse_kernel_guard
  · intro r k regs word flags
    change memLoad r.external (($addr : Address).eval r) 64 = memLoad k.external (($addr : Address).eval k) 64 at word
    simp only [Address.eval,AddrMode.addr,AddrMode.reg64,Operand.read,stackPtr,← regs] at word
    constructor
    · simp only [atFlags, addR64M64Effect, storeEffect, storeAddrAt, pushEffect, callEffect, stackTop, stackPtr, pushAddr, Operand.read, AddrMode.addr, AddrMode.reg64, condHolds_3, condHolds_4, condHolds_5, ← regs, ← word] <;> rfl
    · simp only [atFlags, addR64M64Effect, storeEffect, storeAddrAt, pushEffect, callEffect, stackTop, stackPtr, pushAddr, Operand.read, AddrMode.addr, AddrMode.reg64, condHolds_3, condHolds_4, condHolds_5, ← regs, ← word] <;> rfl
    · intro f hf
      have atFlag : f = .CF := hf
      subst f
      all_goals
        refine ⟨_,rfl,?_⟩
        first | rfl | simp only [Effect.flag, StatusFlags.get, StatusFlagsOutcome.get, StatusFlagsOutcome.ofStatusFlags, decSpec, atFlags, addR64M64Effect, storeEffect, storeAddrAt, pushEffect, callEffect, stackTop, stackPtr, pushAddr, Operand.read, AddrMode.addr, AddrMode.reg64, condHolds_3, condHolds_4, condHolds_5, ← regs, ← word] <;> rfl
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
    · simp only [atFlags, adcR64M64Effect, storeEffect, storeAddrAt, pushEffect, callEffect, stackTop, stackPtr, pushAddr, Operand.read, AddrMode.addr, AddrMode.reg64, condHolds_3, condHolds_4, condHolds_5, ← regs, ← c, ← word] <;> rfl
    · simp only [atFlags, adcR64M64Effect, storeEffect, storeAddrAt, pushEffect, callEffect, stackTop, stackPtr, pushAddr, Operand.read, AddrMode.addr, AddrMode.reg64, condHolds_3, condHolds_4, condHolds_5, ← regs, ← c, ← word] <;> rfl
    · intro f hf
      have atFlag : f = .CF := hf
      subst f
      all_goals
        refine ⟨_,rfl,?_⟩
        first | rfl | simp only [Effect.flag, StatusFlags.get, StatusFlagsOutcome.get, StatusFlagsOutcome.ofStatusFlags, decSpec, atFlags, adcR64M64Effect, storeEffect, storeAddrAt, pushEffect, callEffect, stackTop, stackPtr, pushAddr, Operand.read, AddrMode.addr, AddrMode.reg64, condHolds_3, condHolds_4, condHolds_5, ← regs, ← c, ← word] <;> rfl
  · intro r
    apply Window.checkWrites
    repeat' constructor
    all_goals first | change 64 % 8 = 0; decide | change 64 / 8 = 8; decide | rfl))

scoped macro "safe_movR64R64_plain0_carry_carry " eff:term:max : tactic => `(tactic| (
  apply ScalarRow.ofMatched (proc := $eff) (StackRow.register rfl rfl rfl)
  · inverse_raw_guard
  · inverse_kernel_guard
  · intro r k regs word flags
    have c : (StatusFlags.ofRFLAGS r.RFLAGS).CF = (StatusFlags.ofRFLAGS k.RFLAGS).CF := flags .CF rfl
    constructor
    · simp only [atFlags, movR64R64Effect, storeEffect, storeAddrAt, pushEffect, callEffect, stackTop, stackPtr, pushAddr, Operand.read, AddrMode.addr, AddrMode.reg64, condHolds_3, condHolds_4, condHolds_5, ← regs, ← c] <;> rfl
    · simp only [atFlags, movR64R64Effect, storeEffect, storeAddrAt, pushEffect, callEffect, stackTop, stackPtr, pushAddr, Operand.read, AddrMode.addr, AddrMode.reg64, condHolds_3, condHolds_4, condHolds_5, ← regs, ← c] <;> rfl
    · intro f hf
      have atFlag : f = .CF := hf
      subst f
      all_goals
        refine ⟨_,rfl,?_⟩
        first | rfl | simp only [Effect.flag, StatusFlags.get, StatusFlagsOutcome.get, StatusFlagsOutcome.ofStatusFlags, decSpec, atFlags, movR64R64Effect, storeEffect, storeAddrAt, pushEffect, callEffect, stackTop, stackPtr, pushAddr, Operand.read, AddrMode.addr, AddrMode.reg64, condHolds_3, condHolds_4, condHolds_5, ← regs, ← c] <;> rfl
  · intro r
    apply Window.checkWrites
    repeat' constructor
    all_goals first | change 0 % 8 = 0; decide | change 0 / 8 = 0; decide | rfl))

scoped macro "safe_movM64R64_write8_carry_carry " eff:term:max : tactic => `(tactic| (
  apply ScalarRow.ofMatched (proc := $eff) (StackRow.register rfl rfl rfl)
  · inverse_raw_guard
  · inverse_kernel_guard
  · intro r k regs word flags
    have c : (StatusFlags.ofRFLAGS r.RFLAGS).CF = (StatusFlags.ofRFLAGS k.RFLAGS).CF := flags .CF rfl
    constructor
    · simp only [atFlags, movM64R64Effect, storeEffect, storeAddrAt, pushEffect, callEffect, stackTop, stackPtr, pushAddr, Operand.read, AddrMode.addr, AddrMode.reg64, condHolds_3, condHolds_4, condHolds_5, ← regs, ← c] <;> rfl
    · simp only [atFlags, movM64R64Effect, storeEffect, storeAddrAt, pushEffect, callEffect, stackTop, stackPtr, pushAddr, Operand.read, AddrMode.addr, AddrMode.reg64, condHolds_3, condHolds_4, condHolds_5, ← regs, ← c] <;> rfl
    · intro f hf
      have atFlag : f = .CF := hf
      subst f
      all_goals
        refine ⟨_,rfl,?_⟩
        first | rfl | simp only [Effect.flag, StatusFlags.get, StatusFlagsOutcome.get, StatusFlagsOutcome.ofStatusFlags, decSpec, atFlags, movM64R64Effect, storeEffect, storeAddrAt, pushEffect, callEffect, stackTop, stackPtr, pushAddr, Operand.read, AddrMode.addr, AddrMode.reg64, condHolds_3, condHolds_4, condHolds_5, ← regs, ← c] <;> rfl
  · intro r
    apply Window.checkWrites
    repeat' constructor
    all_goals first | change 64 % 8 = 0; decide | change 64 / 8 = 8; decide | rfl))

scoped macro "safe_movR32R32_plain0_none_none " eff:term:max : tactic => `(tactic| (
  apply ScalarRow.ofMatched (proc := $eff) (StackRow.register rfl rfl rfl)
  · inverse_raw_guard
  · inverse_kernel_guard
  · intro r k regs word flags
    constructor
    · simp only [atFlags, movR32R32Effect, storeEffect, storeAddrAt, pushEffect, callEffect, stackTop, stackPtr, pushAddr, Operand.read, AddrMode.addr, AddrMode.reg64, condHolds_3, condHolds_4, condHolds_5, ← regs] <;> rfl
    · simp only [atFlags, movR32R32Effect, storeEffect, storeAddrAt, pushEffect, callEffect, stackTop, stackPtr, pushAddr, Operand.read, AddrMode.addr, AddrMode.reg64, condHolds_3, condHolds_4, condHolds_5, ← regs] <;> rfl
    · intro f hf
      exact hf.elim
  · intro r
    apply Window.checkWrites
    repeat' constructor
    all_goals first | change 0 % 8 = 0; decide | change 0 / 8 = 0; decide | rfl))

scoped macro "safe_xorR8R8_plain0_none_none " eff:term:max : tactic => `(tactic| (
  apply ScalarRow.ofMatched (proc := $eff) (StackRow.register rfl rfl rfl)
  · inverse_raw_guard
  · inverse_kernel_guard
  · intro r k regs word flags
    constructor
    · simp only [atFlags, xorR8R8Effect, storeEffect, storeAddrAt, pushEffect, callEffect, stackTop, stackPtr, pushAddr, Operand.read, AddrMode.addr, AddrMode.reg64, condHolds_3, condHolds_4, condHolds_5, ← regs] <;> rfl
    · simp only [atFlags, xorR8R8Effect, storeEffect, storeAddrAt, pushEffect, callEffect, stackTop, stackPtr, pushAddr, Operand.read, AddrMode.addr, AddrMode.reg64, condHolds_3, condHolds_4, condHolds_5, ← regs] <;> rfl
    · intro f hf
      exact hf.elim
  · intro r
    apply Window.checkWrites
    repeat' constructor
    all_goals first | change 0 % 8 = 0; decide | change 0 / 8 = 0; decide | rfl))

scoped macro "safe_xorR8Imm8_plain0_none_none " eff:term:max : tactic => `(tactic| (
  apply ScalarRow.ofMatched (proc := $eff) (StackRow.register rfl rfl rfl)
  · inverse_raw_guard
  · inverse_kernel_guard
  · intro r k regs word flags
    constructor
    · simp only [atFlags, xorR8Imm8Effect, storeEffect, storeAddrAt, pushEffect, callEffect, stackTop, stackPtr, pushAddr, Operand.read, AddrMode.addr, AddrMode.reg64, condHolds_3, condHolds_4, condHolds_5, ← regs] <;> rfl
    · simp only [atFlags, xorR8Imm8Effect, storeEffect, storeAddrAt, pushEffect, callEffect, stackTop, stackPtr, pushAddr, Operand.read, AddrMode.addr, AddrMode.reg64, condHolds_3, condHolds_4, condHolds_5, ← regs] <;> rfl
    · intro f hf
      exact hf.elim
  · intro r
    apply Window.checkWrites
    repeat' constructor
    all_goals first | change 0 % 8 = 0; decide | change 0 / 8 = 0; decide | rfl))

scoped macro "safe_negR64_plain0_none_carry " eff:term:max : tactic => `(tactic| (
  apply ScalarRow.ofMatched (proc := $eff) (StackRow.register rfl rfl rfl)
  · inverse_raw_guard
  · inverse_kernel_guard
  · intro r k regs word flags
    constructor
    · simp only [atFlags, negR64Effect, storeEffect, storeAddrAt, pushEffect, callEffect, stackTop, stackPtr, pushAddr, Operand.read, AddrMode.addr, AddrMode.reg64, condHolds_3, condHolds_4, condHolds_5, ← regs] <;> rfl
    · simp only [atFlags, negR64Effect, storeEffect, storeAddrAt, pushEffect, callEffect, stackTop, stackPtr, pushAddr, Operand.read, AddrMode.addr, AddrMode.reg64, condHolds_3, condHolds_4, condHolds_5, ← regs] <;> rfl
    · intro f hf
      have atFlag : f = .CF := hf
      subst f
      all_goals
        refine ⟨_,rfl,?_⟩
        first | rfl | simp only [Effect.flag, StatusFlags.get, StatusFlagsOutcome.get, StatusFlagsOutcome.ofStatusFlags, decSpec, atFlags, negR64Effect, storeEffect, storeAddrAt, pushEffect, callEffect, stackTop, stackPtr, pushAddr, Operand.read, AddrMode.addr, AddrMode.reg64, condHolds_3, condHolds_4, condHolds_5, ← regs] <;> rfl
  · intro r
    apply Window.checkWrites
    repeat' constructor
    all_goals first | change 0 % 8 = 0; decide | change 0 / 8 = 0; decide | rfl))

scoped macro "safe_movR32Imm32_plain0_carry_carry " eff:term:max : tactic => `(tactic| (
  apply ScalarRow.ofMatched (proc := $eff) (StackRow.register rfl rfl rfl)
  · inverse_raw_guard
  · inverse_kernel_guard
  · intro r k regs word flags
    have c : (StatusFlags.ofRFLAGS r.RFLAGS).CF = (StatusFlags.ofRFLAGS k.RFLAGS).CF := flags .CF rfl
    constructor
    · simp only [atFlags, movR32Imm32Effect, storeEffect, storeAddrAt, pushEffect, callEffect, stackTop, stackPtr, pushAddr, Operand.read, AddrMode.addr, AddrMode.reg64, condHolds_3, condHolds_4, condHolds_5, ← regs, ← c] <;> rfl
    · simp only [atFlags, movR32Imm32Effect, storeEffect, storeAddrAt, pushEffect, callEffect, stackTop, stackPtr, pushAddr, Operand.read, AddrMode.addr, AddrMode.reg64, condHolds_3, condHolds_4, condHolds_5, ← regs, ← c] <;> rfl
    · intro f hf
      have atFlag : f = .CF := hf
      subst f
      all_goals
        refine ⟨_,rfl,?_⟩
        first | rfl | simp only [Effect.flag, StatusFlags.get, StatusFlagsOutcome.get, StatusFlagsOutcome.ofStatusFlags, decSpec, atFlags, movR32Imm32Effect, storeEffect, storeAddrAt, pushEffect, callEffect, stackTop, stackPtr, pushAddr, Operand.read, AddrMode.addr, AddrMode.reg64, condHolds_3, condHolds_4, condHolds_5, ← regs, ← c] <;> rfl
  · intro r
    apply Window.checkWrites
    repeat' constructor
    all_goals first | change 0 % 8 = 0; decide | change 0 / 8 = 0; decide | rfl))

scoped macro "safe_sbbR64R64_plain0_carry_carry " eff:term:max : tactic => `(tactic| (
  apply ScalarRow.ofMatched (proc := $eff) (StackRow.register rfl rfl rfl)
  · inverse_raw_guard
  · inverse_kernel_guard
  · intro r k regs word flags
    have c : (StatusFlags.ofRFLAGS r.RFLAGS).CF = (StatusFlags.ofRFLAGS k.RFLAGS).CF := flags .CF rfl
    constructor
    · simp only [atFlags, sbbR64R64Effect, storeEffect, storeAddrAt, pushEffect, callEffect, stackTop, stackPtr, pushAddr, Operand.read, AddrMode.addr, AddrMode.reg64, condHolds_3, condHolds_4, condHolds_5, ← regs, ← c] <;> rfl
    · simp only [atFlags, sbbR64R64Effect, storeEffect, storeAddrAt, pushEffect, callEffect, stackTop, stackPtr, pushAddr, Operand.read, AddrMode.addr, AddrMode.reg64, condHolds_3, condHolds_4, condHolds_5, ← regs, ← c] <;> rfl
    · intro f hf
      have atFlag : f = .CF := hf
      subst f
      all_goals
        refine ⟨_,rfl,?_⟩
        first | rfl | simp only [Effect.flag, StatusFlags.get, StatusFlagsOutcome.get, StatusFlagsOutcome.ofStatusFlags, decSpec, atFlags, sbbR64R64Effect, storeEffect, storeAddrAt, pushEffect, callEffect, stackTop, stackPtr, pushAddr, Operand.read, AddrMode.addr, AddrMode.reg64, condHolds_3, condHolds_4, condHolds_5, ← regs, ← c] <;> rfl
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
    · simp only [atFlags, setccM8Effect, storeEffect, storeAddrAt, pushEffect, callEffect, stackTop, stackPtr, pushAddr, Operand.read, AddrMode.addr, AddrMode.reg64, condHolds_3, condHolds_4, condHolds_5, ← regs, ← c] <;> rfl
    · simp only [atFlags, setccM8Effect, storeEffect, storeAddrAt, pushEffect, callEffect, stackTop, stackPtr, pushAddr, Operand.read, AddrMode.addr, AddrMode.reg64, condHolds_3, condHolds_4, condHolds_5, ← regs, ← c] <;> rfl
    · intro f hf
      exact hf.elim
  · intro r
    apply Window.checkWrites
    repeat' constructor
    all_goals first | change 8 % 8 = 0; decide | change 8 / 8 = 1; decide | rfl))

scoped macro "safe_subR64R64_plain0_none_none " eff:term:max : tactic => `(tactic| (
  apply ScalarRow.ofMatched (proc := $eff) (StackRow.register rfl rfl rfl)
  · inverse_raw_guard
  · inverse_kernel_guard
  · intro r k regs word flags
    constructor
    · simp only [atFlags, subR64R64Effect, storeEffect, storeAddrAt, pushEffect, callEffect, stackTop, stackPtr, pushAddr, Operand.read, AddrMode.addr, AddrMode.reg64, condHolds_3, condHolds_4, condHolds_5, ← regs] <;> rfl
    · simp only [atFlags, subR64R64Effect, storeEffect, storeAddrAt, pushEffect, callEffect, stackTop, stackPtr, pushAddr, Operand.read, AddrMode.addr, AddrMode.reg64, condHolds_3, condHolds_4, condHolds_5, ← regs] <;> rfl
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
    · simp only [atFlags, notR64Effect, storeEffect, storeAddrAt, pushEffect, callEffect, stackTop, stackPtr, pushAddr, Operand.read, AddrMode.addr, AddrMode.reg64, condHolds_3, condHolds_4, condHolds_5, ← regs] <;> rfl
    · simp only [atFlags, notR64Effect, storeEffect, storeAddrAt, pushEffect, callEffect, stackTop, stackPtr, pushAddr, Operand.read, AddrMode.addr, AddrMode.reg64, condHolds_3, condHolds_4, condHolds_5, ← regs] <;> rfl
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
    · simp only [atFlags, orR64R64Effect, storeEffect, storeAddrAt, pushEffect, callEffect, stackTop, stackPtr, pushAddr, Operand.read, AddrMode.addr, AddrMode.reg64, condHolds_3, condHolds_4, condHolds_5, ← regs] <;> rfl
    · simp only [atFlags, orR64R64Effect, storeEffect, storeAddrAt, pushEffect, callEffect, stackTop, stackPtr, pushAddr, Operand.read, AddrMode.addr, AddrMode.reg64, condHolds_3, condHolds_4, condHolds_5, ← regs] <;> rfl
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
    · simp only [atFlags, xorR32R32Effect, storeEffect, storeAddrAt, pushEffect, callEffect, stackTop, stackPtr, pushAddr, Operand.read, AddrMode.addr, AddrMode.reg64, condHolds_3, condHolds_4, condHolds_5, ← regs] <;> rfl
    · simp only [atFlags, xorR32R32Effect, storeEffect, storeAddrAt, pushEffect, callEffect, stackTop, stackPtr, pushAddr, Operand.read, AddrMode.addr, AddrMode.reg64, condHolds_3, condHolds_4, condHolds_5, ← regs] <;> rfl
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
    · simp only [atFlags, subR64M64Effect, storeEffect, storeAddrAt, pushEffect, callEffect, stackTop, stackPtr, pushAddr, Operand.read, AddrMode.addr, AddrMode.reg64, condHolds_3, condHolds_4, condHolds_5, ← regs, ← word] <;> rfl
    · simp only [atFlags, subR64M64Effect, storeEffect, storeAddrAt, pushEffect, callEffect, stackTop, stackPtr, pushAddr, Operand.read, AddrMode.addr, AddrMode.reg64, condHolds_3, condHolds_4, condHolds_5, ← regs, ← word] <;> rfl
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
    · simp only [atFlags, sarR64Effect, storeEffect, storeAddrAt, pushEffect, callEffect, stackTop, stackPtr, pushAddr, Operand.read, AddrMode.addr, AddrMode.reg64, condHolds_3, condHolds_4, condHolds_5, ← regs] <;> rfl
    · simp only [atFlags, sarR64Effect, storeEffect, storeAddrAt, pushEffect, callEffect, stackTop, stackPtr, pushAddr, Operand.read, AddrMode.addr, AddrMode.reg64, condHolds_3, condHolds_4, condHolds_5, ← regs] <;> rfl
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
    · simp only [atFlags, addR64R64Effect, storeEffect, storeAddrAt, pushEffect, callEffect, stackTop, stackPtr, pushAddr, Operand.read, AddrMode.addr, AddrMode.reg64, condHolds_3, condHolds_4, condHolds_5, ← regs] <;> rfl
    · simp only [atFlags, addR64R64Effect, storeEffect, storeAddrAt, pushEffect, callEffect, stackTop, stackPtr, pushAddr, Operand.read, AddrMode.addr, AddrMode.reg64, condHolds_3, condHolds_4, condHolds_5, ← regs] <;> rfl
    · intro f hf
      exact hf.elim
  · intro r
    apply Window.checkWrites
    repeat' constructor
    all_goals first | change 0 % 8 = 0; decide | change 0 / 8 = 0; decide | rfl))

scoped macro "safe_andR32Imm8_plain0_none_none " eff:term:max : tactic => `(tactic| (
  apply ScalarRow.ofMatched (proc := $eff) (StackRow.register rfl rfl rfl)
  · inverse_raw_guard
  · inverse_kernel_guard
  · intro r k regs word flags
    constructor
    · simp only [atFlags, andR32Imm8Effect, storeEffect, storeAddrAt, pushEffect, callEffect, stackTop, stackPtr, pushAddr, Operand.read, AddrMode.addr, AddrMode.reg64, condHolds_3, condHolds_4, condHolds_5, ← regs] <;> rfl
    · simp only [atFlags, andR32Imm8Effect, storeEffect, storeAddrAt, pushEffect, callEffect, stackTop, stackPtr, pushAddr, Operand.read, AddrMode.addr, AddrMode.reg64, condHolds_3, condHolds_4, condHolds_5, ← regs] <;> rfl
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
    · simp only [atFlags, andR8Imm8Effect, storeEffect, storeAddrAt, pushEffect, callEffect, stackTop, stackPtr, pushAddr, Operand.read, AddrMode.addr, AddrMode.reg64, condHolds_3, condHolds_4, condHolds_5, ← regs] <;> rfl
    · simp only [atFlags, andR8Imm8Effect, storeEffect, storeAddrAt, pushEffect, callEffect, stackTop, stackPtr, pushAddr, Operand.read, AddrMode.addr, AddrMode.reg64, condHolds_3, condHolds_4, condHolds_5, ← regs] <;> rfl
    · intro f hf
      exact hf.elim
  · intro r
    apply Window.checkWrites
    repeat' constructor
    all_goals first | change 0 % 8 = 0; decide | change 0 / 8 = 0; decide | rfl))

scoped macro "safe_cmpMImm8_read8_none_zero " eff:term:max addr:term : tactic => `(tactic| (
  apply ScalarRow.ofMatched (proc := $eff) (StackRow.register rfl rfl rfl)
  · inverse_raw_guard
  · inverse_kernel_guard
  · intro r k regs word flags
    change memLoad r.external (($addr : Address).eval r) 64 = memLoad k.external (($addr : Address).eval k) 64 at word
    simp only [Address.eval,AddrMode.addr,AddrMode.reg64,Operand.read,stackPtr,← regs] at word
    constructor
    · simp only [atFlags, cmpMImm8Effect, storeEffect, storeAddrAt, pushEffect, callEffect, stackTop, stackPtr, pushAddr, Operand.read, AddrMode.addr, AddrMode.reg64, condHolds_3, condHolds_4, condHolds_5, ← regs, ← word] <;> rfl
    · simp only [atFlags, cmpMImm8Effect, storeEffect, storeAddrAt, pushEffect, callEffect, stackTop, stackPtr, pushAddr, Operand.read, AddrMode.addr, AddrMode.reg64, condHolds_3, condHolds_4, condHolds_5, ← regs, ← word] <;> rfl
    · intro f hf
      have atFlag : f = .ZF := hf
      subst f
      all_goals
        refine ⟨_,rfl,?_⟩
        first | rfl | simp only [Effect.flag, StatusFlags.get, StatusFlagsOutcome.get, StatusFlagsOutcome.ofStatusFlags, decSpec, atFlags, cmpMImm8Effect, storeEffect, storeAddrAt, pushEffect, callEffect, stackTop, stackPtr, pushAddr, Operand.read, AddrMode.addr, AddrMode.reg64, condHolds_3, condHolds_4, condHolds_5, ← regs, ← word] <;> rfl
  · intro r
    apply Window.checkWrites
    repeat' constructor
    all_goals first | change 64 % 8 = 0; decide | change 64 / 8 = 8; decide | rfl))

scoped macro "safe_movzxR32R8_plain0_zero_zero " eff:term:max : tactic => `(tactic| (
  apply ScalarRow.ofMatched (proc := $eff) (StackRow.register rfl rfl rfl)
  · inverse_raw_guard
  · inverse_kernel_guard
  · intro r k regs word flags
    have z : (StatusFlags.ofRFLAGS r.RFLAGS).ZF = (StatusFlags.ofRFLAGS k.RFLAGS).ZF := flags .ZF rfl
    constructor
    · simp only [atFlags, movzxR32R8Effect, storeEffect, storeAddrAt, pushEffect, callEffect, stackTop, stackPtr, pushAddr, Operand.read, AddrMode.addr, AddrMode.reg64, condHolds_3, condHolds_4, condHolds_5, ← regs, ← z] <;> rfl
    · simp only [atFlags, movzxR32R8Effect, storeEffect, storeAddrAt, pushEffect, callEffect, stackTop, stackPtr, pushAddr, Operand.read, AddrMode.addr, AddrMode.reg64, condHolds_3, condHolds_4, condHolds_5, ← regs, ← z] <;> rfl
    · intro f hf
      have atFlag : f = .ZF := hf
      subst f
      all_goals
        refine ⟨_,rfl,?_⟩
        first | rfl | simp only [Effect.flag, StatusFlags.get, StatusFlagsOutcome.get, StatusFlagsOutcome.ofStatusFlags, decSpec, atFlags, movzxR32R8Effect, storeEffect, storeAddrAt, pushEffect, callEffect, stackTop, stackPtr, pushAddr, Operand.read, AddrMode.addr, AddrMode.reg64, condHolds_3, condHolds_4, condHolds_5, ← regs, ← z] <;> rfl
  · intro r
    apply Window.checkWrites
    repeat' constructor
    all_goals first | change 0 % 8 = 0; decide | change 0 / 8 = 0; decide | rfl))

scoped macro "safe_movR32Imm32_plain0_zero_zero " eff:term:max : tactic => `(tactic| (
  apply ScalarRow.ofMatched (proc := $eff) (StackRow.register rfl rfl rfl)
  · inverse_raw_guard
  · inverse_kernel_guard
  · intro r k regs word flags
    have z : (StatusFlags.ofRFLAGS r.RFLAGS).ZF = (StatusFlags.ofRFLAGS k.RFLAGS).ZF := flags .ZF rfl
    constructor
    · simp only [atFlags, movR32Imm32Effect, storeEffect, storeAddrAt, pushEffect, callEffect, stackTop, stackPtr, pushAddr, Operand.read, AddrMode.addr, AddrMode.reg64, condHolds_3, condHolds_4, condHolds_5, ← regs, ← z] <;> rfl
    · simp only [atFlags, movR32Imm32Effect, storeEffect, storeAddrAt, pushEffect, callEffect, stackTop, stackPtr, pushAddr, Operand.read, AddrMode.addr, AddrMode.reg64, condHolds_3, condHolds_4, condHolds_5, ← regs, ← z] <;> rfl
    · intro f hf
      have atFlag : f = .ZF := hf
      subst f
      all_goals
        refine ⟨_,rfl,?_⟩
        first | rfl | simp only [Effect.flag, StatusFlags.get, StatusFlagsOutcome.get, StatusFlagsOutcome.ofStatusFlags, decSpec, atFlags, movR32Imm32Effect, storeEffect, storeAddrAt, pushEffect, callEffect, stackTop, stackPtr, pushAddr, Operand.read, AddrMode.addr, AddrMode.reg64, condHolds_3, condHolds_4, condHolds_5, ← regs, ← z] <;> rfl
  · intro r
    apply Window.checkWrites
    repeat' constructor
    all_goals first | change 0 % 8 = 0; decide | change 0 / 8 = 0; decide | rfl))

scoped macro "safe_cmovR32R32_plain0_zero_none " eff:term:max : tactic => `(tactic| (
  apply ScalarRow.ofMatched (proc := $eff) (StackRow.register rfl rfl rfl)
  · inverse_raw_guard
  · inverse_kernel_guard
  · intro r k regs word flags
    have z : (StatusFlags.ofRFLAGS r.RFLAGS).ZF = (StatusFlags.ofRFLAGS k.RFLAGS).ZF := flags .ZF rfl
    constructor
    · simp only [atFlags, cmovR32R32Effect, storeEffect, storeAddrAt, pushEffect, callEffect, stackTop, stackPtr, pushAddr, Operand.read, AddrMode.addr, AddrMode.reg64, condHolds_3, condHolds_4, condHolds_5, ← regs, ← z] <;> rfl
    · simp only [atFlags, cmovR32R32Effect, storeEffect, storeAddrAt, pushEffect, callEffect, stackTop, stackPtr, pushAddr, Operand.read, AddrMode.addr, AddrMode.reg64, condHolds_3, condHolds_4, condHolds_5, ← regs, ← z] <;> rfl
    · intro f hf
      exact hf.elim
  · intro r
    apply Window.checkWrites
    repeat' constructor
    all_goals first | change 0 % 8 = 0; decide | change 0 / 8 = 0; decide | rfl))

scoped macro "safe_notR64_plain0_carry_carry " eff:term:max : tactic => `(tactic| (
  apply ScalarRow.ofMatched (proc := $eff) (StackRow.register rfl rfl rfl)
  · inverse_raw_guard
  · inverse_kernel_guard
  · intro r k regs word flags
    have c : (StatusFlags.ofRFLAGS r.RFLAGS).CF = (StatusFlags.ofRFLAGS k.RFLAGS).CF := flags .CF rfl
    constructor
    · simp only [atFlags, notR64Effect, storeEffect, storeAddrAt, pushEffect, callEffect, stackTop, stackPtr, pushAddr, Operand.read, AddrMode.addr, AddrMode.reg64, condHolds_3, condHolds_4, condHolds_5, ← regs, ← c] <;> rfl
    · simp only [atFlags, notR64Effect, storeEffect, storeAddrAt, pushEffect, callEffect, stackTop, stackPtr, pushAddr, Operand.read, AddrMode.addr, AddrMode.reg64, condHolds_3, condHolds_4, condHolds_5, ← regs, ← c] <;> rfl
    · intro f hf
      have atFlag : f = .CF := hf
      subst f
      all_goals
        refine ⟨_,rfl,?_⟩
        first | rfl | simp only [Effect.flag, StatusFlags.get, StatusFlagsOutcome.get, StatusFlagsOutcome.ofStatusFlags, decSpec, atFlags, notR64Effect, storeEffect, storeAddrAt, pushEffect, callEffect, stackTop, stackPtr, pushAddr, Operand.read, AddrMode.addr, AddrMode.reg64, condHolds_3, condHolds_4, condHolds_5, ← regs, ← c] <;> rfl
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
    · simp only [atFlags, andR8R8Effect, storeEffect, storeAddrAt, pushEffect, callEffect, stackTop, stackPtr, pushAddr, Operand.read, AddrMode.addr, AddrMode.reg64, condHolds_3, condHolds_4, condHolds_5, ← regs] <;> rfl
    · simp only [atFlags, andR8R8Effect, storeEffect, storeAddrAt, pushEffect, callEffect, stackTop, stackPtr, pushAddr, Operand.read, AddrMode.addr, AddrMode.reg64, condHolds_3, condHolds_4, condHolds_5, ← regs] <;> rfl
    · intro f hf
      exact hf.elim
  · intro r
    apply Window.checkWrites
    repeat' constructor
    all_goals first | change 0 % 8 = 0; decide | change 0 / 8 = 0; decide | rfl))

scoped macro "safe_andR8M8_read1_none_none " eff:term:max addr:term : tactic => `(tactic| (
  apply ScalarRow.ofMatched (proc := $eff) (StackRow.register rfl rfl rfl)
  · inverse_raw_guard
  · inverse_kernel_guard
  · intro r k regs word flags
    change memLoad r.external (($addr : Address).eval r) 8 = memLoad k.external (($addr : Address).eval k) 8 at word
    simp only [Address.eval,AddrMode.addr,AddrMode.reg64,Operand.read,stackPtr,← regs] at word
    constructor
    · simp only [atFlags, andR8M8Effect, storeEffect, storeAddrAt, pushEffect, callEffect, stackTop, stackPtr, pushAddr, Operand.read, AddrMode.addr, AddrMode.reg64, condHolds_3, condHolds_4, condHolds_5, ← regs, ← word] <;> rfl
    · simp only [atFlags, andR8M8Effect, storeEffect, storeAddrAt, pushEffect, callEffect, stackTop, stackPtr, pushAddr, Operand.read, AddrMode.addr, AddrMode.reg64, condHolds_3, condHolds_4, condHolds_5, ← regs, ← word] <;> rfl
    · intro f hf
      exact hf.elim
  · intro r
    apply Window.checkWrites
    repeat' constructor
    all_goals first | change 8 % 8 = 0; decide | change 8 / 8 = 1; decide | rfl))

scoped macro "safe_orR8R8_plain0_none_none " eff:term:max : tactic => `(tactic| (
  apply ScalarRow.ofMatched (proc := $eff) (StackRow.register rfl rfl rfl)
  · inverse_raw_guard
  · inverse_kernel_guard
  · intro r k regs word flags
    constructor
    · simp only [atFlags, orR8R8Effect, storeEffect, storeAddrAt, pushEffect, callEffect, stackTop, stackPtr, pushAddr, Operand.read, AddrMode.addr, AddrMode.reg64, condHolds_3, condHolds_4, condHolds_5, ← regs] <;> rfl
    · simp only [atFlags, orR8R8Effect, storeEffect, storeAddrAt, pushEffect, callEffect, stackTop, stackPtr, pushAddr, Operand.read, AddrMode.addr, AddrMode.reg64, condHolds_3, condHolds_4, condHolds_5, ← regs] <;> rfl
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
    · simp only [atFlags, addR64Imm8Effect, storeEffect, storeAddrAt, pushEffect, callEffect, stackTop, stackPtr, pushAddr, Operand.read, AddrMode.addr, AddrMode.reg64, condHolds_3, condHolds_4, condHolds_5, ← regs] <;> rfl
    · simp only [atFlags, addR64Imm8Effect, storeEffect, storeAddrAt, pushEffect, callEffect, stackTop, stackPtr, pushAddr, Operand.read, AddrMode.addr, AddrMode.reg64, condHolds_3, condHolds_4, condHolds_5, ← regs] <;> rfl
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
    · simp only [atFlags, popR64Effect, storeEffect, storeAddrAt, pushEffect, callEffect, stackTop, stackPtr, pushAddr, Operand.read, AddrMode.addr, AddrMode.reg64, condHolds_3, condHolds_4, condHolds_5, ← regs, ← word] <;> rfl
    · simp only [atFlags, popR64Effect, storeEffect, storeAddrAt, pushEffect, callEffect, stackTop, stackPtr, pushAddr, Operand.read, AddrMode.addr, AddrMode.reg64, condHolds_3, condHolds_4, condHolds_5, ← regs, ← word] <;> rfl
    · intro f hf
      exact hf.elim
  · intro r
    apply Window.checkWrites
    repeat' constructor
    all_goals first | change 64 % 8 = 0; decide | change 64 / 8 = 8; decide | rfl))

scoped macro "safe_ret_ret8_none_none " eff:term:max addr:term : tactic => `(tactic| (
  apply ScalarRow.ofMatched (proc := $eff) (StackRow.register rfl rfl rfl)
  · inverse_raw_guard
  · inverse_kernel_guard
  · intro r k regs word flags
    change memLoad r.external (($addr : Address).eval r) 64 = memLoad k.external (($addr : Address).eval k) 64 at word
    simp only [Address.eval,AddrMode.addr,AddrMode.reg64,Operand.read,stackPtr,← regs] at word
    constructor
    · simp only [atFlags, retEffect, storeEffect, storeAddrAt, pushEffect, callEffect, stackTop, stackPtr, pushAddr, Operand.read, AddrMode.addr, AddrMode.reg64, condHolds_3, condHolds_4, condHolds_5, ← regs, ← word] <;> rfl
    · simp only [atFlags, retEffect, storeEffect, storeAddrAt, pushEffect, callEffect, stackTop, stackPtr, pushAddr, Operand.read, AddrMode.addr, AddrMode.reg64, condHolds_3, condHolds_4, condHolds_5, ← regs, ← word] <;> rfl
    · intro f hf
      exact hf.elim
  · intro r
    apply Window.checkWrites
    repeat' constructor
    all_goals first | change 64 % 8 = 0; decide | change 64 / 8 = 8; decide | rfl))

scoped macro "safe_call_write8_none_none " eff:term:max : tactic => `(tactic| (
  apply ScalarRow.ofMatched (proc := $eff) (StackRow.register rfl rfl rfl)
  · inverse_raw_guard
  · inverse_kernel_guard
  · intro r k regs word flags
    constructor
    · simp only [atFlags, callEffect, storeEffect, storeAddrAt, pushEffect, stackTop, stackPtr, pushAddr, Operand.read, AddrMode.addr, AddrMode.reg64, condHolds_3, condHolds_4, condHolds_5, ← regs] <;> rfl
    · simp only [atFlags, callEffect, storeEffect, storeAddrAt, pushEffect, stackTop, stackPtr, pushAddr, Operand.read, AddrMode.addr, AddrMode.reg64, condHolds_3, condHolds_4, condHolds_5, ← regs] <;> rfl
    · intro f hf
      exact hf.elim
  · intro r
    apply Window.checkWrites
    repeat' constructor
    all_goals first | change 64 % 8 = 0; decide | change 64 / 8 = 8; decide | rfl))

scoped macro "safe_movR32Imm32_plain0_none_none " eff:term:max : tactic => `(tactic| (
  apply ScalarRow.ofMatched (proc := $eff) (StackRow.register rfl rfl rfl)
  · inverse_raw_guard
  · inverse_kernel_guard
  · intro r k regs word flags
    constructor
    · simp only [atFlags, movR32Imm32Effect, storeEffect, storeAddrAt, pushEffect, callEffect, stackTop, stackPtr, pushAddr, Operand.read, AddrMode.addr, AddrMode.reg64, condHolds_3, condHolds_4, condHolds_5, ← regs] <;> rfl
    · simp only [atFlags, movR32Imm32Effect, storeEffect, storeAddrAt, pushEffect, callEffect, stackTop, stackPtr, pushAddr, Operand.read, AddrMode.addr, AddrMode.reg64, condHolds_3, condHolds_4, condHolds_5, ← regs] <;> rfl
    · intro f hf
      exact hf.elim
  · intro r
    apply Window.checkWrites
    repeat' constructor
    all_goals first | change 0 % 8 = 0; decide | change 0 / 8 = 0; decide | rfl))

scoped macro "safe_subR32R32_plain0_none_none " eff:term:max : tactic => `(tactic| (
  apply ScalarRow.ofMatched (proc := $eff) (StackRow.register rfl rfl rfl)
  · inverse_raw_guard
  · inverse_kernel_guard
  · intro r k regs word flags
    constructor
    · simp only [atFlags, subR32R32Effect, storeEffect, storeAddrAt, pushEffect, callEffect, stackTop, stackPtr, pushAddr, Operand.read, AddrMode.addr, AddrMode.reg64, condHolds_3, condHolds_4, condHolds_5, ← regs] <;> rfl
    · simp only [atFlags, subR32R32Effect, storeEffect, storeAddrAt, pushEffect, callEffect, stackTop, stackPtr, pushAddr, Operand.read, AddrMode.addr, AddrMode.reg64, condHolds_3, condHolds_4, condHolds_5, ← regs] <;> rfl
    · intro f hf
      exact hf.elim
  · intro r
    apply Window.checkWrites
    repeat' constructor
    all_goals first | change 0 % 8 = 0; decide | change 0 / 8 = 0; decide | rfl))

scoped macro "safe_cmpR32Imm8_plain0_none_carry " eff:term:max : tactic => `(tactic| (
  apply ScalarRow.ofMatched (proc := $eff) (StackRow.register rfl rfl rfl)
  · inverse_raw_guard
  · inverse_kernel_guard
  · intro r k regs word flags
    constructor
    · simp only [atFlags, cmpR32Imm8Effect, storeEffect, storeAddrAt, pushEffect, callEffect, stackTop, stackPtr, pushAddr, Operand.read, AddrMode.addr, AddrMode.reg64, condHolds_3, condHolds_4, condHolds_5, ← regs] <;> rfl
    · simp only [atFlags, cmpR32Imm8Effect, storeEffect, storeAddrAt, pushEffect, callEffect, stackTop, stackPtr, pushAddr, Operand.read, AddrMode.addr, AddrMode.reg64, condHolds_3, condHolds_4, condHolds_5, ← regs] <;> rfl
    · intro f hf
      have atFlag : f = .CF := hf
      subst f
      all_goals
        refine ⟨_,rfl,?_⟩
        first | rfl | simp only [Effect.flag, StatusFlags.get, StatusFlagsOutcome.get, StatusFlagsOutcome.ofStatusFlags, decSpec, atFlags, cmpR32Imm8Effect, storeEffect, storeAddrAt, pushEffect, callEffect, stackTop, stackPtr, pushAddr, Operand.read, AddrMode.addr, AddrMode.reg64, condHolds_3, condHolds_4, condHolds_5, ← regs] <;> rfl
  · intro r
    apply Window.checkWrites
    repeat' constructor
    all_goals first | change 0 % 8 = 0; decide | change 0 / 8 = 0; decide | rfl))

scoped macro "safe_jcc_plain0_carry_none " eff:term:max : tactic => `(tactic| (
  apply ScalarRow.ofMatched (proc := $eff) (StackRow.register rfl rfl rfl)
  · inverse_raw_guard
  · inverse_kernel_guard
  · intro r k regs word flags
    have c : (StatusFlags.ofRFLAGS r.RFLAGS).CF = (StatusFlags.ofRFLAGS k.RFLAGS).CF := flags .CF rfl
    constructor
    · simp only [atFlags, jccEffect, storeEffect, storeAddrAt, pushEffect, callEffect, stackTop, stackPtr, pushAddr, Operand.read, AddrMode.addr, AddrMode.reg64, condHolds_3, condHolds_4, condHolds_5, ← regs, ← c] <;> rfl
    · simp only [atFlags, jccEffect, storeEffect, storeAddrAt, pushEffect, callEffect, stackTop, stackPtr, pushAddr, Operand.read, AddrMode.addr, AddrMode.reg64, condHolds_3, condHolds_4, condHolds_5, ← regs, ← c] <;> rfl
    · intro f hf
      exact hf.elim
  · intro r
    apply Window.checkWrites
    repeat' constructor
    all_goals first | change 0 % 8 = 0; decide | change 0 / 8 = 0; decide | rfl))

scoped macro "safe_testR32R32_plain0_none_zero " eff:term:max : tactic => `(tactic| (
  apply ScalarRow.ofMatched (proc := $eff) (StackRow.register rfl rfl rfl)
  · inverse_raw_guard
  · inverse_kernel_guard
  · intro r k regs word flags
    constructor
    · simp only [atFlags, testR32R32Effect, storeEffect, storeAddrAt, pushEffect, callEffect, stackTop, stackPtr, pushAddr, Operand.read, AddrMode.addr, AddrMode.reg64, condHolds_3, condHolds_4, condHolds_5, ← regs] <;> rfl
    · simp only [atFlags, testR32R32Effect, storeEffect, storeAddrAt, pushEffect, callEffect, stackTop, stackPtr, pushAddr, Operand.read, AddrMode.addr, AddrMode.reg64, condHolds_3, condHolds_4, condHolds_5, ← regs] <;> rfl
    · intro f hf
      have atFlag : f = .ZF := hf
      subst f
      all_goals
        refine ⟨_,rfl,?_⟩
        first | rfl | simp only [Effect.flag, StatusFlags.get, StatusFlagsOutcome.get, StatusFlagsOutcome.ofStatusFlags, decSpec, atFlags, testR32R32Effect, storeEffect, storeAddrAt, pushEffect, callEffect, stackTop, stackPtr, pushAddr, Operand.read, AddrMode.addr, AddrMode.reg64, condHolds_3, condHolds_4, condHolds_5, ← regs] <;> rfl
  · intro r
    apply Window.checkWrites
    repeat' constructor
    all_goals first | change 0 % 8 = 0; decide | change 0 / 8 = 0; decide | rfl))

scoped macro "safe_jcc_plain0_zero_none " eff:term:max : tactic => `(tactic| (
  apply ScalarRow.ofMatched (proc := $eff) (StackRow.register rfl rfl rfl)
  · inverse_raw_guard
  · inverse_kernel_guard
  · intro r k regs word flags
    have z : (StatusFlags.ofRFLAGS r.RFLAGS).ZF = (StatusFlags.ofRFLAGS k.RFLAGS).ZF := flags .ZF rfl
    constructor
    · simp only [atFlags, jccEffect, storeEffect, storeAddrAt, pushEffect, callEffect, stackTop, stackPtr, pushAddr, Operand.read, AddrMode.addr, AddrMode.reg64, condHolds_3, condHolds_4, condHolds_5, ← regs, ← z] <;> rfl
    · simp only [atFlags, jccEffect, storeEffect, storeAddrAt, pushEffect, callEffect, stackTop, stackPtr, pushAddr, Operand.read, AddrMode.addr, AddrMode.reg64, condHolds_3, condHolds_4, condHolds_5, ← regs, ← z] <;> rfl
    · intro f hf
      exact hf.elim
  · intro r
    apply Window.checkWrites
    repeat' constructor
    all_goals first | change 0 % 8 = 0; decide | change 0 / 8 = 0; decide | rfl))

scoped macro "safe_shlR64Cl_plain0_none_none " eff:term:max : tactic => `(tactic| (
  apply ScalarRow.ofMatched (proc := $eff) (StackRow.register rfl rfl rfl)
  · inverse_raw_guard
  · inverse_kernel_guard
  · intro r k regs word flags
    constructor
    · simp only [atFlags, shlR64ClEffect, shlR64Effect, storeEffect, storeAddrAt, pushEffect, callEffect, stackTop, stackPtr, pushAddr, Operand.read, AddrMode.addr, AddrMode.reg64, condHolds_3, condHolds_4, condHolds_5, ← regs] <;> rfl
    · simp only [atFlags, shlR64ClEffect, shlR64Effect, storeEffect, storeAddrAt, pushEffect, callEffect, stackTop, stackPtr, pushAddr, Operand.read, AddrMode.addr, AddrMode.reg64, condHolds_3, condHolds_4, condHolds_5, ← regs] <;> rfl
    · intro f hf
      exact hf.elim
  · intro r
    apply Window.checkWrites
    repeat' constructor
    all_goals first | change 0 % 8 = 0; decide | change 0 / 8 = 0; decide | rfl))

scoped macro "safe_shrR64Cl_plain0_none_none " eff:term:max : tactic => `(tactic| (
  apply ScalarRow.ofMatched (proc := $eff) (StackRow.register rfl rfl rfl)
  · inverse_raw_guard
  · inverse_kernel_guard
  · intro r k regs word flags
    constructor
    · simp only [atFlags, shrR64ClEffect, shrR64Effect, storeEffect, storeAddrAt, pushEffect, callEffect, stackTop, stackPtr, pushAddr, Operand.read, AddrMode.addr, AddrMode.reg64, condHolds_3, condHolds_4, condHolds_5, ← regs] <;> rfl
    · simp only [atFlags, shrR64ClEffect, shrR64Effect, storeEffect, storeAddrAt, pushEffect, callEffect, stackTop, stackPtr, pushAddr, Operand.read, AddrMode.addr, AddrMode.reg64, condHolds_3, condHolds_4, condHolds_5, ← regs] <;> rfl
    · intro f hf
      exact hf.elim
  · intro r
    apply Window.checkWrites
    repeat' constructor
    all_goals first | change 0 % 8 = 0; decide | change 0 / 8 = 0; decide | rfl))

scoped macro "safe_leaR64_plain0_none_none " eff:term:max : tactic => `(tactic| (
  apply ScalarRow.ofMatched (proc := $eff) (StackRow.register rfl rfl rfl)
  · inverse_raw_guard
  · inverse_kernel_guard
  · intro r k regs word flags
    constructor
    · simp only [atFlags, leaR64Effect, storeEffect, storeAddrAt, pushEffect, callEffect, stackTop, stackPtr, pushAddr, Operand.read, AddrMode.addr, AddrMode.reg64, condHolds_3, condHolds_4, condHolds_5, ← regs] <;> rfl
    · simp only [atFlags, leaR64Effect, storeEffect, storeAddrAt, pushEffect, callEffect, stackTop, stackPtr, pushAddr, Operand.read, AddrMode.addr, AddrMode.reg64, condHolds_3, condHolds_4, condHolds_5, ← regs] <;> rfl
    · intro f hf
      exact hf.elim
  · intro r
    apply Window.checkWrites
    repeat' constructor
    all_goals first | change 0 % 8 = 0; decide | change 0 / 8 = 0; decide | rfl))

scoped macro "safe_movM32R32Low_write4_none_none " eff:term:max : tactic => `(tactic| (
  apply ScalarRow.ofMatched (proc := $eff) (StackRow.register rfl rfl rfl)
  · inverse_raw_guard
  · inverse_kernel_guard
  · intro r k regs word flags
    constructor
    · simp only [atFlags, movM32R32LowEffect, storeEffect, storeAddrAt, pushEffect, callEffect, stackTop, stackPtr, pushAddr, Operand.read, AddrMode.addr, AddrMode.reg64, condHolds_3, condHolds_4, condHolds_5, ← regs] <;> rfl
    · simp only [atFlags, movM32R32LowEffect, storeEffect, storeAddrAt, pushEffect, callEffect, stackTop, stackPtr, pushAddr, Operand.read, AddrMode.addr, AddrMode.reg64, condHolds_3, condHolds_4, condHolds_5, ← regs] <;> rfl
    · intro f hf
      exact hf.elim
  · intro r
    apply Window.checkWrites
    repeat' constructor
    all_goals first | change 32 % 8 = 0; decide | change 32 / 8 = 4; decide | rfl))

scoped macro "safe_imulR64R64_plain0_none_none " eff:term:max : tactic => `(tactic| (
  apply ScalarRow.ofMatched (proc := $eff) (StackRow.register rfl rfl rfl)
  · inverse_raw_guard
  · inverse_kernel_guard
  · intro r k regs word flags
    constructor
    · simp only [atFlags, imulR64R64Effect, storeEffect, storeAddrAt, pushEffect, callEffect, stackTop, stackPtr, pushAddr, Operand.read, AddrMode.addr, AddrMode.reg64, condHolds_3, condHolds_4, condHolds_5, ← regs] <;> rfl
    · simp only [atFlags, imulR64R64Effect, storeEffect, storeAddrAt, pushEffect, callEffect, stackTop, stackPtr, pushAddr, Operand.read, AddrMode.addr, AddrMode.reg64, condHolds_3, condHolds_4, condHolds_5, ← regs] <;> rfl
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
    · simp only [atFlags, mulR64Effect, storeEffect, storeAddrAt, pushEffect, callEffect, stackTop, stackPtr, pushAddr, Operand.read, AddrMode.addr, AddrMode.reg64, condHolds_3, condHolds_4, condHolds_5, ← regs] <;> rfl
    · simp only [atFlags, mulR64Effect, storeEffect, storeAddrAt, pushEffect, callEffect, stackTop, stackPtr, pushAddr, Operand.read, AddrMode.addr, AddrMode.reg64, condHolds_3, condHolds_4, condHolds_5, ← regs] <;> rfl
    · intro f hf
      exact hf.elim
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
    · simp only [atFlags, movR64M64Effect, storeEffect, storeAddrAt, pushEffect, callEffect, stackTop, stackPtr, pushAddr, Operand.read, AddrMode.addr, AddrMode.reg64, condHolds_3, condHolds_4, condHolds_5, ← regs, ← c, ← word] <;> rfl
    · simp only [atFlags, movR64M64Effect, storeEffect, storeAddrAt, pushEffect, callEffect, stackTop, stackPtr, pushAddr, Operand.read, AddrMode.addr, AddrMode.reg64, condHolds_3, condHolds_4, condHolds_5, ← regs, ← c, ← word] <;> rfl
    · intro f hf
      have atFlag : f = .CF := hf
      subst f
      all_goals
        refine ⟨_,rfl,?_⟩
        first | rfl | simp only [Effect.flag, StatusFlags.get, StatusFlagsOutcome.get, StatusFlagsOutcome.ofStatusFlags, decSpec, atFlags, movR64M64Effect, storeEffect, storeAddrAt, pushEffect, callEffect, stackTop, stackPtr, pushAddr, Operand.read, AddrMode.addr, AddrMode.reg64, condHolds_3, condHolds_4, condHolds_5, ← regs, ← c, ← word] <;> rfl
  · intro r
    apply Window.checkWrites
    repeat' constructor
    all_goals first | change 64 % 8 = 0; decide | change 64 / 8 = 8; decide | rfl))

scoped macro "safe_testR64R64_plain0_none_zero " eff:term:max : tactic => `(tactic| (
  apply ScalarRow.ofMatched (proc := $eff) (StackRow.register rfl rfl rfl)
  · inverse_raw_guard
  · inverse_kernel_guard
  · intro r k regs word flags
    constructor
    · simp only [atFlags, testR64R64Effect, storeEffect, storeAddrAt, pushEffect, callEffect, stackTop, stackPtr, pushAddr, Operand.read, AddrMode.addr, AddrMode.reg64, condHolds_3, condHolds_4, condHolds_5, ← regs] <;> rfl
    · simp only [atFlags, testR64R64Effect, storeEffect, storeAddrAt, pushEffect, callEffect, stackTop, stackPtr, pushAddr, Operand.read, AddrMode.addr, AddrMode.reg64, condHolds_3, condHolds_4, condHolds_5, ← regs] <;> rfl
    · intro f hf
      have atFlag : f = .ZF := hf
      subst f
      all_goals
        refine ⟨_,rfl,?_⟩
        first | rfl | simp only [Effect.flag, StatusFlags.get, StatusFlagsOutcome.get, StatusFlagsOutcome.ofStatusFlags, decSpec, atFlags, testR64R64Effect, storeEffect, storeAddrAt, pushEffect, callEffect, stackTop, stackPtr, pushAddr, Operand.read, AddrMode.addr, AddrMode.reg64, condHolds_3, condHolds_4, condHolds_5, ← regs] <;> rfl
  · intro r
    apply Window.checkWrites
    repeat' constructor
    all_goals first | change 0 % 8 = 0; decide | change 0 / 8 = 0; decide | rfl))

scoped macro "safe_leaR64_plain0_zero_zero " eff:term:max : tactic => `(tactic| (
  apply ScalarRow.ofMatched (proc := $eff) (StackRow.register rfl rfl rfl)
  · inverse_raw_guard
  · inverse_kernel_guard
  · intro r k regs word flags
    have z : (StatusFlags.ofRFLAGS r.RFLAGS).ZF = (StatusFlags.ofRFLAGS k.RFLAGS).ZF := flags .ZF rfl
    constructor
    · simp only [atFlags, leaR64Effect, storeEffect, storeAddrAt, pushEffect, callEffect, stackTop, stackPtr, pushAddr, Operand.read, AddrMode.addr, AddrMode.reg64, condHolds_3, condHolds_4, condHolds_5, ← regs, ← z] <;> rfl
    · simp only [atFlags, leaR64Effect, storeEffect, storeAddrAt, pushEffect, callEffect, stackTop, stackPtr, pushAddr, Operand.read, AddrMode.addr, AddrMode.reg64, condHolds_3, condHolds_4, condHolds_5, ← regs, ← z] <;> rfl
    · intro f hf
      have atFlag : f = .ZF := hf
      subst f
      all_goals
        refine ⟨_,rfl,?_⟩
        first | rfl | simp only [Effect.flag, StatusFlags.get, StatusFlagsOutcome.get, StatusFlagsOutcome.ofStatusFlags, decSpec, atFlags, leaR64Effect, storeEffect, storeAddrAt, pushEffect, callEffect, stackTop, stackPtr, pushAddr, Operand.read, AddrMode.addr, AddrMode.reg64, condHolds_3, condHolds_4, condHolds_5, ← regs, ← z] <;> rfl
  · intro r
    apply Window.checkWrites
    repeat' constructor
    all_goals first | change 0 % 8 = 0; decide | change 0 / 8 = 0; decide | rfl))

scoped macro "safe_movzxR32M8_read1_zero_zero " eff:term:max addr:term : tactic => `(tactic| (
  apply ScalarRow.ofMatched (proc := $eff) (StackRow.register rfl rfl rfl)
  · inverse_raw_guard
  · inverse_kernel_guard
  · intro r k regs word flags
    have z : (StatusFlags.ofRFLAGS r.RFLAGS).ZF = (StatusFlags.ofRFLAGS k.RFLAGS).ZF := flags .ZF rfl
    change memLoad r.external (($addr : Address).eval r) 8 = memLoad k.external (($addr : Address).eval k) 8 at word
    simp only [Address.eval,AddrMode.addr,AddrMode.reg64,Operand.read,stackPtr,← regs] at word
    constructor
    · simp only [atFlags, movzxR32M8Effect, storeEffect, storeAddrAt, pushEffect, callEffect, stackTop, stackPtr, pushAddr, Operand.read, AddrMode.addr, AddrMode.reg64, condHolds_3, condHolds_4, condHolds_5, ← regs, ← z, ← word] <;> rfl
    · simp only [atFlags, movzxR32M8Effect, storeEffect, storeAddrAt, pushEffect, callEffect, stackTop, stackPtr, pushAddr, Operand.read, AddrMode.addr, AddrMode.reg64, condHolds_3, condHolds_4, condHolds_5, ← regs, ← z, ← word] <;> rfl
    · intro f hf
      have atFlag : f = .ZF := hf
      subst f
      all_goals
        refine ⟨_,rfl,?_⟩
        first | rfl | simp only [Effect.flag, StatusFlags.get, StatusFlagsOutcome.get, StatusFlagsOutcome.ofStatusFlags, decSpec, atFlags, movzxR32M8Effect, storeEffect, storeAddrAt, pushEffect, callEffect, stackTop, stackPtr, pushAddr, Operand.read, AddrMode.addr, AddrMode.reg64, condHolds_3, condHolds_4, condHolds_5, ← regs, ← z, ← word] <;> rfl
  · intro r
    apply Window.checkWrites
    repeat' constructor
    all_goals first | change 8 % 8 = 0; decide | change 8 / 8 = 1; decide | rfl))

scoped macro "safe_setccM8_write1_zero_zero " eff:term:max : tactic => `(tactic| (
  apply ScalarRow.ofMatched (proc := $eff) (StackRow.register rfl rfl rfl)
  · inverse_raw_guard
  · inverse_kernel_guard
  · intro r k regs word flags
    have z : (StatusFlags.ofRFLAGS r.RFLAGS).ZF = (StatusFlags.ofRFLAGS k.RFLAGS).ZF := flags .ZF rfl
    constructor
    · simp only [atFlags, setccM8Effect, storeEffect, storeAddrAt, pushEffect, callEffect, stackTop, stackPtr, pushAddr, Operand.read, AddrMode.addr, AddrMode.reg64, condHolds_3, condHolds_4, condHolds_5, ← regs, ← z] <;> rfl
    · simp only [atFlags, setccM8Effect, storeEffect, storeAddrAt, pushEffect, callEffect, stackTop, stackPtr, pushAddr, Operand.read, AddrMode.addr, AddrMode.reg64, condHolds_3, condHolds_4, condHolds_5, ← regs, ← z] <;> rfl
    · intro f hf
      have atFlag : f = .ZF := hf
      subst f
      all_goals
        refine ⟨_,rfl,?_⟩
        first | rfl | simp only [Effect.flag, StatusFlags.get, StatusFlagsOutcome.get, StatusFlagsOutcome.ofStatusFlags, decSpec, atFlags, setccM8Effect, storeEffect, storeAddrAt, pushEffect, callEffect, stackTop, stackPtr, pushAddr, Operand.read, AddrMode.addr, AddrMode.reg64, condHolds_3, condHolds_4, condHolds_5, ← regs, ← z] <;> rfl
  · intro r
    apply Window.checkWrites
    repeat' constructor
    all_goals first | change 8 % 8 = 0; decide | change 8 / 8 = 1; decide | rfl))

scoped macro "safe_setccR8_plain0_zero_none " eff:term:max : tactic => `(tactic| (
  apply ScalarRow.ofMatched (proc := $eff) (StackRow.register rfl rfl rfl)
  · inverse_raw_guard
  · inverse_kernel_guard
  · intro r k regs word flags
    have z : (StatusFlags.ofRFLAGS r.RFLAGS).ZF = (StatusFlags.ofRFLAGS k.RFLAGS).ZF := flags .ZF rfl
    constructor
    · simp only [atFlags, setccR8Effect, storeEffect, storeAddrAt, pushEffect, callEffect, stackTop, stackPtr, pushAddr, Operand.read, AddrMode.addr, AddrMode.reg64, condHolds_3, condHolds_4, condHolds_5, ← regs, ← z] <;> rfl
    · simp only [atFlags, setccR8Effect, storeEffect, storeAddrAt, pushEffect, callEffect, stackTop, stackPtr, pushAddr, Operand.read, AddrMode.addr, AddrMode.reg64, condHolds_3, condHolds_4, condHolds_5, ← regs, ← z] <;> rfl
    · intro f hf
      exact hf.elim
  · intro r
    apply Window.checkWrites
    repeat' constructor
    all_goals first | change 0 % 8 = 0; decide | change 0 / 8 = 0; decide | rfl))

scoped macro "safe_cmpMImm8_read4_none_carry " eff:term:max addr:term : tactic => `(tactic| (
  apply ScalarRow.ofMatched (proc := $eff) (StackRow.register rfl rfl rfl)
  · inverse_raw_guard
  · inverse_kernel_guard
  · intro r k regs word flags
    change memLoad r.external (($addr : Address).eval r) 32 = memLoad k.external (($addr : Address).eval k) 32 at word
    simp only [Address.eval,AddrMode.addr,AddrMode.reg64,Operand.read,stackPtr,← regs] at word
    constructor
    · simp only [atFlags, cmpMImm8Effect, storeEffect, storeAddrAt, pushEffect, callEffect, stackTop, stackPtr, pushAddr, Operand.read, AddrMode.addr, AddrMode.reg64, condHolds_3, condHolds_4, condHolds_5, ← regs, ← word] <;> rfl
    · simp only [atFlags, cmpMImm8Effect, storeEffect, storeAddrAt, pushEffect, callEffect, stackTop, stackPtr, pushAddr, Operand.read, AddrMode.addr, AddrMode.reg64, condHolds_3, condHolds_4, condHolds_5, ← regs, ← word] <;> rfl
    · intro f hf
      have atFlag : f = .CF := hf
      subst f
      all_goals
        refine ⟨_,rfl,?_⟩
        first | rfl | simp only [Effect.flag, StatusFlags.get, StatusFlagsOutcome.get, StatusFlagsOutcome.ofStatusFlags, decSpec, atFlags, cmpMImm8Effect, storeEffect, storeAddrAt, pushEffect, callEffect, stackTop, stackPtr, pushAddr, Operand.read, AddrMode.addr, AddrMode.reg64, condHolds_3, condHolds_4, condHolds_5, ← regs, ← word] <;> rfl
  · intro r
    apply Window.checkWrites
    repeat' constructor
    all_goals first | change 32 % 8 = 0; decide | change 32 / 8 = 4; decide | rfl))

scoped macro "safe_cmpMImm8_read4_none_zero " eff:term:max addr:term : tactic => `(tactic| (
  apply ScalarRow.ofMatched (proc := $eff) (StackRow.register rfl rfl rfl)
  · inverse_raw_guard
  · inverse_kernel_guard
  · intro r k regs word flags
    change memLoad r.external (($addr : Address).eval r) 32 = memLoad k.external (($addr : Address).eval k) 32 at word
    simp only [Address.eval,AddrMode.addr,AddrMode.reg64,Operand.read,stackPtr,← regs] at word
    constructor
    · simp only [atFlags, cmpMImm8Effect, storeEffect, storeAddrAt, pushEffect, callEffect, stackTop, stackPtr, pushAddr, Operand.read, AddrMode.addr, AddrMode.reg64, condHolds_3, condHolds_4, condHolds_5, ← regs, ← word] <;> rfl
    · simp only [atFlags, cmpMImm8Effect, storeEffect, storeAddrAt, pushEffect, callEffect, stackTop, stackPtr, pushAddr, Operand.read, AddrMode.addr, AddrMode.reg64, condHolds_3, condHolds_4, condHolds_5, ← regs, ← word] <;> rfl
    · intro f hf
      have atFlag : f = .ZF := hf
      subst f
      all_goals
        refine ⟨_,rfl,?_⟩
        first | rfl | simp only [Effect.flag, StatusFlags.get, StatusFlagsOutcome.get, StatusFlagsOutcome.ofStatusFlags, decSpec, atFlags, cmpMImm8Effect, storeEffect, storeAddrAt, pushEffect, callEffect, stackTop, stackPtr, pushAddr, Operand.read, AddrMode.addr, AddrMode.reg64, condHolds_3, condHolds_4, condHolds_5, ← regs, ← word] <;> rfl
  · intro r
    apply Window.checkWrites
    repeat' constructor
    all_goals first | change 32 % 8 = 0; decide | change 32 / 8 = 4; decide | rfl))

scoped macro "safe_movR32M32Low_read4_none_none " eff:term:max addr:term : tactic => `(tactic| (
  apply ScalarRow.ofMatched (proc := $eff) (StackRow.register rfl rfl rfl)
  · inverse_raw_guard
  · inverse_kernel_guard
  · intro r k regs word flags
    change memLoad r.external (($addr : Address).eval r) 32 = memLoad k.external (($addr : Address).eval k) 32 at word
    simp only [Address.eval,AddrMode.addr,AddrMode.reg64,Operand.read,stackPtr,← regs] at word
    constructor
    · simp only [atFlags, movR32M32LowEffect, storeEffect, storeAddrAt, pushEffect, callEffect, stackTop, stackPtr, pushAddr, Operand.read, AddrMode.addr, AddrMode.reg64, condHolds_3, condHolds_4, condHolds_5, ← regs, ← word] <;> rfl
    · simp only [atFlags, movR32M32LowEffect, storeEffect, storeAddrAt, pushEffect, callEffect, stackTop, stackPtr, pushAddr, Operand.read, AddrMode.addr, AddrMode.reg64, condHolds_3, condHolds_4, condHolds_5, ← regs, ← word] <;> rfl
    · intro f hf
      exact hf.elim
  · intro r
    apply Window.checkWrites
    repeat' constructor
    all_goals first | change 32 % 8 = 0; decide | change 32 / 8 = 4; decide | rfl))

scoped macro "safe_decR64_plain0_none_none " eff:term:max : tactic => `(tactic| (
  apply ScalarRow.ofMatched (proc := $eff) (StackRow.register rfl rfl rfl)
  · inverse_raw_guard
  · inverse_kernel_guard
  · intro r k regs word flags
    constructor
    · simp only [atFlags, decR64Effect, storeEffect, storeAddrAt, pushEffect, callEffect, stackTop, stackPtr, pushAddr, Operand.read, AddrMode.addr, AddrMode.reg64, condHolds_3, condHolds_4, condHolds_5, ← regs] <;> rfl
    · simp only [atFlags, decR64Effect, storeEffect, storeAddrAt, pushEffect, callEffect, stackTop, stackPtr, pushAddr, Operand.read, AddrMode.addr, AddrMode.reg64, condHolds_3, condHolds_4, condHolds_5, ← regs] <;> rfl
    · intro f hf
      exact hf.elim
  · intro r
    apply Window.checkWrites
    repeat' constructor
    all_goals first | change 0 % 8 = 0; decide | change 0 / 8 = 0; decide | rfl))

scoped macro "safe_subR64Imm32_plain0_none_none " eff:term:max : tactic => `(tactic| (
  apply ScalarRow.ofMatched (proc := $eff) (StackRow.register rfl rfl rfl)
  · inverse_raw_guard
  · inverse_kernel_guard
  · intro r k regs word flags
    constructor
    · simp only [atFlags, subR64Imm32Effect, storeEffect, storeAddrAt, pushEffect, callEffect, stackTop, stackPtr, pushAddr, Operand.read, AddrMode.addr, AddrMode.reg64, condHolds_3, condHolds_4, condHolds_5, ← regs] <;> rfl
    · simp only [atFlags, subR64Imm32Effect, storeEffect, storeAddrAt, pushEffect, callEffect, stackTop, stackPtr, pushAddr, Operand.read, AddrMode.addr, AddrMode.reg64, condHolds_3, condHolds_4, condHolds_5, ← regs] <;> rfl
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
    · simp only [atFlags, movR64Imm64Effect, storeEffect, storeAddrAt, pushEffect, callEffect, stackTop, stackPtr, pushAddr, Operand.read, AddrMode.addr, AddrMode.reg64, condHolds_3, condHolds_4, condHolds_5, ← regs] <;> rfl
    · simp only [atFlags, movR64Imm64Effect, storeEffect, storeAddrAt, pushEffect, callEffect, stackTop, stackPtr, pushAddr, Operand.read, AddrMode.addr, AddrMode.reg64, condHolds_3, condHolds_4, condHolds_5, ← regs] <;> rfl
    · intro f hf
      exact hf.elim
  · intro r
    apply Window.checkWrites
    repeat' constructor
    all_goals first | change 0 % 8 = 0; decide | change 0 / 8 = 0; decide | rfl))

scoped macro "safe_movM8Imm8_write1_none_none " eff:term:max : tactic => `(tactic| (
  apply ScalarRow.ofMatched (proc := $eff) (StackRow.register rfl rfl rfl)
  · inverse_raw_guard
  · inverse_kernel_guard
  · intro r k regs word flags
    constructor
    · simp only [atFlags, movM8Imm8Effect, storeEffect, storeAddrAt, pushEffect, callEffect, stackTop, stackPtr, pushAddr, Operand.read, AddrMode.addr, AddrMode.reg64, condHolds_3, condHolds_4, condHolds_5, ← regs] <;> rfl
    · simp only [atFlags, movM8Imm8Effect, storeEffect, storeAddrAt, pushEffect, callEffect, stackTop, stackPtr, pushAddr, Operand.read, AddrMode.addr, AddrMode.reg64, condHolds_3, condHolds_4, condHolds_5, ← regs] <;> rfl
    · intro f hf
      exact hf.elim
  · intro r
    apply Window.checkWrites
    repeat' constructor
    all_goals first | change 8 % 8 = 0; decide | change 8 / 8 = 1; decide | rfl))

scoped macro "safe_movM64Imm32_write8_none_none " eff:term:max : tactic => `(tactic| (
  apply ScalarRow.ofMatched (proc := $eff) (StackRow.register rfl rfl rfl)
  · inverse_raw_guard
  · inverse_kernel_guard
  · intro r k regs word flags
    constructor
    · simp only [atFlags, movM64Imm32Effect, storeEffect, storeAddrAt, pushEffect, callEffect, stackTop, stackPtr, pushAddr, Operand.read, AddrMode.addr, AddrMode.reg64, condHolds_3, condHolds_4, condHolds_5, ← regs] <;> rfl
    · simp only [atFlags, movM64Imm32Effect, storeEffect, storeAddrAt, pushEffect, callEffect, stackTop, stackPtr, pushAddr, Operand.read, AddrMode.addr, AddrMode.reg64, condHolds_3, condHolds_4, condHolds_5, ← regs] <;> rfl
    · intro f hf
      exact hf.elim
  · intro r
    apply Window.checkWrites
    repeat' constructor
    all_goals first | change 64 % 8 = 0; decide | change 64 / 8 = 8; decide | rfl))

scoped macro "safe_jmp_plain0_none_none " eff:term:max : tactic => `(tactic| (
  apply ScalarRow.ofMatched (proc := $eff) (StackRow.register rfl rfl rfl)
  · inverse_raw_guard
  · inverse_kernel_guard
  · intro r k regs word flags
    constructor
    · simp only [atFlags, jmpEffect, storeEffect, storeAddrAt, pushEffect, callEffect, stackTop, stackPtr, pushAddr, Operand.read, AddrMode.addr, AddrMode.reg64, condHolds_3, condHolds_4, condHolds_5, ← regs] <;> rfl
    · simp only [atFlags, jmpEffect, storeEffect, storeAddrAt, pushEffect, callEffect, stackTop, stackPtr, pushAddr, Operand.read, AddrMode.addr, AddrMode.reg64, condHolds_3, condHolds_4, condHolds_5, ← regs] <;> rfl
    · intro f hf
      exact hf.elim
  · intro r
    apply Window.checkWrites
    repeat' constructor
    all_goals first | change 0 % 8 = 0; decide | change 0 / 8 = 0; decide | rfl))

scoped macro "safe_movR32M32_read4_none_none " eff:term:max addr:term : tactic => `(tactic| (
  apply ScalarRow.ofMatched (proc := $eff) (StackRow.register rfl rfl rfl)
  · inverse_raw_guard
  · inverse_kernel_guard
  · intro r k regs word flags
    change memLoad r.external (($addr : Address).eval r) 32 = memLoad k.external (($addr : Address).eval k) 32 at word
    simp only [Address.eval,AddrMode.addr,AddrMode.reg64,Operand.read,stackPtr,← regs] at word
    constructor
    · simp only [atFlags, movR32M32Effect, storeEffect, storeAddrAt, pushEffect, callEffect, stackTop, stackPtr, pushAddr, Operand.read, AddrMode.addr, AddrMode.reg64, condHolds_3, condHolds_4, condHolds_5, ← regs, ← word] <;> rfl
    · simp only [atFlags, movR32M32Effect, storeEffect, storeAddrAt, pushEffect, callEffect, stackTop, stackPtr, pushAddr, Operand.read, AddrMode.addr, AddrMode.reg64, condHolds_3, condHolds_4, condHolds_5, ← regs, ← word] <;> rfl
    · intro f hf
      exact hf.elim
  · intro r
    apply Window.checkWrites
    repeat' constructor
    all_goals first | change 32 % 8 = 0; decide | change 32 / 8 = 4; decide | rfl))

scoped macro "safe_subR32R32_plain0_none_zero " eff:term:max : tactic => `(tactic| (
  apply ScalarRow.ofMatched (proc := $eff) (StackRow.register rfl rfl rfl)
  · inverse_raw_guard
  · inverse_kernel_guard
  · intro r k regs word flags
    constructor
    · simp only [atFlags, subR32R32Effect, storeEffect, storeAddrAt, pushEffect, callEffect, stackTop, stackPtr, pushAddr, Operand.read, AddrMode.addr, AddrMode.reg64, condHolds_3, condHolds_4, condHolds_5, ← regs] <;> rfl
    · simp only [atFlags, subR32R32Effect, storeEffect, storeAddrAt, pushEffect, callEffect, stackTop, stackPtr, pushAddr, Operand.read, AddrMode.addr, AddrMode.reg64, condHolds_3, condHolds_4, condHolds_5, ← regs] <;> rfl
    · intro f hf
      have atFlag : f = .ZF := hf
      subst f
      all_goals
        refine ⟨_,rfl,?_⟩
        first | rfl | simp only [Effect.flag, StatusFlags.get, StatusFlagsOutcome.get, StatusFlagsOutcome.ofStatusFlags, decSpec, atFlags, subR32R32Effect, storeEffect, storeAddrAt, pushEffect, callEffect, stackTop, stackPtr, pushAddr, Operand.read, AddrMode.addr, AddrMode.reg64, condHolds_3, condHolds_4, condHolds_5, ← regs] <;> rfl
  · intro r
    apply Window.checkWrites
    repeat' constructor
    all_goals first | change 0 % 8 = 0; decide | change 0 / 8 = 0; decide | rfl))

scoped macro "safe_movR64Imm64_plain0_zero_zero " eff:term:max : tactic => `(tactic| (
  apply ScalarRow.ofMatched (proc := $eff) (StackRow.register rfl rfl rfl)
  · inverse_raw_guard
  · inverse_kernel_guard
  · intro r k regs word flags
    have z : (StatusFlags.ofRFLAGS r.RFLAGS).ZF = (StatusFlags.ofRFLAGS k.RFLAGS).ZF := flags .ZF rfl
    constructor
    · simp only [atFlags, movR64Imm64Effect, storeEffect, storeAddrAt, pushEffect, callEffect, stackTop, stackPtr, pushAddr, Operand.read, AddrMode.addr, AddrMode.reg64, condHolds_3, condHolds_4, condHolds_5, ← regs, ← z] <;> rfl
    · simp only [atFlags, movR64Imm64Effect, storeEffect, storeAddrAt, pushEffect, callEffect, stackTop, stackPtr, pushAddr, Operand.read, AddrMode.addr, AddrMode.reg64, condHolds_3, condHolds_4, condHolds_5, ← regs, ← z] <;> rfl
    · intro f hf
      have atFlag : f = .ZF := hf
      subst f
      all_goals
        refine ⟨_,rfl,?_⟩
        first | rfl | simp only [Effect.flag, StatusFlags.get, StatusFlagsOutcome.get, StatusFlagsOutcome.ofStatusFlags, decSpec, atFlags, movR64Imm64Effect, storeEffect, storeAddrAt, pushEffect, callEffect, stackTop, stackPtr, pushAddr, Operand.read, AddrMode.addr, AddrMode.reg64, condHolds_3, condHolds_4, condHolds_5, ← regs, ← z] <;> rfl
  · intro r
    apply Window.checkWrites
    repeat' constructor
    all_goals first | change 0 % 8 = 0; decide | change 0 / 8 = 0; decide | rfl))

scoped macro "safe_notR32_plain0_none_none " eff:term:max : tactic => `(tactic| (
  apply ScalarRow.ofMatched (proc := $eff) (StackRow.register rfl rfl rfl)
  · inverse_raw_guard
  · inverse_kernel_guard
  · intro r k regs word flags
    constructor
    · simp only [atFlags, notR32Effect, storeEffect, storeAddrAt, pushEffect, callEffect, stackTop, stackPtr, pushAddr, Operand.read, AddrMode.addr, AddrMode.reg64, condHolds_3, condHolds_4, condHolds_5, ← regs] <;> rfl
    · simp only [atFlags, notR32Effect, storeEffect, storeAddrAt, pushEffect, callEffect, stackTop, stackPtr, pushAddr, Operand.read, AddrMode.addr, AddrMode.reg64, condHolds_3, condHolds_4, condHolds_5, ← regs] <;> rfl
    · intro f hf
      exact hf.elim
  · intro r
    apply Window.checkWrites
    repeat' constructor
    all_goals first | change 0 % 8 = 0; decide | change 0 / 8 = 0; decide | rfl))

scoped macro "safe_leaR32_plain0_none_none " eff:term:max : tactic => `(tactic| (
  apply ScalarRow.ofMatched (proc := $eff) (StackRow.register rfl rfl rfl)
  · inverse_raw_guard
  · inverse_kernel_guard
  · intro r k regs word flags
    constructor
    · simp only [atFlags, leaR32Effect, storeEffect, storeAddrAt, pushEffect, callEffect, stackTop, stackPtr, pushAddr, Operand.read, AddrMode.addr, AddrMode.reg64, condHolds_3, condHolds_4, condHolds_5, ← regs] <;> rfl
    · simp only [atFlags, leaR32Effect, storeEffect, storeAddrAt, pushEffect, callEffect, stackTop, stackPtr, pushAddr, Operand.read, AddrMode.addr, AddrMode.reg64, condHolds_3, condHolds_4, condHolds_5, ← regs] <;> rfl
    · intro f hf
      exact hf.elim
  · intro r
    apply Window.checkWrites
    repeat' constructor
    all_goals first | change 0 % 8 = 0; decide | change 0 / 8 = 0; decide | rfl))

scoped macro "safe_andR32R32_plain0_none_none " eff:term:max : tactic => `(tactic| (
  apply ScalarRow.ofMatched (proc := $eff) (StackRow.register rfl rfl rfl)
  · inverse_raw_guard
  · inverse_kernel_guard
  · intro r k regs word flags
    constructor
    · simp only [atFlags, andR32R32Effect, storeEffect, storeAddrAt, pushEffect, callEffect, stackTop, stackPtr, pushAddr, Operand.read, AddrMode.addr, AddrMode.reg64, condHolds_3, condHolds_4, condHolds_5, ← regs] <;> rfl
    · simp only [atFlags, andR32R32Effect, storeEffect, storeAddrAt, pushEffect, callEffect, stackTop, stackPtr, pushAddr, Operand.read, AddrMode.addr, AddrMode.reg64, condHolds_3, condHolds_4, condHolds_5, ← regs] <;> rfl
    · intro f hf
      exact hf.elim
  · intro r
    apply Window.checkWrites
    repeat' constructor
    all_goals first | change 0 % 8 = 0; decide | change 0 / 8 = 0; decide | rfl))

scoped macro "safe_shrR32_plain0_none_none " eff:term:max : tactic => `(tactic| (
  apply ScalarRow.ofMatched (proc := $eff) (StackRow.register rfl rfl rfl)
  · inverse_raw_guard
  · inverse_kernel_guard
  · intro r k regs word flags
    constructor
    · simp only [atFlags, shrR32Effect, storeEffect, storeAddrAt, pushEffect, callEffect, stackTop, stackPtr, pushAddr, Operand.read, AddrMode.addr, AddrMode.reg64, condHolds_3, condHolds_4, condHolds_5, ← regs] <;> rfl
    · simp only [atFlags, shrR32Effect, storeEffect, storeAddrAt, pushEffect, callEffect, stackTop, stackPtr, pushAddr, Operand.read, AddrMode.addr, AddrMode.reg64, condHolds_3, condHolds_4, condHolds_5, ← regs] <;> rfl
    · intro f hf
      exact hf.elim
  · intro r
    apply Window.checkWrites
    repeat' constructor
    all_goals first | change 0 % 8 = 0; decide | change 0 / 8 = 0; decide | rfl))

scoped macro "safe_negR32_plain0_none_none " eff:term:max : tactic => `(tactic| (
  apply ScalarRow.ofMatched (proc := $eff) (StackRow.register rfl rfl rfl)
  · inverse_raw_guard
  · inverse_kernel_guard
  · intro r k regs word flags
    constructor
    · simp only [atFlags, negR32Effect, storeEffect, storeAddrAt, pushEffect, callEffect, stackTop, stackPtr, pushAddr, Operand.read, AddrMode.addr, AddrMode.reg64, condHolds_3, condHolds_4, condHolds_5, ← regs] <;> rfl
    · simp only [atFlags, negR32Effect, storeEffect, storeAddrAt, pushEffect, callEffect, stackTop, stackPtr, pushAddr, Operand.read, AddrMode.addr, AddrMode.reg64, condHolds_3, condHolds_4, condHolds_5, ← regs] <;> rfl
    · intro f hf
      exact hf.elim
  · intro r
    apply Window.checkWrites
    repeat' constructor
    all_goals first | change 0 % 8 = 0; decide | change 0 / 8 = 0; decide | rfl))

scoped macro "safe_xorR32Imm8_plain0_none_none " eff:term:max : tactic => `(tactic| (
  apply ScalarRow.ofMatched (proc := $eff) (StackRow.register rfl rfl rfl)
  · inverse_raw_guard
  · inverse_kernel_guard
  · intro r k regs word flags
    constructor
    · simp only [atFlags, xorR32Imm8Effect, storeEffect, storeAddrAt, pushEffect, callEffect, stackTop, stackPtr, pushAddr, Operand.read, AddrMode.addr, AddrMode.reg64, condHolds_3, condHolds_4, condHolds_5, ← regs] <;> rfl
    · simp only [atFlags, xorR32Imm8Effect, storeEffect, storeAddrAt, pushEffect, callEffect, stackTop, stackPtr, pushAddr, Operand.read, AddrMode.addr, AddrMode.reg64, condHolds_3, condHolds_4, condHolds_5, ← regs] <;> rfl
    · intro f hf
      exact hf.elim
  · intro r
    apply Window.checkWrites
    repeat' constructor
    all_goals first | change 0 % 8 = 0; decide | change 0 / 8 = 0; decide | rfl))

scoped macro "safe_xorR32Imm8_plain0_none_zero " eff:term:max : tactic => `(tactic| (
  apply ScalarRow.ofMatched (proc := $eff) (StackRow.register rfl rfl rfl)
  · inverse_raw_guard
  · inverse_kernel_guard
  · intro r k regs word flags
    constructor
    · simp only [atFlags, xorR32Imm8Effect, storeEffect, storeAddrAt, pushEffect, callEffect, stackTop, stackPtr, pushAddr, Operand.read, AddrMode.addr, AddrMode.reg64, condHolds_3, condHolds_4, condHolds_5, ← regs] <;> rfl
    · simp only [atFlags, xorR32Imm8Effect, storeEffect, storeAddrAt, pushEffect, callEffect, stackTop, stackPtr, pushAddr, Operand.read, AddrMode.addr, AddrMode.reg64, condHolds_3, condHolds_4, condHolds_5, ← regs] <;> rfl
    · intro f hf
      have atFlag : f = .ZF := hf
      subst f
      all_goals
        refine ⟨_,rfl,?_⟩
        first | rfl | simp only [Effect.flag, StatusFlags.get, StatusFlagsOutcome.get, StatusFlagsOutcome.ofStatusFlags, decSpec, atFlags, xorR32Imm8Effect, storeEffect, storeAddrAt, pushEffect, callEffect, stackTop, stackPtr, pushAddr, Operand.read, AddrMode.addr, AddrMode.reg64, condHolds_3, condHolds_4, condHolds_5, ← regs] <;> rfl
  · intro r
    apply Window.checkWrites
    repeat' constructor
    all_goals first | change 0 % 8 = 0; decide | change 0 / 8 = 0; decide | rfl))

scoped macro "safe_movR64M64_read8_zero_zero " eff:term:max addr:term : tactic => `(tactic| (
  apply ScalarRow.ofMatched (proc := $eff) (StackRow.register rfl rfl rfl)
  · inverse_raw_guard
  · inverse_kernel_guard
  · intro r k regs word flags
    have z : (StatusFlags.ofRFLAGS r.RFLAGS).ZF = (StatusFlags.ofRFLAGS k.RFLAGS).ZF := flags .ZF rfl
    change memLoad r.external (($addr : Address).eval r) 64 = memLoad k.external (($addr : Address).eval k) 64 at word
    simp only [Address.eval,AddrMode.addr,AddrMode.reg64,Operand.read,stackPtr,← regs] at word
    constructor
    · simp only [atFlags, movR64M64Effect, storeEffect, storeAddrAt, pushEffect, callEffect, stackTop, stackPtr, pushAddr, Operand.read, AddrMode.addr, AddrMode.reg64, condHolds_3, condHolds_4, condHolds_5, ← regs, ← z, ← word] <;> rfl
    · simp only [atFlags, movR64M64Effect, storeEffect, storeAddrAt, pushEffect, callEffect, stackTop, stackPtr, pushAddr, Operand.read, AddrMode.addr, AddrMode.reg64, condHolds_3, condHolds_4, condHolds_5, ← regs, ← z, ← word] <;> rfl
    · intro f hf
      have atFlag : f = .ZF := hf
      subst f
      all_goals
        refine ⟨_,rfl,?_⟩
        first | rfl | simp only [Effect.flag, StatusFlags.get, StatusFlagsOutcome.get, StatusFlagsOutcome.ofStatusFlags, decSpec, atFlags, movR64M64Effect, storeEffect, storeAddrAt, pushEffect, callEffect, stackTop, stackPtr, pushAddr, Operand.read, AddrMode.addr, AddrMode.reg64, condHolds_3, condHolds_4, condHolds_5, ← regs, ← z, ← word] <;> rfl
  · intro r
    apply Window.checkWrites
    repeat' constructor
    all_goals first | change 64 % 8 = 0; decide | change 64 / 8 = 8; decide | rfl))

scoped macro "safe_movM8R8_write1_zero_zero " eff:term:max : tactic => `(tactic| (
  apply ScalarRow.ofMatched (proc := $eff) (StackRow.register rfl rfl rfl)
  · inverse_raw_guard
  · inverse_kernel_guard
  · intro r k regs word flags
    have z : (StatusFlags.ofRFLAGS r.RFLAGS).ZF = (StatusFlags.ofRFLAGS k.RFLAGS).ZF := flags .ZF rfl
    constructor
    · simp only [atFlags, movM8R8Effect, storeEffect, storeAddrAt, pushEffect, callEffect, stackTop, stackPtr, pushAddr, Operand.read, AddrMode.addr, AddrMode.reg64, condHolds_3, condHolds_4, condHolds_5, ← regs, ← z] <;> rfl
    · simp only [atFlags, movM8R8Effect, storeEffect, storeAddrAt, pushEffect, callEffect, stackTop, stackPtr, pushAddr, Operand.read, AddrMode.addr, AddrMode.reg64, condHolds_3, condHolds_4, condHolds_5, ← regs, ← z] <;> rfl
    · intro f hf
      have atFlag : f = .ZF := hf
      subst f
      all_goals
        refine ⟨_,rfl,?_⟩
        first | rfl | simp only [Effect.flag, StatusFlags.get, StatusFlagsOutcome.get, StatusFlagsOutcome.ofStatusFlags, decSpec, atFlags, movM8R8Effect, storeEffect, storeAddrAt, pushEffect, callEffect, stackTop, stackPtr, pushAddr, Operand.read, AddrMode.addr, AddrMode.reg64, condHolds_3, condHolds_4, condHolds_5, ← regs, ← z] <;> rfl
  · intro r
    apply Window.checkWrites
    repeat' constructor
    all_goals first | change 8 % 8 = 0; decide | change 8 / 8 = 1; decide | rfl))

scoped macro "safe_movM32R32_write4_zero_zero " eff:term:max : tactic => `(tactic| (
  apply ScalarRow.ofMatched (proc := $eff) (StackRow.register rfl rfl rfl)
  · inverse_raw_guard
  · inverse_kernel_guard
  · intro r k regs word flags
    have z : (StatusFlags.ofRFLAGS r.RFLAGS).ZF = (StatusFlags.ofRFLAGS k.RFLAGS).ZF := flags .ZF rfl
    constructor
    · simp only [atFlags, movM32R32Effect, storeEffect, storeAddrAt, pushEffect, callEffect, stackTop, stackPtr, pushAddr, Operand.read, AddrMode.addr, AddrMode.reg64, condHolds_3, condHolds_4, condHolds_5, ← regs, ← z] <;> rfl
    · simp only [atFlags, movM32R32Effect, storeEffect, storeAddrAt, pushEffect, callEffect, stackTop, stackPtr, pushAddr, Operand.read, AddrMode.addr, AddrMode.reg64, condHolds_3, condHolds_4, condHolds_5, ← regs, ← z] <;> rfl
    · intro f hf
      have atFlag : f = .ZF := hf
      subst f
      all_goals
        refine ⟨_,rfl,?_⟩
        first | rfl | simp only [Effect.flag, StatusFlags.get, StatusFlagsOutcome.get, StatusFlagsOutcome.ofStatusFlags, decSpec, atFlags, movM32R32Effect, storeEffect, storeAddrAt, pushEffect, callEffect, stackTop, stackPtr, pushAddr, Operand.read, AddrMode.addr, AddrMode.reg64, condHolds_3, condHolds_4, condHolds_5, ← regs, ← z] <;> rfl
  · intro r
    apply Window.checkWrites
    repeat' constructor
    all_goals first | change 32 % 8 = 0; decide | change 32 / 8 = 4; decide | rfl))

scoped macro "safe_nop_plain0_none_none " eff:term:max : tactic => `(tactic| (
  apply ScalarRow.ofMatched (proc := $eff) (StackRow.register rfl rfl rfl)
  · inverse_raw_guard
  · inverse_kernel_guard
  · intro r k regs word flags
    constructor
    · simp only [atFlags, nopEffect, storeEffect, storeAddrAt, pushEffect, callEffect, stackTop, stackPtr, pushAddr, Operand.read, AddrMode.addr, AddrMode.reg64, condHolds_3, condHolds_4, condHolds_5, ← regs] <;> rfl
    · simp only [atFlags, nopEffect, storeEffect, storeAddrAt, pushEffect, callEffect, stackTop, stackPtr, pushAddr, Operand.read, AddrMode.addr, AddrMode.reg64, condHolds_3, condHolds_4, condHolds_5, ← regs] <;> rfl
    · intro f hf
      exact hf.elim
  · intro r
    apply Window.checkWrites
    repeat' constructor
    all_goals first | change 0 % 8 = 0; decide | change 0 / 8 = 0; decide | rfl))

scoped macro "safe_decR32_plain0_none_zero " eff:term:max : tactic => `(tactic| (
  apply ScalarRow.ofMatched (proc := $eff) (StackRow.register rfl rfl rfl)
  · inverse_raw_guard
  · inverse_kernel_guard
  · intro r k regs word flags
    constructor
    · simp only [atFlags, decR32Effect, storeEffect, storeAddrAt, pushEffect, callEffect, stackTop, stackPtr, pushAddr, Operand.read, AddrMode.addr, AddrMode.reg64, condHolds_3, condHolds_4, condHolds_5, ← regs] <;> rfl
    · simp only [atFlags, decR32Effect, storeEffect, storeAddrAt, pushEffect, callEffect, stackTop, stackPtr, pushAddr, Operand.read, AddrMode.addr, AddrMode.reg64, condHolds_3, condHolds_4, condHolds_5, ← regs] <;> rfl
    · intro f hf
      have atFlag : f = .ZF := hf
      subst f
      all_goals
        refine ⟨_,rfl,?_⟩
        first | rfl | simp only [Effect.flag, StatusFlags.get, StatusFlagsOutcome.get, StatusFlagsOutcome.ofStatusFlags, decSpec, atFlags, decR32Effect, storeEffect, storeAddrAt, pushEffect, callEffect, stackTop, stackPtr, pushAddr, Operand.read, AddrMode.addr, AddrMode.reg64, condHolds_3, condHolds_4, condHolds_5, ← regs] <;> rfl
  · intro r
    apply Window.checkWrites
    repeat' constructor
    all_goals first | change 0 % 8 = 0; decide | change 0 / 8 = 0; decide | rfl))

scoped macro "safe_orR64M64_read8_none_none " eff:term:max addr:term : tactic => `(tactic| (
  apply ScalarRow.ofMatched (proc := $eff) (StackRow.register rfl rfl rfl)
  · inverse_raw_guard
  · inverse_kernel_guard
  · intro r k regs word flags
    change memLoad r.external (($addr : Address).eval r) 64 = memLoad k.external (($addr : Address).eval k) 64 at word
    simp only [Address.eval,AddrMode.addr,AddrMode.reg64,Operand.read,stackPtr,← regs] at word
    constructor
    · simp only [atFlags, orR64M64Effect, storeEffect, storeAddrAt, pushEffect, callEffect, stackTop, stackPtr, pushAddr, Operand.read, AddrMode.addr, AddrMode.reg64, condHolds_3, condHolds_4, condHolds_5, ← regs, ← word] <;> rfl
    · simp only [atFlags, orR64M64Effect, storeEffect, storeAddrAt, pushEffect, callEffect, stackTop, stackPtr, pushAddr, Operand.read, AddrMode.addr, AddrMode.reg64, condHolds_3, condHolds_4, condHolds_5, ← regs, ← word] <;> rfl
    · intro f hf
      exact hf.elim
  · intro r
    apply Window.checkWrites
    repeat' constructor
    all_goals first | change 64 % 8 = 0; decide | change 64 / 8 = 8; decide | rfl))

scoped macro "safe_orR64M64_read8_none_zero " eff:term:max addr:term : tactic => `(tactic| (
  apply ScalarRow.ofMatched (proc := $eff) (StackRow.register rfl rfl rfl)
  · inverse_raw_guard
  · inverse_kernel_guard
  · intro r k regs word flags
    change memLoad r.external (($addr : Address).eval r) 64 = memLoad k.external (($addr : Address).eval k) 64 at word
    simp only [Address.eval,AddrMode.addr,AddrMode.reg64,Operand.read,stackPtr,← regs] at word
    constructor
    · simp only [atFlags, orR64M64Effect, storeEffect, storeAddrAt, pushEffect, callEffect, stackTop, stackPtr, pushAddr, Operand.read, AddrMode.addr, AddrMode.reg64, condHolds_3, condHolds_4, condHolds_5, ← regs, ← word] <;> rfl
    · simp only [atFlags, orR64M64Effect, storeEffect, storeAddrAt, pushEffect, callEffect, stackTop, stackPtr, pushAddr, Operand.read, AddrMode.addr, AddrMode.reg64, condHolds_3, condHolds_4, condHolds_5, ← regs, ← word] <;> rfl
    · intro f hf
      have atFlag : f = .ZF := hf
      subst f
      all_goals
        refine ⟨_,rfl,?_⟩
        first | rfl | simp only [Effect.flag, StatusFlags.get, StatusFlagsOutcome.get, StatusFlagsOutcome.ofStatusFlags, decSpec, atFlags, orR64M64Effect, storeEffect, storeAddrAt, pushEffect, callEffect, stackTop, stackPtr, pushAddr, Operand.read, AddrMode.addr, AddrMode.reg64, condHolds_3, condHolds_4, condHolds_5, ← regs, ← word] <;> rfl
  · intro r
    apply Window.checkWrites
    repeat' constructor
    all_goals first | change 64 % 8 = 0; decide | change 64 / 8 = 8; decide | rfl))

scoped macro "safe_xorR64Imm8_plain0_none_none " eff:term:max : tactic => `(tactic| (
  apply ScalarRow.ofMatched (proc := $eff) (StackRow.register rfl rfl rfl)
  · inverse_raw_guard
  · inverse_kernel_guard
  · intro r k regs word flags
    constructor
    · simp only [atFlags, xorR64Imm8Effect, storeEffect, storeAddrAt, pushEffect, callEffect, stackTop, stackPtr, pushAddr, Operand.read, AddrMode.addr, AddrMode.reg64, condHolds_3, condHolds_4, condHolds_5, ← regs] <;> rfl
    · simp only [atFlags, xorR64Imm8Effect, storeEffect, storeAddrAt, pushEffect, callEffect, stackTop, stackPtr, pushAddr, Operand.read, AddrMode.addr, AddrMode.reg64, condHolds_3, condHolds_4, condHolds_5, ← regs] <;> rfl
    · intro f hf
      exact hf.elim
  · intro r
    apply Window.checkWrites
    repeat' constructor
    all_goals first | change 0 % 8 = 0; decide | change 0 / 8 = 0; decide | rfl))

scoped macro "safe_addR64Imm32_plain0_none_none " eff:term:max : tactic => `(tactic| (
  apply ScalarRow.ofMatched (proc := $eff) (StackRow.register rfl rfl rfl)
  · inverse_raw_guard
  · inverse_kernel_guard
  · intro r k regs word flags
    constructor
    · simp only [atFlags, addR64Imm32Effect, storeEffect, storeAddrAt, pushEffect, callEffect, stackTop, stackPtr, pushAddr, Operand.read, AddrMode.addr, AddrMode.reg64, condHolds_3, condHolds_4, condHolds_5, ← regs] <;> rfl
    · simp only [atFlags, addR64Imm32Effect, storeEffect, storeAddrAt, pushEffect, callEffect, stackTop, stackPtr, pushAddr, Operand.read, AddrMode.addr, AddrMode.reg64, condHolds_3, condHolds_4, condHolds_5, ← regs] <;> rfl
    · intro f hf
      exact hf.elim
  · intro r
    apply Window.checkWrites
    repeat' constructor
    all_goals first | change 0 % 8 = 0; decide | change 0 / 8 = 0; decide | rfl))

scoped macro "safe_orR64R64_plain0_none_zero " eff:term:max : tactic => `(tactic| (
  apply ScalarRow.ofMatched (proc := $eff) (StackRow.register rfl rfl rfl)
  · inverse_raw_guard
  · inverse_kernel_guard
  · intro r k regs word flags
    constructor
    · simp only [atFlags, orR64R64Effect, storeEffect, storeAddrAt, pushEffect, callEffect, stackTop, stackPtr, pushAddr, Operand.read, AddrMode.addr, AddrMode.reg64, condHolds_3, condHolds_4, condHolds_5, ← regs] <;> rfl
    · simp only [atFlags, orR64R64Effect, storeEffect, storeAddrAt, pushEffect, callEffect, stackTop, stackPtr, pushAddr, Operand.read, AddrMode.addr, AddrMode.reg64, condHolds_3, condHolds_4, condHolds_5, ← regs] <;> rfl
    · intro f hf
      have atFlag : f = .ZF := hf
      subst f
      all_goals
        refine ⟨_,rfl,?_⟩
        first | rfl | simp only [Effect.flag, StatusFlags.get, StatusFlagsOutcome.get, StatusFlagsOutcome.ofStatusFlags, decSpec, atFlags, orR64R64Effect, storeEffect, storeAddrAt, pushEffect, callEffect, stackTop, stackPtr, pushAddr, Operand.read, AddrMode.addr, AddrMode.reg64, condHolds_3, condHolds_4, condHolds_5, ← regs] <;> rfl
  · intro r
    apply Window.checkWrites
    repeat' constructor
    all_goals first | change 0 % 8 = 0; decide | change 0 / 8 = 0; decide | rfl))


end ProvableZdr.Gate.CryptoBridge.P256Body.InverseWalk
