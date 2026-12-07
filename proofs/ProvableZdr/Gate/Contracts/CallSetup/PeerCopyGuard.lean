import ProvableZdr.Gate.Contracts.CallSetup.ValidatorGuard
import ProvableZdr.Gate.Contracts.CallSetup.AgreementPath
import ProvableZdr.Gate.Contracts.Receive.LoadSym

namespace ProvableZdr.Gate.Proof.CallSetup
open Spec Spec.Gate LinuxUser LinuxUserProofs X86 X86Proofs CryptoBridge Census Receive

private def failure : Nat → KernelState → Prop
  | 0, s => ¬ success s
  | 1, s => (StatusFlags.ofRFLAGS s.RFLAGS).ZF = false
  | 2, s | 3, s => (s.regValue .rax).setWidth 8 = 1
  | 4, s => (s.regValue .rax).setWidth 8 = 1 ∧
      ((s.regValue .rbp).setWidth 8 = 0 ∨ (s.regValue .rbp).setWidth 8 = 1)
  | 5, s => (s.regValue .rbp).setWidth 8 = 1
  | 6, s => (StatusFlags.ofRFLAGS s.RFLAGS).ZF = true
  | _, _ => False

private theorem merge_low (v : BitVec 8) (old : BitVec 64) : (mergeGPR 8 v old).setWidth 8 = v := by
  rw [← storedByte_zero_eq_setWidth8, storedByte_mergeGPR8]
  simp only [↓reduceIte]
  exact BitVec.eq_of_toNat_eq (Nat.mod_eq_of_lt v.isLt)

private theorem checkedGuard {pc op} (row : (pc,op) ∈ loadTable0) : checkLoadInsn pc op = true :=
  List.all_eq_true.mp loadTable0_ok (pc,op) row

private def GuardStep (j : Nat) : Prop :=
  ∀ {h s w i u es}, Invariant installed h s w → Control.selected s → s.RIP = decodeGuardPath.pc j →
    Engine.step P s (.run i) = .next u es → parentAt u (decodeGuardPath.pc (j+1)) →
    u.external = s.external ∧ (failure j s → failure (j+1) u)

private theorem testResult : GuardStep 0 := by
  intro h s w i u es inv sel ip step _
  have m := inv.endpoint.refined.machine
  obtain ⟨_,_,_,hold,ext⟩ := LoadOp.step m sel 0x401f00 (.testR32R32 0xc0) (by apply checkedGuard; decide +kernel) ip trivial step
  refine ⟨ext,fun bad => ?_⟩
  have zf : (StatusFlags.ofRFLAGS u.RFLAGS).ZF =
      (((s.regValue .rax).setWidth 32 &&& (s.regValue .rax).setWidth 32) == 0) := hold.flags.2.2.2.1
  exact zf.trans (by rw [BitVec.and_self]; exact beq_eq_false_iff_ne.mpr bad)

private theorem setErrorByte : GuardStep 1 := by
  intro h s w i u es inv sel ip step _
  have m := inv.endpoint.refined.machine
  obtain ⟨_,_,_,hold,ext⟩ := LoadOp.step m sel 0x401f02 (.setccR8 5 0xc0) (by apply checkedGuard; decide +kernel) ip trivial step
  refine ⟨ext,fun bad => ?_⟩
  have hw : u.regValue .rax = mergeGPR 8
      (if condHolds 5 (StatusFlags.ofRFLAGS s.RFLAGS) then 1 else 0) (s.regValue .rax) := hold.writes
  change (StatusFlags.ofRFLAGS s.RFLAGS).ZF = false at bad
  change (u.regValue .rax).setWidth 8 = 1
  rw [hw,merge_low]
  simp [condHolds,bad]

private theorem compareLength : GuardStep 2 := by
  intro h s w i u es inv sel ip step _
  have m := inv.endpoint.refined.machine
  have stk : s.regValue .rsp = 0x4479d0 := BitVec.toNat_inj.mp
    (m.dispatcher.stack _ (Control.activeContext sel.1 sel.2) (.inl
      (by change 0x4011b1 ≤ s.RIP.toNat ∧ s.RIP.toNat ≤ 0x4057e4; rw [ip]; decide)))
  have safe : (LoadOp.cmpM64Imm8 0x48 (.sib 4 none 0 (.d32 0x1e0)) 0x41).memPre 0x401f05 s := by
    change 0x408000 ≤ (s.regValue .rsp + (0x1e0 : BitVec 32).signExtend 64).toNat ∧
      (s.regValue .rsp + (0x1e0 : BitVec 32).signExtend 64).toNat + 8 ≤ 0x554728
    rw [stk]; decide
  obtain ⟨_,_,_,hold,ext⟩ := LoadOp.step m sel 0x401f05
    (.cmpM64Imm8 0x48 (.sib 4 none 0 (.d32 0x1e0)) 0x41) (by apply checkedGuard; decide +kernel) ip safe step
  have ax : u.regValue .rax = s.regValue .rax :=
    hold.agrees.agree (.reg 0) (by change _ ∉ [Component.flags,.rip]; decide) rfl
  exact ⟨ext,fun bad => (congrArg (BitVec.setWidth 8) ax).trans bad⟩

private theorem setLengthError : GuardStep 3 := by
  intro h s w i u es inv sel ip step _
  have m := inv.endpoint.refined.machine
  obtain ⟨_,_,_,hold,ext⟩ := LoadOp.step m sel 0x401f0e (.setccR8Rex 5 0x40 0xc5)
    (by apply checkedGuard; decide +kernel) ip trivial step
  have ax : u.regValue .rax = s.regValue .rax :=
    hold.agrees.agree (.reg 0) (by change _ ∉ [Component.reg 5,.rip]; decide) rfl
  have hw : u.regValue .rbp = mergeGPR 8
      (if condHolds 5 (StatusFlags.ofRFLAGS s.RFLAGS) then 1 else 0) (s.regValue .rbp) := hold.writes
  refine ⟨ext,fun bad => ⟨(congrArg (BitVec.setWidth 8) ax).trans bad,?_⟩⟩
  rw [hw,merge_low]
  cases condHolds 5 (StatusFlags.ofRFLAGS s.RFLAGS) <;> simp

private theorem combineErrors : GuardStep 4 := by
  intro h s w i u es inv sel ip step _
  have m := inv.endpoint.refined.machine
  obtain ⟨_,_,_,hold,ext⟩ := LoadOp.step m sel 0x401f12 (.orR8R8Rex 0x40 0xc5)
    (by apply checkedGuard; decide +kernel) ip trivial step
  refine ⟨ext,fun ⟨ax,bp⟩ => ?_⟩
  have hw : u.regValue .rbp = mergeGPR 8
      ((s.regValue .rbp).setWidth 8 ||| (s.regValue .rax).setWidth 8) (s.regValue .rbp) := hold.writes
  change (u.regValue .rbp).setWidth 8 = 1
  rw [hw,merge_low,ax]
  rcases bp with zero | one
  · rw [zero]; decide
  · rw [one]; decide

private theorem compareError : GuardStep 5 := by
  intro h s w i u es inv sel ip step _
  have m := inv.endpoint.refined.machine
  obtain ⟨_,_,_,hold,ext⟩ := LoadOp.step m sel 0x401f15 (.cmpR8Imm8Rex 0x40 0xfd 1)
    (by apply checkedGuard; decide +kernel) ip trivial step
  refine ⟨ext,fun bad => ?_⟩
  have hz : (StatusFlags.ofRFLAGS u.RFLAGS).ZF = ((s.regValue .rbp).setWidth 8 - (1 : BitVec 8) == 0) :=
    hold.flags.2.2.2.1
  change (s.regValue .rbp).setWidth 8 = 1 at bad
  rw [bad] at hz
  exact hz

private theorem skipInvalid : GuardStep 6 := by
  intro h s w i u es inv sel ip step arrived
  have m := inv.endpoint.refined.machine
  obtain ⟨_,act,ext,_,_,next⟩ := loadJump_step (pc := 0x401f19) (jf := .jcc8 4 0x1b) (by simp [loadJumps]) m sel ip step
  refine ⟨ext,fun bad => ?_⟩
  obtain ⟨ctx,found,pos⟩ := arrived
  obtain rfl := Option.some.inj (found.symm.trans (Control.activeContext act.1 act.2))
  change u.RIP = 0x401f1b at pos
  change (StatusFlags.ofRFLAGS s.RFLAGS).ZF = true at bad
  rw [pos] at next
  simp [jumpNextPC,condHolds,bad,branchTarget] at next

private theorem loadCopySource : GuardStep 7 := by
  intro h s w i u es inv sel ip step _
  have m := inv.endpoint.refined.machine
  obtain ⟨_,_,_,_,ext⟩ := LoadOp.step m sel 0x401f1b (.leaR64 0x48 6 (.sib 4 none 0 (.d32 0x1e8)))
    (by apply checkedGuard; decide +kernel) ip trivial step
  exact ⟨ext,False.elim⟩

private theorem loadCopyDestination : GuardStep 8 := by
  intro h s w i u es inv sel ip step _
  have m := inv.endpoint.refined.machine
  obtain ⟨_,_,_,_,ext⟩ := LoadOp.step m sel 0x401f23 (.leaR64 0x48 7 (.sib 4 none 0 (.d32 0x80)))
    (by apply checkedGuard; decide +kernel) ip trivial step
  exact ⟨ext,False.elim⟩

private theorem loadCopyLength : GuardStep 9 := by
  intro h s w i u es inv sel ip step _
  have m := inv.endpoint.refined.machine
  obtain ⟨_,_,_,_,ext⟩ := LoadOp.step m sel 0x401f2b (.movR32Imm32 0xba 0x41) (by apply checkedGuard; decide +kernel) ip trivial step
  exact ⟨ext,False.elim⟩

private theorem guardStep (j : Fin decodeGuardPath.steps) : GuardStep j.val := by
  match j with
  | ⟨0,_⟩ => exact @testResult
  | ⟨1,_⟩ => exact @setErrorByte
  | ⟨2,_⟩ => exact @compareLength
  | ⟨3,_⟩ => exact @setLengthError
  | ⟨4,_⟩ => exact @combineErrors
  | ⟨5,_⟩ => exact @compareError
  | ⟨6,_⟩ => exact @skipInvalid
  | ⟨7,_⟩ => exact @loadCopySource
  | ⟨8,_⟩ => exact @loadCopyDestination
  | ⟨9,_⟩ => exact @loadCopyLength

private theorem failure_quiet {j : Nat} {s u : KernelState} (view : SameProcessView s u)
    (old : failure j s) : failure j u := by
  rw [view.cpu]
  match j with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | _+7 => exact old

/-- Reaching the peer memcpy excludes the failed-decoder branch. Archive the actual
first successful return and its unchanged output bytes at the memcpy CALL. -/
theorem peerOriginAtCopy (rmi : ∀ {h s w}, Invariant installed h s w → MachineInv s)
    (cover : GateTransferCoverage) (sb : SwitchBounds) (handlers : Pid1HandlerPremises)
    {h s w} (frames : FramesAt h) (inv : Invariant installed h s w) (sel : Control.selected s)
    (pc : s.RIP = 0x401f30) : CopiedPeerAt h s 0x447bb8 :=
  validatorOriginAfterGuard .peer decodeGuardPath rmi cover sb handlers (decodeGuardIncoming cover)
    rfl (by decide) (by decide +kernel) failure (fun _ bad => bad) (fun _ bad => bad)
    (fun view bad => failure_quiet view bad) (fun j => @guardStep j) frames inv sel pc


theorem peerOriginAtCopy_when {Q : List Edge → Prop} (L : LateFacts Q) (handlers : Pid1HandlerPremises)
    {h s w} (q : Q h) (frames : FramesAt h) (inv : Invariant installed h s w) (sel : Control.selected s)
    (pc : s.RIP = 0x401f30) : CopiedPeerAt h s 0x447bb8 :=
  validatorOriginAfterGuard_when .peer decodeGuardPath L handlers
    (fun q prior => (L.past q).incoming prior decodeGuardChecked (by decide +kernel))
    rfl (by decide) (by decide +kernel) failure (fun _ bad => bad) (fun _ bad => bad)
    (fun view bad => failure_quiet view bad) (fun j => @guardStep j) q frames inv sel pc

end ProvableZdr.Gate.Proof.CallSetup
