import ProvableZdr.Gate.Contracts.CallSetup.ValidatorGuard
import ProvableZdr.Gate.Contracts.CallSetup.ScalarCopyWords
import ProvableZdr.Gate.Contracts.Receive.WeightsHelpers

namespace ProvableZdr.Gate.Proof.CallSetup
open Spec Spec.Gate LinuxUser LinuxUserProofs X86 X86Proofs CryptoBridge Census Receive

private def guardPath : InstructionPath :=
  ⟨fun n => ([0x40154c,0x40154e,0x401551,0x40155a,0x40155d,0x40155f,0x401561] : List (BitVec 64)).getD n 0,6⟩

private def bad : Nat → KernelState → Prop
  | 0, s => ¬ success s
  | 1, s | 5, s => (StatusFlags.ofRFLAGS s.RFLAGS).ZF = false
  | 2, s | 3, s | 4, s => (s.regValue .rcx).setWidth 8 = 1
  | _, _ => False

private def GuardStep (j : Nat) : Prop := ∀ {h s w i u es}, Invariant installed h s w →
  Control.selected s → s.RIP = guardPath.pc j → Engine.step P s (.run i) = .next u es →
  parentAt u (guardPath.pc (j+1)) → u.external = s.external ∧ (bad j s → bad (j+1) u)

private theorem testReturn : GuardStep 0 := by
  intro h s w i u es inv act pc step _
  obtain ⟨_,_,_,hold,ext⟩ := LoadOp.step inv.endpoint.refined.machine act 0x40154c (.testR32R32 0xc0)
    (by decide +kernel) pc trivial step
  refine ⟨ext,fun failed => ?_⟩
  have zf : (StatusFlags.ofRFLAGS u.RFLAGS).ZF =
      (((s.regValue .rax).setWidth 32 &&& (s.regValue .rax).setWidth 32) == 0) := hold.flags.2.2.2.1
  exact zf.trans (by rw [BitVec.and_self]; exact beq_eq_false_iff_ne.mpr failed)

private theorem setStatus : GuardStep 1 := by
  intro h s w i u es inv act pc step _
  obtain ⟨_,_,_,hold,ext⟩ := LoadOp.step inv.endpoint.refined.machine act 0x40154e (.setccR8 5 0xc1)
    (by decide +kernel) pc trivial step
  refine ⟨ext,fun failed => ?_⟩
  have cl : u.regValue .rcx = mergeGPR 8 (if condHolds 5 (StatusFlags.ofRFLAGS s.RFLAGS) then 1 else 0)
    (s.regValue .rcx) := hold.writes
  change (StatusFlags.ofRFLAGS s.RFLAGS).ZF = false at failed
  change (u.regValue .rcx).setWidth 8 = 1
  rw [cl,← storedByte_zero_eq_setWidth8,storedByte_mergeGPR8]
  simp [condHolds,failed]

private theorem cmpSize : GuardStep 2 := by
  intro h s w i u es inv act pc step _
  change s.RIP = 0x401551 at pc
  have m := inv.endpoint.refined.machine
  have sp : s.regValue .rsp = 0x4479d0 := BitVec.toNat_inj.mp (m.dispatcher.stack _
    (Control.activeContext act.1 act.2) (.inl
      (by change 0x4011b1 ≤ s.RIP.toNat ∧ s.RIP.toNat ≤ 0x4057e4; rw [pc]; decide)))
  have safe : (LoadOp.cmpM64Imm8 0x48 (.sib 4 none 0 (.d32 0x1e0)) 32).memPre 0x401551 s := by
    change 0x408000 ≤ (s.regValue .rsp + (0x1e0 : BitVec 32).signExtend 64).toNat ∧
      (s.regValue .rsp + (0x1e0 : BitVec 32).signExtend 64).toNat + 8 ≤ 0x554728
    rw [sp]; decide
  obtain ⟨_,_,_,hold,ext⟩ := LoadOp.step m act 0x401551 (.cmpM64Imm8 0x48 (.sib 4 none 0 (.d32 0x1e0)) 32)
    (by decide +kernel) pc safe step
  have cx : u.regValue .rcx = s.regValue .rcx := hold.agrees.agree (.reg 1) (by change _ ∉ [Component.flags,.rip]; decide) rfl
  exact ⟨ext,fun failed => (congrArg (BitVec.setWidth 8) cx).trans failed⟩

private theorem setSize : GuardStep 3 := by
  intro h s w i u es inv act pc step _
  obtain ⟨_,_,_,hold,ext⟩ := LoadOp.step inv.endpoint.refined.machine act 0x40155a (.setccR8 5 0xc0)
    (by decide +kernel) pc trivial step
  have cx : u.regValue .rcx = s.regValue .rcx := hold.agrees.agree (.reg 1) (by change _ ∉ [Component.reg 0,.rip]; decide) rfl
  exact ⟨ext,fun failed => (congrArg (BitVec.setWidth 8) cx).trans failed⟩

private theorem combine : GuardStep 4 := by
  intro h s w i u es inv act pc step _
  obtain ⟨_,_,_,hold,ext⟩ := LoadOp.step inv.endpoint.refined.machine act 0x40155d (.orR8R8 0xc8)
    (by decide +kernel) pc trivial step
  refine ⟨ext,fun failed => ?_⟩
  have flag : (StatusFlags.ofRFLAGS u.RFLAGS).ZF =
      (((s.regValue .rax).setWidth 8 ||| (s.regValue .rcx).setWidth 8) == 0) := hold.flags.2.2.2.1
  change (s.regValue .rcx).setWidth 8 = 1 at failed
  rw [failed] at flag
  exact flag.trans (by
    generalize (s.regValue .rax).setWidth 8 = a
    rw [beq_eq_false_iff_ne]
    intro h
    have := congrArg (BitVec.getLsbD · 0) h
    simp at this)

private theorem fallthroughTaken : GuardStep 5 := by
  intro h s w i u es inv act pc step target
  change s.RIP = 0x40155f at pc
  obtain ⟨_,ext,_,next⟩ := jumpForm_step_exact (.jcc8 5 0x30) inv.endpoint.refined.machine act
    (by rw [pc]; decide) (by rw [pc]; decide) (by rw [pc]; decide +kernel) step
  refine ⟨ext,fun failed => ?_⟩
  have active : Control.selected u := by simpa only [Control.selected,ext] using act
  have actual : u.RIP = 0x401561 := (parentAt_selected_eq active target).symm
  change (StatusFlags.ofRFLAGS s.RFLAGS).ZF = false at failed
  change u.RIP = (if condHolds 5 (StatusFlags.ofRFLAGS s.RFLAGS) then (JumpForm.jcc8 5 0x30).target s.RIP else s.RIP.add 2) at next
  rw [actual,pc] at next
  simp [condHolds,failed] at next
  exact (by decide : (0x401561 : BitVec 64) ≠ (JumpForm.jcc8 5 0x30).target 0x40155f) next

private theorem advance (j : Fin guardPath.steps) : GuardStep j.val := by
  match j with
  | ⟨0,_⟩ => exact @testReturn
  | ⟨1,_⟩ => exact @setStatus
  | ⟨2,_⟩ => exact @cmpSize
  | ⟨3,_⟩ => exact @setSize
  | ⟨4,_⟩ => exact @combine
  | ⟨5,_⟩ => exact @fallthroughTaken

/-- The fallthrough leading to the four scalar word copies requires success
at the secret validator's actual first return. -/
theorem scalarOriginAtCopy (rmi : ∀ {h s w}, Invariant installed h s w → MachineInv s)
    (cover : GateTransferCoverage) (sb : SwitchBounds) (handlers : Pid1HandlerPremises)
    {h s w} (frames : FramesAt h) (inv : Invariant installed h s w) (sel : Control.selected s)
    (pc : s.RIP = 0x401561) : CopiedScalar h s 0x447bb8 := by
  refine validatorOriginAfterGuard .scalar guardPath rmi cover sb handlers
    (NoExceptionalIncoming.of_transfers (by unfold ProtectedInterior; decide +kernel) (by decide +kernel) cover)
    rfl (by decide) (by decide +kernel) bad (fun _ failed => failed) (fun _ failed => failed) ?_
    (fun j => @advance j) frames inv sel pc
  intro j t u view old
  rw [view.cpu]
  match j with
  | 0 | 1 | 2 | 3 | 4 | 5 | _+6 => exact old

/-- On the copying branch, the actual validator output reaches all four stack
words. R13 is needed only where the first word load begins. -/
theorem scalarCopiedBeforeClear (rmi : ∀ {h s w}, Invariant installed h s w → MachineInv s)
    (cover : GateTransferCoverage) (sb : SwitchBounds) (handlers : Pid1HandlerPremises)
    {h s w i u es v} (frames : FramesAt h)
    (ptr : ∀ {pre rest t c}, h = pre ++ rest → FramesAt pre → Invariant installed pre t c →
      Control.selected t → t.RIP = 0x401561 → t.regValue .r13 = 0x447bb8)
    (inv : Invariant installed h s w) (act : Control.selected s) (pc : s.RIP = 0x401589)
    (step : Engine.step P s (.run i) = .next u es)
    (after : Invariant installed (h ++ [⟨s,.run i,u,es⟩]) u v) :
    CopiedScalar (h ++ [⟨s,.run i,u,es⟩]) u 0x447a50 :=
  scalarWordsAfterStore cover frames (fun split fr old sel ip =>
    ⟨ptr split fr old sel ip,scalarOriginAtCopy rmi cover sb handlers fr old sel ip⟩) inv act pc step after


theorem scalarOriginAtCopy_when {Q : List Edge → Prop} (L : LateFacts Q) (handlers : Pid1HandlerPremises)
    {h s w} (q : Q h) (frames : FramesAt h) (inv : Invariant installed h s w) (sel : Control.selected s)
    (pc : s.RIP = 0x401561) : CopiedScalar h s 0x447bb8 := by
  refine validatorOriginAfterGuard_when .scalar guardPath L handlers
    (fun q prior => (L.past q).incoming prior (by unfold ProtectedInterior; decide +kernel) (by decide +kernel))
    rfl (by decide) (by decide +kernel) bad (fun _ failed => failed) (fun _ failed => failed) ?_
    (fun j => @advance j) q frames inv sel pc
  intro j t u view old
  rw [view.cpu]
  match j with
  | 0 | 1 | 2 | 3 | 4 | 5 | _+6 => exact old

theorem scalarCopiedBeforeClear_when {Q : List Edge → Prop} (L : LateFacts Q) (handlers : Pid1HandlerPremises)
    {h s w i u es v} (q : Q h) (frames : FramesAt h)
    (ptr : ∀ {pre rest t c}, h = pre ++ rest → Q pre → FramesAt pre → Invariant installed pre t c →
      Control.selected t → t.RIP = 0x401561 → t.regValue .r13 = 0x447bb8)
    (inv : Invariant installed h s w) (act : Control.selected s) (pc : s.RIP = 0x401589)
    (step : Engine.step P s (.run i) = .next u es)
    (after : Invariant installed (h ++ [⟨s,.run i,u,es⟩]) u v) :
    CopiedScalar (h ++ [⟨s,.run i,u,es⟩]) u 0x447a50 :=
  scalarWordsAfterStore_on L q frames (fun split q' fr old sel ip =>
    ⟨ptr split q' fr old sel ip,scalarOriginAtCopy_when L handlers q' fr old sel ip⟩) inv act pc step after
end ProvableZdr.Gate.Proof.CallSetup
