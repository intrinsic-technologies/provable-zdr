import ProvableZdr.Gate.Proof.Sub.Pid1Crypto.ScalarContinuation
import ProvableZdr.Gate.Proof.Sub.AttestIoctl.Key.Save

/-! # AL after the scalar status and output-length checks -/

namespace ProvableZdr.Gate.Proof.Pid1Crypto
open Spec Spec.Gate LinuxUser LinuxUserProofs X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open X86Proofs.Lift CryptoBridge CallSetup Receive Sub.Kept

private abbrev lo8 (s : KernelState) (r : X86.Syntax.Reg) := (s.regValue r).setWidth 8
private abbrev zf (s : KernelState) := (StatusFlags.ofRFLAGS s.RFLAGS).ZF
private abbrev badByte (good : Bool) : BitVec 8 := if good then 0 else 1

private def checkPath : InstructionPath :=
  ⟨fun j => ([0x40154c,0x40154e,0x401551,0x40155a,0x40155d,0x40155f] : List (BitVec 64)).getD j 0,5⟩

private def Stage (good : Bool) : Nat → KernelState → Prop
  | 0, s => (success s ↔ good = true) ∧ (good = true → wordAt s 0x447bb0 32)
  | 1, s => zf s = good ∧ (good = true → wordAt s 0x447bb0 32)
  | 2, s => lo8 s .rcx = badByte good ∧ (good = true → wordAt s 0x447bb0 32)
  | 3, s => lo8 s .rcx = badByte good ∧ (good = true → zf s = true)
  | 4, s => lo8 s .rcx = badByte good ∧ (good = true → lo8 s .rax = 0)
  | _, s => (lo8 s .rax == 0) = good

private theorem stage_view {good idx s t} (v : SameProcessView s t) (h : Stage good idx s) :
    Stage good idx t := by
  have cpuReg (r : X86.Syntax.Reg) : t.regValue r = s.regValue r := by rw [v.cpu] <;> rfl
  have flags : zf t = zf s := by rw [v.cpu]
  have word : wordAt t 0x447bb0 32 ↔ wordAt s 0x447bb0 32 := by
    simp only [wordAt, bytesAt, Spec.Gate.memory, KernelData.task?, KernelData.space?, v.tasks, v.spaces, v.backing]
  match idx with
  | 0 | 1 | 2 | 3 | 4 | _+5 => simpa only [Stage, success, lo8, cpuReg, flags, word] using h

private def CheckStep (idx : Nat) : Prop :=
  ∀ {h s w i u es good}, Invariant installed h s w → Control.selected s → s.RIP = checkPath.pc idx →
    Engine.step P s (.run i) = .next u es → Stage good idx s → KernelTables s u ∧ Stage good (idx+1) u

private theorem testStatus : CheckStep 0 := by
  intro h s w i u es good inv sel pc st old
  obtain ⟨_,_,tables,effect,ext⟩ := LoadOp.step inv.endpoint.refined.machine sel 0x40154c (.testR32R32 0xc0)
    (by decide +kernel) pc trivial st
  have flags : zf u = (((s.regValue .rax).setWidth 32 &&& (s.regValue .rax).setWidth 32) == 0) :=
    effect.flags.2.2.2.1
  refine ⟨tables, ?_, fun g => ?_⟩
  · rw [flags, BitVec.and_self]
    cases good
    · exact beq_eq_false_iff_ne.mpr fun eq => Bool.noConfusion (old.1.mp eq)
    · exact beq_iff_eq.mpr (old.1.mpr rfl)
  · have same : u.external = s.external := ext
    simpa only [wordAt,bytesAt,Spec.Gate.memory,same] using old.2 g

private theorem setStatus : CheckStep 1 := by
  intro h s w i u es good inv sel pc st old
  obtain ⟨_,_,tables,effect,ext⟩ := LoadOp.step inv.endpoint.refined.machine sel 0x40154e (.setccR8 5 0xc1)
    (by decide +kernel) pc trivial st
  have set : u.regValue .rcx = mergeGPR 8 (if condHolds 5 (StatusFlags.ofRFLAGS s.RFLAGS) then 1 else 0)
      (s.regValue .rcx) := effect.writes
  refine ⟨tables, ?_, fun g => ?_⟩
  · change (u.regValue .rcx).setWidth 8 = _
    rw [set, ←storedByte_zero_eq_setWidth8, storedByte_mergeGPR8]
    have flag := old.1
    cases good <;> simp_all [condHolds, zf, badByte]
  · have same : u.external = s.external := ext
    simpa only [wordAt,bytesAt,Spec.Gate.memory,same] using old.2 g

theorem read_status_word {h s w} (inv : Invariant installed h s w) (sel : Control.selected s)
    {n : Nat} (small : n < 2^64) (word : wordAt s 0x447bb0 n) :
    memLoad s.external 0x447bb0 64 = BitVec.ofNat 64 n := by
  apply storedByte_injective rfl
  intro j lt
  apply gateByte_read_eq_storedByte inv.endpoint.refined.machine sel (a := 0x447bb0) j lt
    (by change 0x408000 ≤ 0x447bb0 + j; omega) (by change 0x447bb0 + j < 0x554728; omega)
  exact symMem_wordAt (env := ⟨∅,∅,∅,∅,∅,∅,∅,∅,∅,∅,∅,∅,∅,∅,∅⟩) small word j lt

private theorem cmpSize : CheckStep 2 := by
  intro h s w i u es good inv sel pc st old
  change s.RIP = 0x401551 at pc
  have sp := Sub.AttestIoctl.Key.rsp_body inv sel (by rw [pc]; decide) (by rw [pc]; decide)
  have addr : s.regValue .rsp + (0x1e0 : BitVec 32).signExtend 64 = 0x447bb0 := by rw [sp]; rfl
  have safe : (LoadOp.cmpM64Imm8 0x48 (.sib 4 none 0 (.d32 0x1e0)) 32).memPre 0x401551 s := by
    change 0x408000 ≤ (s.regValue .rsp + (0x1e0 : BitVec 32).signExtend 64).toNat ∧ (s.regValue .rsp + (0x1e0 : BitVec 32).signExtend 64).toNat + 8 ≤ 0x554728
    rw [addr]; decide
  obtain ⟨_,_,tables,effect,ext⟩ := LoadOp.step inv.endpoint.refined.machine sel 0x401551
    (.cmpM64Imm8 0x48 (.sib 4 none 0 (.d32 0x1e0)) 32) (by decide +kernel) pc safe st
  have cx : u.regValue .rcx = s.regValue .rcx :=
    effect.agrees.agree (.reg 1) (by change _ ∉ [Component.flags,.rip]; decide) rfl
  refine ⟨tables, (congrArg (BitVec.setWidth 8) cx).trans old.1, ?_⟩
  intro g
  have val := read_status_word inv sel (by decide : 32 < 2^64) (old.2 g)
  have hf := effect.flags
  simp only [LoadOp.effect,cmpMImm8Effect,Effect.FlagsHold,StatusFlagsOutcome.Allows,
    StatusFlagsOutcome.ofStatusFlags, FlagAllows, cmpSpec_zf] at hf
  have flag := hf.2.2.2.1
  change zf u = (memLoad s.external (s.regValue .rsp + (0x1e0 : BitVec 32).signExtend 64) 64 == 32) at flag
  rw [addr,val] at flag
  exact flag

private theorem setSize : CheckStep 3 := by
  intro h s w i u es good inv sel pc st old
  obtain ⟨_,_,tables,effect,ext⟩ := LoadOp.step inv.endpoint.refined.machine sel 0x40155a (.setccR8 5 0xc0)
    (by decide +kernel) pc trivial st
  have cx : u.regValue .rcx = s.regValue .rcx :=
    effect.agrees.agree (.reg 1) (by change _ ∉ [Component.reg 0,.rip]; decide) rfl
  refine ⟨tables, (congrArg (BitVec.setWidth 8) cx).trans old.1, ?_⟩
  intro g
  have ax : u.regValue .rax = mergeGPR 8 (if condHolds 5 (StatusFlags.ofRFLAGS s.RFLAGS) then 1 else 0)
      (s.regValue .rax) := effect.writes
  change (u.regValue .rax).setWidth 8 = 0
  rw [ax, ←storedByte_zero_eq_setWidth8, storedByte_mergeGPR8]
  simpa [condHolds,zf] using old.2 g

private theorem combine : CheckStep 4 := by
  intro h s w i u es good inv sel pc st old
  obtain ⟨_,_,tables,effect,ext⟩ := LoadOp.step inv.endpoint.refined.machine sel 0x40155d (.orR8R8 0xc8)
    (by decide +kernel) pc trivial st
  have ax : u.regValue .rax = mergeGPR 8 (lo8 s .rax ||| lo8 s .rcx) (s.regValue .rax) := effect.writes
  refine ⟨tables, ?_⟩
  change ((u.regValue .rax).setWidth 8 == 0) = good
  rw [ax]
  have low (a : BitVec 8) (v : BitVec 64) : (mergeGPR 8 a v).setWidth 8 = a :=
    Sub.AttestIoctl.Key.merge8_extract a v
  rw [low, old.1]
  cases good
  · change (lo8 s .rax ||| 1 == 0) = false
    generalize lo8 s .rax = v
    rw [beq_eq_false_iff_ne]
    intro h
    have := congrArg (BitVec.getLsbD · 0) h
    simp at this
  · rw [old.2 rfl]; rfl

/-- The low byte is zero exactly when this iteration's seed decoded. -/
def ScalarFlag (h : List Edge) (s : KernelState) : Prop :=
  ∃ b, b.size = 32 ∧ HeadDraw h b ∧
    (lo8 s .rax == 0) = (Standards.SECG.ECC.Keys.decodeSecret Hpke.domain b).isSome

theorem flag_after_scalar_check (cov : GateTransferCoverage)
    (result : ∀ {g t v}, Invariant installed g t v → Control.selected t → t.RIP = 0x40154c → ScalarResult g t)
    {h s w} (inv : Invariant installed h s w) (sel : Control.selected s) (pc : s.RIP = 0x40155f) :
    ScalarFlag h s := by
  have inc : NoExceptionalIncoming checkPath := NoExceptionalIncoming.of_transfers
    (by unfold ProtectedInterior; decide +kernel) (by decide +kernel) cov
  have steps : ∀ j : Fin checkPath.steps, CheckStep j.val := by
    intro j
    match j with
    | ⟨0,_⟩ => exact @testStatus
    | ⟨1,_⟩ => exact @setStatus
    | ⟨2,_⟩ => exact @cmpSize
    | ⟨3,_⟩ => exact @setSize
    | ⟨4,_⟩ => exact @combine
  have pcs : ∀ j : Fin checkPath.steps, ¬ChildWindow (checkPath.pc j.val).toNat ∧
      checkPath.pc (j.val+1) ≠ 0x400000 := by decide +kernel
  have go (k : Nat) (bound : k ≤ checkPath.steps) {g t v} (src : Invariant installed g t v)
      (on : Control.selected t) (ip : t.RIP = checkPath.pc k) :
      ∃ b, b.size = 32 ∧ HeadDraw g b ∧ Stage (Standards.SECG.ECC.Keys.decodeSecret Hpke.domain b).isSome k t := by
    induction k generalizing g t v with
    | zero =>
      obtain ⟨b, size, head, status⟩ := result src on ip
      refine ⟨b, size, head, ?_⟩
      cases dk : Standards.SECG.ECC.Keys.decodeSecret Hpke.domain b with
      | none => rw [dk] at status; exact ⟨⟨fun good => (status good).elim, by simp⟩, by simp⟩
      | some n => rw [dk] at status; exact ⟨⟨fun _ => rfl, fun _ => status.1⟩, fun _ => status.2⟩
    | succ k ih =>
      let j : Fin checkPath.steps := ⟨k, by omega⟩
      obtain ⟨f, e, rest, _, _, eq, srcE, _, selE, ipE, st, idle, carry⟩ :=
        inc.last_step src j ⟨_, Control.activeContext on.1 on.2, ip⟩ (pcs j).2 (pcs j).1
      obtain ⟨b,size,head,old⟩ := ih (by omega) srcE selE ipE
      have frame := steps j srcE selE ipE st old
      have quiet := quiet_own_idle src eq srcE selE (ipE ▸ (pcs j).1) idle
      exact ⟨b,size,eq ▸ head.extend quiet.1 quiet.2,stage_view (carry frame.1) frame.2⟩
  exact go 5 (by decide) inv sel pc

end ProvableZdr.Gate.Proof.Pid1Crypto
