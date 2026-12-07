import ProvableZdr.Gate.Proof.Sub.Pid1Crypto.PublicContinuation
import ProvableZdr.Gate.Proof.Sub.Pid1Crypto.ScalarFlags

/-! # The public-key status and size checks set the acceptance byte -/

namespace ProvableZdr.Gate.Proof.Pid1Crypto
open Spec Spec.Gate LinuxUser LinuxUserProofs X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open X86Proofs.Lift CryptoBridge CallSetup Receive Sub.Kept Sub.AttestIoctl.Key

private abbrev al (s : KernelState) := (s.regValue .rax).extractLsb' 0 8
private abbrev zf (s : KernelState) := (StatusFlags.ofRFLAGS s.RFLAGS).ZF

private def publicPath : InstructionPath :=
  ⟨fun j => ([0x40191f,0x401921,0x401924,0x40192d,0x401931] : List (BitVec 64)).getD j 0,4⟩

private def PublicStage : Nat → KernelState → Prop
  | 0, s => success s ∧ wordAt s 0x447bb0 65
  | 1, s => zf s = true ∧ wordAt s 0x447bb0 65
  | 2, s => al s = 1 ∧ wordAt s 0x447bb0 65
  | 3, s => al s = 1 ∧ zf s = true
  | _, s => al s = 1 ∧ r14b s = 1

private theorem public_view {j s t} (v : SameProcessView s t) (p : PublicStage j s) : PublicStage j t := by
  have reg (r : X86.Syntax.Reg) : t.regValue r = s.regValue r := by rw [v.cpu] <;> rfl
  have flags : zf t = zf s := by rw [v.cpu]
  have word : wordAt t 0x447bb0 65 ↔ wordAt s 0x447bb0 65 := by
    simp only [wordAt,bytesAt,Spec.Gate.memory,KernelData.task?,KernelData.space?,v.tasks,v.spaces,v.backing]
  match j with
  | 0 | 1 | 2 | 3 | _+4 => simpa only [PublicStage, success, al, r14b, reg, flags, word] using p

private def PublicStep (j : Nat) : Prop :=
  ∀ {h s w i u es}, Invariant installed h s w → Control.selected s → s.RIP = publicPath.pc j →
    Engine.step P s (.run i) = .next u es → PublicStage j s → KernelTables s u ∧ PublicStage (j+1) u

private theorem public_test : PublicStep 0 := by
  intro h s w i u es inv sel pc st old
  obtain ⟨_,_,tables,eff,ext⟩ := LoadOp.step inv.endpoint.refined.machine sel 0x40191f (.testR32R32 0xc0)
    (by decide +kernel) pc trivial st
  have flag : zf u = (((s.regValue .rax).setWidth 32 &&& (s.regValue .rax).setWidth 32) == 0) :=
    eff.flags.2.2.2.1
  refine ⟨tables, ?_, ?_⟩
  · rw [flag, BitVec.and_self]
    exact beq_iff_eq.mpr old.1
  · have same : u.external = s.external := ext
    simpa only [wordAt,bytesAt,Spec.Gate.memory,same] using old.2

private theorem public_set_al : PublicStep 1 := by
  intro h s w i u es inv sel pc st old
  obtain ⟨_,_,tables,eff,ext⟩ := LoadOp.step inv.endpoint.refined.machine sel 0x401921 (.setccR8 4 0xc0)
    (by decide +kernel) pc trivial st
  have set : u.regValue .rax = mergeGPR 8 (if condHolds 4 (StatusFlags.ofRFLAGS s.RFLAGS) then 1 else 0)
      (s.regValue .rax) := eff.writes
  refine ⟨tables, ?_, ?_⟩
  · unfold al
    rw [set, merge8_extract]
    exact ite_eq_left old.1
  · have same : u.external = s.external := ext
    simpa only [wordAt,bytesAt,Spec.Gate.memory,same] using old.2

private theorem public_size : PublicStep 2 := by
  intro h s w i u es inv sel pc st old
  change s.RIP = 0x401924 at pc
  have sp := rsp_body inv sel (by rw [pc]; decide) (by rw [pc]; decide)
  have addr : s.regValue .rsp + (0x1e0 : BitVec 32).signExtend 64 = 0x447bb0 := by rw [sp]; rfl
  have safe : (LoadOp.cmpM64Imm8 0x48 (.sib 4 none 0 (.d32 0x1e0)) 65).memPre 0x401924 s := by
    change 0x408000 ≤ (s.regValue .rsp + (0x1e0 : BitVec 32).signExtend 64).toNat ∧
      (s.regValue .rsp + (0x1e0 : BitVec 32).signExtend 64).toNat + 8 ≤ 0x554728
    rw [addr]; decide
  obtain ⟨_,_,tables,eff,_⟩ := LoadOp.step inv.endpoint.refined.machine sel 0x401924
    (.cmpM64Imm8 0x48 (.sib 4 none 0 (.d32 0x1e0)) 65) (by decide +kernel) pc safe st
  have ax : u.regValue .rax = s.regValue .rax :=
    eff.agrees.agree (.reg 0) (by change _ ∉ [Component.flags,.rip]; decide) rfl
  have val := read_status_word inv sel (by decide : 65 < 2^64) old.2
  have hf := eff.flags
  simp only [LoadOp.effect,cmpMImm8Effect,Effect.FlagsHold,StatusFlagsOutcome.Allows,
    StatusFlagsOutcome.ofStatusFlags,FlagAllows,cmpSpec_zf] at hf
  have flag := hf.2.2.2.1
  change zf u = (memLoad s.external (s.regValue .rsp + (0x1e0 : BitVec 32).signExtend 64) 64 == 65) at flag
  rw [addr,val] at flag
  exact ⟨tables,(congrArg (fun x : BitVec 64 => x.extractLsb' 0 8) ax).trans old.1,flag⟩

private theorem public_set_r14 : PublicStep 3 := by
  intro h s w i u es inv sel pc st old
  have eff := (Census.F4011a0P01.row40192d.step inv.endpoint.refined.machine sel pc st).1
  have set : u.regValue .r14 = mergeGPR 8 (if condHolds 4 (StatusFlags.ofRFLAGS s.RFLAGS) then 1 else 0)
      (s.regValue .r14) := eff.writes
  have ax : u.regValue .rax = s.regValue .rax := eff.agrees.agree (.reg 0) (of_decide_eq_true rfl) rfl
  refine ⟨kernelTables_of_effect eff, (congrArg (fun x : BitVec 64 => x.extractLsb' 0 8) ax).trans old.1, ?_⟩
  unfold r14b
  rw [set,merge8_extract]
  exact ite_eq_left old.2

set_option maxRecDepth 65536
set_option maxHeartbeats 0

theorem public_accept_byte (cov : GateTransferCoverage) (image : ImageCertificate .p256)
    (auth : Crypto.AtCall Crypto.publicOp) {h s w i u es} (inv : Invariant installed h s w)
    (sel : Control.selected s) (pc : s.RIP = 0x401931) (st : Engine.step P s (.run i) = .next u es) :
    r14b u = 1 := by
  have inc : NoExceptionalIncoming publicPath := NoExceptionalIncoming.of_transfers
    (by unfold ProtectedInterior; decide +kernel) (by decide +kernel) cov
  have steps : ∀ j : Fin publicPath.steps, PublicStep j.val := by
    intro j
    match j with
    | ⟨0,_⟩ => exact @public_test
    | ⟨1,_⟩ => exact @public_set_al
    | ⟨2,_⟩ => exact @public_size
    | ⟨3,_⟩ => exact @public_set_r14
  have pcs : ∀ j : Fin publicPath.steps, ¬ChildWindow (publicPath.pc j.val).toNat ∧
      publicPath.pc (j.val+1) ≠ 0x400000 := by decide +kernel
  have go (n : Nat) (le : n ≤ publicPath.steps) {g t v} (src : Invariant installed g t v)
      (on : Control.selected t) (ip : t.RIP = publicPath.pc n) : PublicStage n t := by
    induction n generalizing g t v with
    | zero => exact public_success_at_return auth image src on ip
    | succ n ih =>
      let j : Fin publicPath.steps := ⟨n,by omega⟩
      obtain ⟨_,e,_,_,_,_,old,_,se,pe,run,_,carry⟩ := inc.last_step src j
        ⟨_,Control.activeContext on.1 on.2,ip⟩ (pcs j).2 (pcs j).1
      obtain ⟨tables,stage⟩ := steps j old se pe run (ih (by omega) old se pe)
      exact public_view (carry tables) stage
  obtain ⟨ax,r⟩ := go 4 (by decide) inv sel pc
  unfold al at ax
  rw [(and401931.step inv sel (by rw [pc]; rfl) st).2, r, ax]
  rfl

end ProvableZdr.Gate.Proof.Pid1Crypto
