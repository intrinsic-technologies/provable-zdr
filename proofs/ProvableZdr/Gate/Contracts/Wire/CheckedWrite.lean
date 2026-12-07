import ProvableZdr.Gate.Contracts.Wire.Entry
import ProvableZdr.Gate.Contracts.Wire.WriteControl
import LinuxUserProofs.Step.Models

namespace ProvableZdr.Gate.Contracts.Wire
open Spec Spec.Gate Proof LinuxUser LinuxUserProofs X86 X86.Helpers X86.UserProcess X86Proofs

private theorem jump_bytes (k : Fin 4) :
    ∀ x ∈ codeRange (writeJump k) (instructionBytes (writeJump k) 6), x ∈ Img.code := by
  apply Lift.codeRange_sub_section (s := Img.textSection) (sections := Img.sections)
    (by simp [Img.sections]) ((writeJump k).toNat - 0x400000) 6
  all_goals revert k; decide +kernel

private theorem jump_facts : ∀ k : Fin 4,
    0x400000 ≤ (writeJump k).toNat ∧ (writeJump k).toNat < 0x407000 ∧
    (writeJump k).toNat ∉ ReleasePC.repeatString ∧ (writeJump k).toNat ∈ ReleasePC.writeJumps ∧
    (writeJump k).toNat ∈ ReleasePC.writeChecks ∧
    (instructionBytes (writeJump k) 6).length = 6 ∧ refusalFree (instructionBytes (writeJump k) 6) = true ∧
    (branchTarget (writeJump k) 6 ((wireDisp32 (writeJump k) 2).signExtend 64)).toNat < LinuxUserProofs.Memory.userLimit :=
  by decide +kernel

/-- The actual selected engine turn at the four post-write jumps. Its destination
uses the signed syscall result recorded by the reached monitor. The step emits
no events and changes no byte of the kernel state. -/
theorem checked_write_run {h s w} (inv : Invariant installed h s w) (nonempty : h ≠ [])
    (selected : gateUser s) (owner : (siteAt h s).writes) (k : Fin 4) (pc : s.RIP = writeJump k)
    (i : StepInputs) :
    ∃ finish ret f next u, ReturnedSend installed h s w finish ret f next ∧
      Engine.step P s (.run i) = .next u [] ∧ u.external = s.external ∧
      u.RIP = (if ret = Int.ofNat f.encode.size then writtenNext k else failedNext k) := by
  obtain ⟨lo,hi,single,jump,check,length,accepted,target⟩ := jump_facts k
  obtain ⟨finish,ret,f,next,returned⟩ := (inv.endpoint.refined.wire nonempty).returnedSend selected owner
    (pc ▸ List.mem_cons_of_mem _ check)
  have zf := returned.checked (pc ▸ jump)
  let machine := inv.endpoint.refined.machine
  have ready := (machine.gateAt selected (pc ▸ lo) (pc ▸ hi)).ready (pc ▸ single) i
  obtain ⟨task,execution,_⟩ := machine.user selected
  have fetch := machine.fetch selected (jump_bytes k)
  have atPC : CodeIn (codeRange s.RIP (instructionBytes (writeJump k) 6)) s := pc ▸ fetch
  obtain ⟨code,lower⟩ := codeAt_of_codeIn atPC (by omega) (by omega)
  have allowed := refusal_of_codeAt s _ accepted code lower
  obtain ⟨raw,taken,fall⟩ := write_jump_targets k
  rw [raw] at fetch
  letI : X86.Machine.Bindings := LinuxUserProofs.Platform.Profile.bindings i.tsc
  letI : Translate_Linear_To_Physical.Semantics KernelData :=
    ⟨LinuxUser.Machine.Platform.translate (pageFaultPresent := i.pageFaultPresent)⟩
  letI : Handle_Vectored_Event.Semantics KernelData := ⟨LinuxUser.Machine.Platform.deliver⟩
  letI := memoryModel i.tsc i.pageFaultPresent
  letI := dataModel i.tsc i.pageFaultPresent
  obtain ⟨u,step,_,effect,same⟩ := engineStep_of_stepExact s pid1 task i execution ready
    (jcc_rel32_effect_step (σ := KernelData) (writeJump k) (writeCC k) (wireDisp32 (writeJump k) 2))
    (jcc_rel32_effect_exact (σ := KernelData) (writeJump k) (writeCC k) (wireDisp32 (writeJump k) 2))
    fetch ⟨pc,fun _ => target⟩ allowed
  refine ⟨finish,ret,f,next,u,returned,step,same,?_⟩
  have rip := effect.rip
  change u.RIP = (if condHolds (writeCC k) (StatusFlags.ofRFLAGS s.RFLAGS) then _ else writeJump k + 6) at rip
  have flag : (StatusFlags.ofRFLAGS s.RFLAGS).ZF = decide (ret = Int.ofNat f.encode.size) := zf
  rw [taken,fall] at rip
  by_cases side : k.val < 2
  · have cc : writeCC k = 4 := by simp [writeCC,side]
    rw [cc,condHolds_4,flag] at rip
    simpa [side] using rip
  · have cc : writeCC k = 5 := by simp [writeCC,side]
    rw [cc,condHolds_5,flag] at rip
    by_cases eq : ret = Int.ofNat f.encode.size <;> simpa [side,eq] using rip

inductive WireDirectJump where
  | cleanup (k : Fin 3)
  | committed
  | weights

def WireDirectJump.pc : WireDirectJump → BitVec 64
  | .cleanup k => cleanupJump k
  | .committed => 0x400fa9
  | .weights => 0x401000

def WireDirectJump.target : WireDirectJump → BitVec 64
  | .cleanup _ => 0x4009a6
  | .committed | .weights => 0x40108a

theorem WireDirectJump.target_checked (j : WireDirectJump) :
    instructionBytes j.pc 5 = 0xe9 :: immBytes 32 (wireDisp32 j.pc 1) ∧
    branchTarget j.pc 5 ((wireDisp32 j.pc 1).signExtend 64) = j.target := by
  cases j with
  | cleanup k => exact write_cleanup_targets k
  | committed | weights => decide +kernel

theorem WireDirectJump.run (jump : WireDirectJump) {h s w} (inv : Invariant installed h s w)
    (active : gateUser s) (pc : s.RIP = jump.pc) (i : StepInputs) :
    ∃ u, Engine.step P s (.run i) = .next u [] ∧ u.external = s.external ∧ u.RIP = jump.target ∧
      ReadyToStepAt i.tsc i.pageFaultPresent u ∧ fixedPart u = fixedPart s := by
  have sub : ∀ x ∈ codeRange (jump.pc) (instructionBytes (jump.pc) 5), x ∈ Img.code := by
    apply Lift.codeRange_sub_section (s := Img.textSection) (sections := Img.sections)
      (by simp [Img.sections]) ((jump.pc).toNat - 0x400000) 5
    all_goals clear pc; cases jump with
    | cleanup k => revert k; decide +kernel
    | committed | weights => decide +kernel
  have facts : ∀ j : WireDirectJump, 0x400000 ≤ (j.pc).toNat ∧ (j.pc).toNat < 0x407000 ∧
      (j.pc).toNat ∉ ReleasePC.repeatString ∧ (instructionBytes (j.pc) 5).length = 5 ∧
      refusalFree (instructionBytes (j.pc) 5) = true := by
    intro j
    cases j with
    | cleanup k => revert k; decide +kernel
    | committed | weights => decide +kernel
  obtain ⟨lo,hi,single,len,accept⟩ := facts jump
  let machine := inv.endpoint.refined.machine
  have ready := (machine.gateAt active (pc ▸ lo) (pc ▸ hi)).ready (pc ▸ single) i
  obtain ⟨task,execution,_⟩ := machine.user active
  have fetch := machine.fetch active sub
  have atPC : CodeIn (codeRange s.RIP (instructionBytes (jump.pc) 5)) s := pc ▸ fetch
  obtain ⟨code,lower⟩ := codeAt_of_codeIn atPC (by omega) (by omega)
  have allowed := refusal_of_codeAt s _ accept code lower
  obtain ⟨actual,target⟩ := jump.target_checked
  rw [actual] at fetch
  letI : X86.Machine.Bindings := LinuxUserProofs.Platform.Profile.bindings i.tsc
  letI : Translate_Linear_To_Physical.Semantics KernelData :=
    ⟨LinuxUser.Machine.Platform.translate (pageFaultPresent := i.pageFaultPresent)⟩
  letI : Handle_Vectored_Event.Semantics KernelData := ⟨LinuxUser.Machine.Platform.deliver⟩
  letI := memoryModel i.tsc i.pageFaultPresent
  letI := dataModel i.tsc i.pageFaultPresent
  letI := stackModel i.tsc i.pageFaultPresent
  have low : (branchTarget (jump.pc) 5 ((wireDisp32 (jump.pc) 1).signExtend 64)).toNat <
      memoryLimit KernelData := by
    rw [target]
    cases jump <;> change _ < 2^47 <;> simp only [WireDirectJump.target] <;> decide
  obtain ⟨u,step,readyAfter,effect,same⟩ := engineStep_of_stepExact s pid1 task i execution ready
    (jmp_rel32_effect_step_data (σ := KernelData) (jump.pc) (wireDisp32 (jump.pc) 1) low)
    (jmp_rel32_effect_exact_data (σ := KernelData) (jump.pc) (wireDisp32 (jump.pc) 1) low)
    fetch pc allowed
  exact ⟨u,step,same,by simpa [jmpEffect,branchEffect,target] using effect.rip, readyAfter, effect.agrees.rest⟩

/-- DOC and READY fall through to these direct jumps on a short write. Terminal
FAIL always returns to the third jump. All three transfer to the gate_main epilogue at 0x4009a6
with no kernel event or memory change. -/
theorem cleanup_jump_state {h s w} (inv : Invariant installed h s w) (active : gateUser s)
    (k : Fin 3) (pc : s.RIP = cleanupJump k) (i : StepInputs) :
    ∃ u, Engine.step P s (.run i) = .next u [] ∧ u.external = s.external ∧ u.RIP = 0x4009a6 ∧
      ReadyToStepAt i.tsc i.pageFaultPresent u ∧ fixedPart u = fixedPart s := by
  exact (WireDirectJump.cleanup k).run inv active pc i

end ProvableZdr.Gate.Contracts.Wire
