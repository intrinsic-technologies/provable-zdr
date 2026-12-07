import ProvableZdr.Gate.Proof.Invariant
import ProvableZdr.Gate.Contracts.Launch.ChildReturn
import X86Proofs.Lift.Generated.Footprints.Test
import X86Proofs.Lift.Generated.Footprints.Cmp
import LinuxUserProofs.Lift.Eval
import X86Proofs.Instructions.Branch.Triple
import LinuxUserProofs.Step.Models

namespace ProvableZdr.Gate.Proof
open Spec Spec.Gate LinuxUser LinuxUserProofs X86 X86.Helpers X86.UserProcess X86Proofs X86Proofs.Lift

private inductive Jump | sign | zero | child deriving DecidableEq
private def Jump.pc : Jump → BitVec 64 | .sign => 0x4037ad | .zero => 0x4037b3 | .child => 0x4005f7
private def Jump.cc : Jump → BitVec 4 | .sign => 8 | .zero => 4 | .child => 5
private def Jump.disp : Jump → BitVec 32 | .sign => 0x2ae | .zero => 0xc8b | .child => 0x2e8
private def Jump.bytes (j : Jump) : List UInt8 := 0x0f :: jccOpcode32 j.cc :: immBytes 32 j.disp

private theorem jump_bytes (j : Jump) : ∀ x ∈ codeRange j.pc j.bytes, x ∈ Img.code := by
  apply codeRange_sub_section (sections := Img.sections) (s := Img.textSection) (by simp [Img.sections]) (j.pc.toNat - 0x400000) 6
  all_goals cases j <;> decide +kernel

private theorem jump_run {z : KernelState} {s : KernelState} {tid : Tid}
    (task : KernelData.UserExecution s.external tid) (exec : s.external.userExecution? tid = some task)
    (image : CodeIn Img.code s)
    (same : z.external = s.external) (j : Jump) (pc : z.RIP = j.pc) (i : StepInputs)
    (ready : ReadyToStepAt i.tsc i.pageFaultPresent z) :
    ∃ u, Engine.step P z (.run i) = .next u [] ∧ u.external = s.external ∧
      ReadyToStepAt i.tsc i.pageFaultPresent u ∧ StatusFlags.ofRFLAGS u.RFLAGS = StatusFlags.ofRFLAGS z.RFLAGS ∧
      u.RIP = (if condHolds j.cc (StatusFlags.ofRFLAGS z.RFLAGS) then branchTarget j.pc 6 (j.disp.signExtend 64) else j.pc + 6) ∧
      ∀ r : BitVec 5, u.GPR[gprIndex r] = z.GPR[gprIndex r] := by
  obtain ⟨ref, live⟩ : ∃ ref, z.external.userExecution? tid = some ref := by rw [same]; exact ⟨task,exec⟩
  have fetch : CodeIn (codeRange j.pc j.bytes) z := by
    intro x member
    change _ ∧ MemoryLayout.CodeByte z.external _ _
    rw [same]; exact image x (jump_bytes j x member)
  have atPc : CodeIn (codeRange z.RIP j.bytes) z := pc ▸ fetch
  obtain ⟨bytes,low⟩ := codeAt_of_codeIn atPc (by cases j <;> decide) (by cases j <;> decide)
  have free := refusal_of_codeAt z j.bytes (by cases j <;> decide) bytes low
  letI : X86.Machine.Bindings := LinuxUserProofs.Platform.Profile.bindings i.tsc
  letI : Translate_Linear_To_Physical.Semantics KernelData := ⟨LinuxUser.Machine.Platform.translate (pageFaultPresent := i.pageFaultPresent)⟩
  letI : Handle_Vectored_Event.Semantics KernelData := ⟨LinuxUser.Machine.Platform.deliver⟩
  letI := memoryModel i.tsc i.pageFaultPresent
  letI := dataModel i.tsc i.pageFaultPresent
  obtain ⟨u,run,next,holds,frame⟩ := engineStep_of_stepExact z tid ref i live ready
    (jcc_rel32_effect_step (σ := KernelData) j.pc j.cc j.disp)
    (jcc_rel32_effect_exact (σ := KernelData) j.pc j.cc j.disp) fetch
    ⟨pc,fun _ => by change _ < 2^47; cases j <;> decide⟩ free
  have flags := holds.agrees.agree .flags (by simp [jccEffect]) rfl
  exact ⟨u,run, frame.trans same,next,flags,holds.rip,fun r => holds.agrees.agree (.reg r) (by simp [jccEffect]) rfl⟩

/-- TEST RAX,RAX in the selected child sets the two branch conditions. -/
theorem fork_test_frame {s : KernelState} {tid : Tid}
    (task : KernelData.UserExecution s.external tid) (exec : s.external.userExecution? tid = some task)
    (image : CodeIn Img.code s) (pc : s.RIP = 0x4037aa) (isZero : (Operand.reg 0 : Operand 64).read s = 0)
    (test : StepInputs) (ready : ReadyToStepAt test.tsc test.pageFaultPresent s) :
    ∃ u, Engine.step P s (.run test) = .next u [] ∧ u.RIP = 0x4037ad ∧ u.external = s.external ∧
      ReadyToStepAt test.tsc test.pageFaultPresent u ∧ u.RFLAGS.getLsbD 7 = false ∧
      u.RFLAGS.getLsbD 6 = true ∧ ∀ r : BitVec 5, u.GPR[gprIndex r] = s.GPR[gprIndex r] := by
  have code : ∀ x ∈ codeRange 0x4037aa [0x48,0x85,0xc0], x ∈ Img.code := by
    apply codeRange_sub_section (sections := Img.sections) (s := Img.textSection) (by simp [Img.sections]) 0x37aa 3 <;> decide +kernel
  have fetch : CodeIn (codeRange 0x4037aa [0x48,0x85,0xc0]) s := fun x hx => image x (code x hx)
  have atPc : CodeIn (codeRange s.RIP [0x48,0x85,0xc0]) s := pc ▸ fetch
  obtain ⟨bytes,low⟩ := codeAt_of_codeIn atPc (by decide) (by decide)
  obtain ⟨u,tr,next,holds,frame⟩ := engineStep_of_stepExact s tid task test exec ready
    (StepEffectAt.of_model (test_r64_r64_effect_step 0x4037aa 0x48 0xc0 (by decide) (by decide)) test.tsc test.pageFaultPresent)
    (StepExactAt.of_model (test_r64_r64_effect_exact 0x4037aa 0x48 0xc0 (by decide) (by decide)) test.tsc test.pageFaultPresent)
    fetch pc (refusal_of_codeAt s _ (by decide) bytes low)
  have sf := holds.flags.2.2.2.2.1
  have zf := holds.flags.2.2.2.1
  change (StatusFlags.ofRFLAGS u.RFLAGS).SF = _ at sf
  change (StatusFlags.ofRFLAGS u.RFLAGS).ZF = _ at zf
  let val := (Operand.reg 0 : Operand 64).read s
  change _ = (val &&& val).msb at sf
  change _ = (val &&& val == 0) at zf
  simp only [BitVec.and_self] at sf zf
  have hval : val = 0 := isZero
  rw [hval] at sf zf
  exact ⟨u,tr,holds.rip,frame,next,sf,zf,fun r => holds.agrees.agree (.reg r) (by simp) rfl⟩

/-- The sign branch falls through after the child's zero return. -/
theorem fork_sign_frame {s : KernelState} {tid : Tid}
    (task : KernelData.UserExecution s.external tid) (exec : s.external.userExecution? tid = some task)
    (image : CodeIn Img.code s) (pc : s.RIP = 0x4037ad) (clear : s.RFLAGS.getLsbD 7 = false)
    (i : StepInputs) (ready : ReadyToStepAt i.tsc i.pageFaultPresent s) :
    ∃ u, Engine.step P s (.run i) = .next u [] ∧ u.RIP = 0x4037b3 ∧ u.external = s.external ∧
      ReadyToStepAt i.tsc i.pageFaultPresent u ∧ u.RFLAGS.getLsbD 6 = s.RFLAGS.getLsbD 6 ∧
      ∀ r : BitVec 5, u.GPR[gprIndex r] = s.GPR[gprIndex r] := by
  obtain ⟨u,ran,same,next,flags,rip,regs⟩ := jump_run task exec image rfl .sign pc i ready
  change u.RIP = (if condHolds 8 _ then 0x403a61 else 0x4037b3) at rip
  have sf : (StatusFlags.ofRFLAGS s.RFLAGS).SF = false := clear
  rw [condHolds_8,sf] at rip
  exact ⟨u,ran,rip,same,next,congrArg StatusFlags.ZF flags,regs⟩

/-- The zero branch enters the dup2 arm with the forked session registers. -/
theorem fork_zero_frame {s : KernelState} {tid : Tid}
    (task : KernelData.UserExecution s.external tid) (exec : s.external.userExecution? tid = some task)
    (image : CodeIn Img.code s) (pc : s.RIP = 0x4037b3) (set : s.RFLAGS.getLsbD 6 = true)
    (i : StepInputs) (ready : ReadyToStepAt i.tsc i.pageFaultPresent s) :
    ∃ u, Engine.step P s (.run i) = .next u [] ∧ u.RIP = 0x404444 ∧ u.external = s.external ∧
      ReadyToStepAt i.tsc i.pageFaultPresent u ∧ ∀ r : BitVec 5, u.GPR[gprIndex r] = s.GPR[gprIndex r] := by
  obtain ⟨u,ran,same,next,_,rip,regs⟩ := jump_run task exec image rfl .zero pc i ready
  change u.RIP = (if condHolds 4 _ then 0x404444 else 0x4037b9) at rip
  have zf : (StatusFlags.ofRFLAGS s.RFLAGS).ZF = true := set
  rw [condHolds_4,zf] at rip
  exact ⟨u,ran,rip,same,next,regs⟩

end ProvableZdr.Gate.Proof
