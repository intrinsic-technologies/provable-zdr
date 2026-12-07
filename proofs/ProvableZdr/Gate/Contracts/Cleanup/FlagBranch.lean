import ProvableZdr.Gate.Proof.Invariant
import ProvableZdr.Gate.Contracts.Launch.ForkCall
import X86Proofs.Lift.Generated.Footprints.Test
import X86Proofs.Lift.Generated.Footprints.Cmp
import LinuxUserProofs.Lift.Eval
import X86Proofs.Instructions.Branch.Triple
import LinuxUserProofs.Step.Models

namespace ProvableZdr.Gate.Proof.Cleanup
open Spec Spec.Gate LinuxUser LinuxUserProofs X86 X86.Helpers X86.UserProcess X86Proofs X86Proofs.Lift

private inductive Jump | sign | zero | child deriving DecidableEq
private def Jump.pc : Jump → BitVec 64 | .sign => 0x4037ad | .zero => 0x4037b3 | .child => 0x4005f7
private def Jump.cc : Jump → BitVec 4 | .sign => 8 | .zero => 4 | .child => 5
private def Jump.disp : Jump → BitVec 32 | .sign => 0x2ae | .zero => 0xc8b | .child => 0x2e8
private def Jump.bytes (j : Jump) : List UInt8 := 0x0f :: jccOpcode32 j.cc :: immBytes 32 j.disp

private theorem jump_bytes (j : Jump) : ∀ x ∈ codeRange j.pc j.bytes, x ∈ Img.code := by
  apply codeRange_sub_section (sections := Img.sections) (s := Img.textSection) (by simp [Img.sections]) (j.pc.toNat - 0x400000) 6
  all_goals cases j <;> decide +kernel

private theorem jump_run {h s z w} (inv : Invariant installed h s w) (active : Control.selected s)
    (same : z.external = s.external) (j : Jump) (pc : z.RIP = j.pc) (i : StepInputs)
    (ready : ReadyToStepAt i.tsc i.pageFaultPresent z) :
    ∃ u, Engine.step P z (.run i) = .next u [] ∧ u.external = s.external ∧
      ReadyToStepAt i.tsc i.pageFaultPresent u ∧ StatusFlags.ofRFLAGS u.RFLAGS = StatusFlags.ofRFLAGS z.RFLAGS ∧
      u.RIP = (if condHolds j.cc (StatusFlags.ofRFLAGS z.RFLAGS) then branchTarget j.pc 6 (j.disp.signExtend 64) else j.pc + 6) := by
  obtain ⟨task,exec,_⟩ := inv.endpoint.refined.machine.user active
  obtain ⟨ref, live⟩ : ∃ ref, z.external.userExecution? pid1 = some ref := by rw [same]; exact ⟨task,exec⟩
  have fetch : CodeIn (codeRange j.pc j.bytes) z := by
    intro x member
    change _ ∧ MemoryLayout.CodeByte z.external _ _
    rw [same]; exact inv.endpoint.refined.machine.fetch active (jump_bytes j) x member
  have atPc : CodeIn (codeRange z.RIP j.bytes) z := pc ▸ fetch
  obtain ⟨bytes,low⟩ := codeAt_of_codeIn atPc (by cases j <;> decide) (by cases j <;> decide)
  have free := refusal_of_codeAt z j.bytes (by cases j <;> decide) bytes low
  letI : X86.Machine.Bindings := LinuxUserProofs.Platform.Profile.bindings i.tsc
  letI : Translate_Linear_To_Physical.Semantics KernelData := ⟨LinuxUser.Machine.Platform.translate (pageFaultPresent := i.pageFaultPresent)⟩
  letI : Handle_Vectored_Event.Semantics KernelData := ⟨LinuxUser.Machine.Platform.deliver⟩
  letI := memoryModel i.tsc i.pageFaultPresent
  letI := dataModel i.tsc i.pageFaultPresent
  obtain ⟨u,run,next,holds,frame⟩ := engineStep_of_stepExact z pid1 ref i live ready
    (jcc_rel32_effect_step (σ := KernelData) j.pc j.cc j.disp)
    (jcc_rel32_effect_exact (σ := KernelData) j.pc j.cc j.disp) fetch
    ⟨pc,fun _ => by change _ < 2^47; cases j <;> decide⟩ free
  have flags := holds.agrees.agree .flags (by simp [jccEffect]) rfl
  exact ⟨u,run, frame.trans same,next,flags,holds.rip⟩

/-- The measured TEST records the signed and zero tests of the actual RAX.
The two following branches can read these flags after interleaved steps. -/
theorem fork_test_step {h s w} (inv : Invariant installed h s w) (active : Control.selected s)
    (pc : s.RIP = 0x4037aa) (test : StepInputs) :
    ∃ u, Engine.step P s (.run test) = .next u [] ∧ u.RIP = 0x4037ad ∧ u.external = s.external ∧
      ReadyToStepAt test.tsc test.pageFaultPresent u ∧
      (StatusFlags.ofRFLAGS u.RFLAGS).SF = ((Operand.reg 0 : Operand 64).read s).msb ∧
      (StatusFlags.ofRFLAGS u.RFLAGS).ZF = ((Operand.reg 0 : Operand 64).read s == 0) := by
  let machine := inv.endpoint.refined.machine
  obtain ⟨task,exec,_⟩ := machine.user active
  have code : ∀ x ∈ codeRange 0x4037aa [0x48,0x85,0xc0], x ∈ Img.code := by
    apply codeRange_sub_section (sections := Img.sections) (s := Img.textSection) (by simp [Img.sections]) 0x37aa 3 <;> decide +kernel
  have fetch := machine.fetch active code
  have atPc : CodeIn (codeRange s.RIP [0x48,0x85,0xc0]) s := pc ▸ fetch
  obtain ⟨bytes,low⟩ := codeAt_of_codeIn atPc (by decide) (by decide)
  have ready := (machine.gateAt active (by rw [pc]; decide) (by rw [pc]; decide)).ready (by rw [pc]; decide) test
  obtain ⟨u,tr,next,holds,frame⟩ := engineStep_of_stepExact s pid1 task test exec ready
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
  exact ⟨u,tr,holds.rip,frame,next,sf,zf⟩

/-- The JS between the fork TEST and JE preserves the zero flag. -/
theorem fork_sign_preserves {h s w i u events} (inv : Invariant installed h s w)
    (active : Control.selected s) (pc : s.RIP = 0x4037ad)
    (step : Engine.step P s (.run i) = .next u events) :
    u.external = s.external ∧ StatusFlags.ofRFLAGS u.RFLAGS = StatusFlags.ofRFLAGS s.RFLAGS := by
  have ready := (inv.endpoint.refined.machine.gateAt active (by rw [pc]; decide) (by rw [pc]; decide)).ready
    (by rw [pc]; decide) i
  obtain ⟨next,run,frame,_,flags,_⟩ := jump_run inv active rfl .sign pc i ready
  cases (Step.Result.next.inj (step.symm.trans run)).1
  exact ⟨frame,flags⟩

/-- At the measured JE, the actual saved zero flag determines whether PID 1
enters the CHILD setter. The instruction leaves the kernel unchanged. -/
theorem fork_zero_run {h s w i u events} (inv : Invariant installed h s w)
    (active : Control.selected s) (pc : s.RIP = 0x4037b3)
    (step : Engine.step P s (.run i) = .next u events) :
    u.external = s.external ∧
      u.RIP = (if (StatusFlags.ofRFLAGS s.RFLAGS).ZF then 0x404444 else 0x4037b9) := by
  have ready := (inv.endpoint.refined.machine.gateAt active (by rw [pc]; decide) (by rw [pc]; decide)).ready
    (by rw [pc]; decide) i
  obtain ⟨next,run,frame,_,_,dest⟩ := jump_run inv active rfl .zero pc i ready
  cases (Step.Result.next.inj (step.symm.trans run)).1
  change u.RIP = (if condHolds 4 _ then 0x404444 else 0x4037b9) at dest
  exact ⟨frame,by simpa only [condHolds_4] using dest⟩

private theorem flag_access {s : KernelState} {b : UInt8} (active : Control.selected s)
    (flag : Control.gateByte s 0x44e000 = some b) :
    Accessible .Memory_Read s.external 0x44e000 1 ∧ memByte s.external 0x44e000 = b := by
  unfold Control.gateByte at flag
  cases ht : s.external.task? pid1 with
  | none => simp [ht] at flag
  | some t =>
    cases hs : s.external.space? t.space with
    | none => simp [ht,hs] at flag
    | some space =>
      have sel : LinuxUserProofs.Memory.space s.external = space := by
        simp [LinuxUserProofs.Memory.space,KernelData.currentSpace?,KernelData.currentTask?,active.1,ht,hs]
      simp only [bind,Option.bind,ht,hs,show AddressSpace.isUserAddress 0x44e000 = true by decide,↓reduceIte] at flag
      cases mp : space.mappingAt? 0x44e000 with
      | none => simp [AddressSpace.readByte?,AddressSpace.resolve,mp] at flag
      | some m =>
        cases bp : m.backing with
        | none => simp [AddressSpace.readByte?,AddressSpace.resolve,mp,bp] at flag
        | some p =>
          by_cases rd : m.permissions.allows .read = true
          · simp [AddressSpace.readByte?,AddressSpace.resolve,mp,bp,rd] at flag
            constructor
            · intro j bound
              obtain rfl : j = 0 := by omega
              refine ⟨m,by rw [sel]; exact mp,?_⟩
              change m.pagePermissions.allows .read = true
              unfold AddressSpace.Mapping.pagePermissions; rw [bp]
              cases m.kind <;> cases m.fileState <;> simpa [AddressSpace.Permissions.allows,Bool.or_assoc] using rd
            · rw [memByte_kernel _ _ (by decide),sel]
              change LinuxUserProofs.Memory.byte space s.external.backing 0x44e000 = b
              simp only [LinuxUserProofs.Memory.byte,Memory.location_of_mapping _ _ _ _ mp bp]
              exact flag
          · simp [AddressSpace.readByte?,AddressSpace.resolve,mp,bp,rd] at flag

private theorem flag_comparison (b : UInt8) : (cmpSpec b.toBitVec 0).ZF = decide (b = 0) := by
  change (b.toBitVec - 0#8 == 0#8) = _
  have sub : b.toBitVec - 0#8 = b.toBitVec := BitVec.sub_zero _
  rw [sub]
  by_cases z : b = 0
  · rw [z]; rfl
  · have nz : b.toBitVec ≠ (0 : UInt8).toBitVec := fun eq => z (UInt8.toBitVec_inj.mp eq)
    exact (beq_eq_false_iff_ne.mpr nz).trans (decide_eq_false z).symm

private def childMode := AddrMode.rip 0x4da09

private theorem child_address (z : KernelState) : childMode.addr z 0x4005f7 = 0x44e000 := by
  rw [childMode,AddrMode.addr]; decide +kernel

private theorem child_length : 3 + childMode.tail.length = 7 := by decide +kernel

private theorem child_next : (0x4005f0 : BitVec 64) + BitVec.ofNat 64 7 = 0x4005f7 := by decide +kernel

private theorem cmp_operand (s : KernelState) (i : StepInputs) :
    (Operand.mem (childMode.addr (attemptState s i.bits) (0x4005f0 + BitVec.ofNat 64 7)) : Operand 8).read (attemptState s i.bits) =
      (memByte s.external 0x44e000).toBitVec := by
  rw [child_next,child_address]; change memLoad s.external 0x44e000 8 = _
  simp [memLoad]

private theorem flag_compare {s : KernelState} {task : KernelData.UserExecution s.external pid1}
    (exec : s.external.userExecution? pid1 = some task) (cmp : StepInputs)
    (ready : ReadyToStepAt cmp.tsc cmp.pageFaultPresent s) (pc : s.RIP = 0x4005f0)
    (fetch : CodeIn (codeRange 0x4005f0 [0x80,0x3d,9,0xda,4,0,0]) s)
    (free : LinuxUser.Machine.refusal (Attempt.fetch s.external) s.RIP = none)
    (acc : Accessible .Memory_Read s.external 0x44e000 1) {b : UInt8} (byte : memByte s.external 0x44e000 = b) :
    ∃ u, Engine.step P s (.run cmp) = .next u [] ∧ u.RIP = 0x4005f7 ∧ u.external = s.external ∧
      ReadyToStepAt cmp.tsc cmp.pageFaultPresent u ∧ (StatusFlags.ofRFLAGS u.RFLAGS).ZF = decide (b = 0) := by
  letI : X86.Machine.Bindings := LinuxUserProofs.Platform.Profile.bindings cmp.tsc
  letI : Translate_Linear_To_Physical.Semantics KernelData := ⟨LinuxUser.Machine.Platform.translate (pageFaultPresent := cmp.pageFaultPresent)⟩
  letI : Handle_Vectored_Event.Semantics KernelData := ⟨LinuxUser.Machine.Platform.deliver⟩
  letI := memoryModel cmp.tsc cmp.pageFaultPresent
  letI := dataModel cmp.tsc cmp.pageFaultPresent
  have encoding : 0x80 :: childMode.modrm 7 :: (childMode.tail ++ [0]) = [0x80,0x3d,9,0xda,4,0,0] := by decide +kernel
  have accessible : DataReadable (attemptState s cmp.bits) 0x44e000 1 := ⟨by change 0x44e000 + 1 ≤ 2^47; decide,acc⟩
  have pre : DataLoadPre 0x4005f0 (fun z => childMode.addr z (0x4005f0 + BitVec.ofNat 64 (3 + childMode.tail.length))) 1 (attemptState s cmp.bits) := by
    refine ⟨pc,?_⟩
    rw [child_length,child_next,child_address]; exact accessible
  obtain ⟨u,run,next,holds,frame⟩ := engineStep_of_stepExact s pid1 task cmp exec ready
    (cmp_m8_imm8_effect_step_data (σ := KernelData) 0x4005f0 childMode (by decide) (by decide) (by decide) 0)
    (cmp_m8_imm8_effect_exact_data (σ := KernelData) 0x4005f0 childMode (by decide) (by decide) (by decide) 0)
    (encoding ▸ fetch) pre free
  have zf := holds.flags.2.2.2.1
  change (StatusFlags.ofRFLAGS u.RFLAGS).ZF = (cmpSpec ((Operand.mem (childMode.addr (attemptState s cmp.bits)
    (0x4005f0 + BitVec.ofNat 64 (3 + childMode.tail.length))) : Operand 8).read (attemptState s cmp.bits)) (0 : UInt8).toBitVec).ZF at zf
  rw [child_length,cmp_operand,byte] at zf
  have ip := holds.rip
  change u.RIP = (0x4005f0 : BitVec 64) + BitVec.ofNat 64 (3 + childMode.tail.length) at ip
  rw [child_length,child_next] at ip
  exact ⟨u,run,ip,frame,next,zf.trans (flag_comparison b)⟩

/-- With an outstanding child the reached parent PC independently excludes the child store. -/
theorem parent_outstanding_skips_child_store {h s w tid} (inv : Invariant installed h s w)
    (active : Control.selected s) (child : outstandingChild h = some tid) : s.RIP ≠ 0x404444 := by
  intro pc
  have win := inv.endpoint.refined.lifetime.parent tid child active.1 active.2
  rw [pc] at win
  exact (of_decide_eq_false (by decide) win).elim

end ProvableZdr.Gate.Proof.Cleanup
