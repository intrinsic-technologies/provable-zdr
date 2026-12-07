import ProvableZdr.Gate.Proof.Machine.Extra.ChildCall
import ProvableZdr.Gate.Proof.Machine.Extra.ChildWord

namespace ProvableZdr.Gate.Proof.Extra.ChildTrack
open Spec Spec.Gate LinuxUser LinuxUserProofs X86 X86.Helpers X86.UserProcess X86Proofs Census

private def DupCall.checkRegs (k : DupCall) (zero : Option Bool) : ArmRegs where
  zf := zero
  rdi := match k with | .input => some 2 | _ => none
  base := match k with | .input => true | _ => false
  r14 := match k with | .input => false | _ => true

noncomputable def DupCall.mark : DupCall → FastEffectSite
  | .input => F4011a0P13.row404452 | .stdout => F4011a0P13.row404475 | .stderr => F4011a0P13.row404498
noncomputable def DupCall.compare : DupCall → FastEffectSite
  | .input => F4011a0P13.row404455 | .stdout => F4011a0P13.row404478 | .stderr => F4011a0P13.row40449b
def DupCall.jump : DupCall → BitVec 64
  | .input => 0x404458 | .stdout => 0x40447c | .stderr => 0x40449f

private theorem keep_check {s u : KernelState} {tid j} {k : DupCall} {a b : Option Bool}
    (row : (k.checkRegs a).holds s tid (Machine.ThreadContext.capture s) k.k j)
    (kernel : u.external = s.external) (rbx : u.regValue .rbx = s.regValue .rbx)
    (di : u.regValue .rdi = s.regValue .rdi) (hi : u.regValue .r14 = s.regValue .r14)
    (flag : ∀ f, b = some f → u.RFLAGS.getLsbD 6 = f) :
    (k.checkRegs b).holds u tid (Machine.ThreadContext.capture u) k.k j := by
  obtain ⟨_,_,_,_,base,input,_,high,_,idx⟩ := row
  refine ⟨nofun,flag,fun _ => nofun,nofun,?_,?_,fun _ => nofun,?_,fun _ => nofun,idx⟩
  · intro active
    obtain ⟨ptr,inp,out⟩ := base active
    exact ⟨(congrArg BitVec.toNat rbx).trans ptr,by simpa only [taskBytes,taskByte,kernel] using inp,
      by simpa only [taskBytes,taskByte,kernel] using out⟩
  · exact fun n h => (congrArg BitVec.toNat di).trans (input n h)
  · exact fun h => (congrArg BitVec.toNat hi).trans (high h)

/-- The three MOV BPL,imm instructions preserve the descriptor registers
as they set the error marker for their stage. -/
theorem dup_mark_step (k : DupCall) {s : KernelState} {tid p j} (held : Holds rules tid p (.setup j) s)
    (ref : KernelData.UserExecution s.external tid) (user : s.external.userExecution? tid = some ref)
    (image : VM.CodeInSpace Img.image s.external ref.task.space) (i : StepInputs)
    (ready : ReadyToStepAt i.tsc i.pageFaultPresent s) (pc : s.RIP = k.mark.pc) :
    ∃ u, Engine.step P s (.run i) = .next u [] ∧ u.RIP = k.compare.pc ∧ u.external = s.external ∧
      ReadyToStepAt i.tsc i.pageFaultPresent u ∧ Holds rules tid p (.setup j) u := by
  have row := arm_source (k := k.k) (regs := k.checkRegs none) held ref (congrArg BitVec.toNat pc)
    (by cases k <;> decide +kernel) (by cases k <;> decide +kernel)
  obtain ⟨u,ran,next,holds,frame⟩ := census_run k.mark ref user image i ready pc (by cases k <;> exact pc)
  have rip : u.RIP = k.compare.pc := by cases k <;> exact holds.rip
  have same : u.external = s.external := by cases k <;> exact frame
  have keep (r : BitVec 5) (ne : r ≠ 5) : u.GPR[gprIndex r] = s.GPR[gprIndex r] := by
    apply holds.agrees.agree (.reg r) _ rfl
    cases k <;> change Component.reg r ∉ [.reg 5,.rip] <;> simp <;> exact ne
  exact ⟨u,ran,rip,same,next,arm_target held ref same (k.compare.pc.toNat,k.k,k.checkRegs none)
    (by cases k <;> decide +kernel) (congrArg BitVec.toNat rip)
    (keep_check row same (keep 3 (by decide)) (keep 7 (by decide)) (keep 14 (by decide)) (fun _ => nofun))⟩

/-- The input fd is 2 and the stdout and stderr source fd is 5. These
TEST/CMP instructions therefore clear ZF before each conditional jump. -/
theorem dup_compare_step (k : DupCall) {s : KernelState} {tid p j} (held : Holds rules tid p (.setup j) s)
    (ref : KernelData.UserExecution s.external tid) (user : s.external.userExecution? tid = some ref)
    (image : VM.CodeInSpace Img.image s.external ref.task.space) (i : StepInputs)
    (ready : ReadyToStepAt i.tsc i.pageFaultPresent s) (pc : s.RIP = k.compare.pc) :
    ∃ u, Engine.step P s (.run i) = .next u [] ∧ u.RIP = k.jump ∧ u.external = s.external ∧
      ReadyToStepAt i.tsc i.pageFaultPresent u ∧ Holds rules tid p (.setup j) u := by
  have row := arm_source (k := k.k) (regs := k.checkRegs none) held ref (congrArg BitVec.toNat pc)
    (by cases k <;> decide +kernel) (by cases k <;> decide +kernel)
  obtain ⟨u,ran,next,holds,frame⟩ := census_run k.compare ref user image i ready pc (by cases k <;> exact pc)
  have rip : u.RIP = k.jump := by cases k <;> exact holds.rip
  have same : u.external = s.external := by cases k <;> exact frame
  have keep (r : BitVec 5) : u.GPR[gprIndex r] = s.GPR[gprIndex r] := by
    apply holds.agrees.agree (.reg r) _ rfl
    cases k <;> change Component.reg r ∉ [.flags,.rip] <;> simp
  have flag : u.RFLAGS.getLsbD 6 = false := by
    cases k with
    | input =>
      have reg : s.regValue .rdi = 2 := BitVec.toNat_inj.mp (row.2.2.2.2.2.1 _ rfl)
      have raw : u.RFLAGS.getLsbD 6 = ((s.regValue .rdi &&& s.regValue .rdi) == 0) := holds.flags.2.2.2.1
      rw [reg] at raw
      exact raw
    | stdout =>
      have reg : s.regValue .r14 = 5 := BitVec.toNat_inj.mp (row.2.2.2.2.2.2.2.1 rfl)
      have raw : u.RFLAGS.getLsbD 6 = (((s.regValue .r14).setWidth 32 - 1) == 0) := holds.flags.2.2.2.1
      rw [reg] at raw
      exact raw
    | stderr =>
      have reg : s.regValue .r14 = 5 := BitVec.toNat_inj.mp (row.2.2.2.2.2.2.2.1 rfl)
      have raw : u.RFLAGS.getLsbD 6 = (((s.regValue .r14).setWidth 32 - 2) == 0) := holds.flags.2.2.2.1
      rw [reg] at raw
      exact raw
  exact ⟨u,ran,rip,same,next,arm_target held ref same (k.jump.toNat,k.k,k.checkRegs (some false))
    (by cases k <;> decide +kernel) (congrArg BitVec.toNat rip)
    (keep_check row same (keep 3) (keep 7) (keep 14) (fun _ h => (Option.some.inj h) ▸ flag))⟩

/-- Execute a near conditional jump to the common reporter entry. -/
theorem branch_to_reporter {s : KernelState} {tid} (ref : KernelData.UserExecution s.external tid)
    (user : s.external.userExecution? tid = some ref) (image : VM.CodeInSpace Img.image s.external ref.task.space)
    (i : StepInputs) (ready : ReadyToStepAt i.tsc i.pageFaultPresent s)
    (atPc : BitVec 64) (cc : BitVec 4) (disp : BitVec 32) (pc : s.RIP = atPc)
    (dest : branchTarget atPc 6 (disp.signExtend 64) = 0x405db1)
    (text : ∀ x ∈ codeRange atPc (0x0f :: jccOpcode32 cc :: immBytes 32 disp), x ∈ Img.code)
    (free : refusalFree (0x0f :: jccOpcode32 cc :: immBytes 32 disp) = true) :
    ∃ u, Engine.step P s (.run i) = .next u [] ∧
      u.RIP = (if condHolds cc (StatusFlags.ofRFLAGS s.RFLAGS) then 0x405db1 else atPc + 6) ∧
      u.external = s.external ∧ ReadyToStepAt i.tsc i.pageFaultPresent u ∧
      ∀ r : BitVec 5, u.GPR[gprIndex r] = s.GPR[gprIndex r] := by
  let bs := 0x0f :: jccOpcode32 cc :: immBytes 32 disp
  have img : CodeIn Img.code s := VM.codeIn_of_space ref.selected (TaskAt.lookup ref.toTaskAt) rfl image
  have fetch : CodeIn (codeRange atPc bs) s := fun x hx => img x (text x hx)
  obtain ⟨encoded,low⟩ := codeAt_of_codeIn (show CodeIn (codeRange s.RIP bs) s from pc ▸ fetch)
    (by simp [bs]) (by simp [bs,immBytes])
  letI : X86.Machine.Bindings := LinuxUserProofs.Platform.Profile.bindings i.tsc
  letI : Translate_Linear_To_Physical.Semantics KernelData := ⟨LinuxUser.Machine.Platform.translate (pageFaultPresent := i.pageFaultPresent)⟩
  letI : Handle_Vectored_Event.Semantics KernelData := ⟨LinuxUser.Machine.Platform.deliver⟩
  letI := memoryModel i.tsc i.pageFaultPresent
  letI := dataModel i.tsc i.pageFaultPresent
  obtain ⟨u,ran,next,holds,frame⟩ := engineStep_of_stepExact s tid ref i user ready
    (jcc_rel32_effect_step (σ := KernelData) atPc cc disp) (jcc_rel32_effect_exact (σ := KernelData) atPc cc disp)
    fetch ⟨pc,fun _ => by change (branchTarget _ _ _).toNat < 2^47; rw [dest]; decide⟩
    (refusal_of_codeAt s bs free encoded low)
  refine ⟨u,ran,?_,frame,next,fun r => holds.agrees.agree (.reg r) (by simp [jccEffect]) rfl⟩
  have rip := holds.rip
  change u.RIP = (if condHolds cc _ then branchTarget atPc 6 (disp.signExtend 64) else atPc + 6) at rip
  rwa [dest] at rip

/-- Each pre-call descriptor comparison falls through to the measured
argument setup. Its checked fd cannot take the equality branch. -/
theorem dup_jump_step (k : DupCall) {s : KernelState} {tid p j} (held : Holds rules tid p (.setup j) s)
    (ref : KernelData.UserExecution s.external tid) (user : s.external.userExecution? tid = some ref)
    (image : VM.CodeInSpace Img.image s.external ref.task.space) (i : StepInputs)
    (ready : ReadyToStepAt i.tsc i.pageFaultPresent s) (pc : s.RIP = k.jump) :
    ∃ u, Engine.step P s (.run i) = .next u [] ∧ u.RIP = k.jump + (6 : BitVec 64) ∧ u.external = s.external ∧
      ReadyToStepAt i.tsc i.pageFaultPresent u ∧ Holds rules tid p (.setup j) u := by
  have row := arm_source (k := k.k) (regs := k.checkRegs (some false)) held ref (congrArg BitVec.toNat pc)
    (by cases k <;> decide +kernel) (by cases k <;> decide +kernel)
  let disp := ((0x405db1 : BitVec 64) - (k.jump + (6 : BitVec 64))).setWidth 32
  have code : ∀ x ∈ codeRange k.jump (0x0f :: jccOpcode32 4 :: immBytes 32 disp), x ∈ Img.code := by
    apply Lift.codeRange_sub_section (sections := Img.sections) (s := Img.textSection) (by simp [Img.sections]) (k.jump.toNat - 0x400000) 6
    all_goals cases k <;> decide +kernel
  obtain ⟨u,ran,rip,same,next,keep⟩ := branch_to_reporter ref user image i ready k.jump 4 disp pc
    (by cases k <;> decide +kernel) code (by cases k <;> decide +kernel)
  have clear : (StatusFlags.ofRFLAGS s.RFLAGS).ZF = false := row.2.1 false rfl
  rw [condHolds_4,clear] at rip
  have atNext : u.RIP = k.jump + (6 : BitVec 64) := rip
  exact ⟨u,ran,atNext,same,next,arm_target held ref same ((k.jump + (6 : BitVec 64)).toNat,k.k,k.checkRegs none)
    (by cases k <;> decide +kernel) (congrArg BitVec.toNat atNext)
    (keep_check row same (keep 3) (keep 7) (keep 14) (fun _ => nofun))⟩

noncomputable def DupCall.setTarget : DupCall → FastEffectSite
  | .input => F4011a0P13.row404465 | .stdout => F4011a0P13.row404482 | .stderr => F4011a0P13.row4044a5

private def DupCall.targetArgs (k : DupCall) : ArmRegs :=
  { r14 := true,rdi := match k with | .input => some 2 | _ => none }

def DupCall.afterTarget : DupCall → BitVec 64
  | .input => 0x404467 | .stdout => 0x404487 | .stderr => 0x4044aa

/-- XOR ESI,ESI or MOV ESI,imm32 sets the target descriptor to 0, 1 or 2. -/
theorem dup_target_step (k : DupCall) {s : KernelState} {tid p j} (held : Holds rules tid p (.setup j) s)
    (ref : KernelData.UserExecution s.external tid) (user : s.external.userExecution? tid = some ref)
    (image : VM.CodeInSpace Img.image s.external ref.task.space) (i : StepInputs)
    (ready : ReadyToStepAt i.tsc i.pageFaultPresent s) (pc : s.RIP = k.setTarget.pc) :
    ∃ u, Engine.step P s (.run i) = .next u [] ∧ u.RIP = k.afterTarget ∧ u.external = s.external ∧
      ReadyToStepAt i.tsc i.pageFaultPresent u ∧ Holds rules tid p (.setup j) u := by
  have row := arm_source (k := k.k) (regs := k.targetArgs) held ref (congrArg BitVec.toNat pc)
    (by cases k <;> decide +kernel) (by cases k <;> decide +kernel)
  obtain ⟨u,ran,next,holds,frame⟩ := census_run k.setTarget ref user image i ready pc (by cases k <;> exact pc)
  have rip : u.RIP = k.afterTarget := by cases k <;> exact holds.rip
  have same : u.external = s.external := by cases k <;> exact frame
  have keep (r : BitVec 5) (apart : r ≠ 6) : u.GPR[gprIndex r] = s.GPR[gprIndex r] := by
    apply holds.agrees.agree (.reg r) _ rfl
    cases k
    · change Component.reg r ∉ [.reg 6,.flags,.rip]; simp; exact apart
    all_goals change Component.reg r ∉ [.reg 6,.rip]; simp; exact apart
  have value : (u.regValue .rsi).toNat = k.k := by
    cases k with
    | input =>
      have effect : u.regValue .rsi = (((s.regValue .rsi).setWidth 32) ^^^ ((s.regValue .rsi).setWidth 32)).setWidth 64 := holds.writes
      rw [effect,BitVec.xor_self]; rfl
    | stdout => exact congrArg BitVec.toNat (show u.regValue .rsi = 1 from holds.writes)
    | stderr => exact congrArg BitVec.toNat (show u.regValue .rsi = 2 from holds.writes)
  obtain ⟨_,_,_,_,_,di,_,out,_,stage⟩ := row
  let dst := {k.targetArgs with rsi := some k.k}
  exact ⟨u,ran,rip,same,next,arm_target held ref same (k.afterTarget.toNat,k.k,dst)
    (by cases k <;> decide +kernel) (congrArg BitVec.toNat rip)
    ⟨nofun,fun _ => nofun,fun _ => nofun,nofun,nofun,
      fun n h => (congrArg BitVec.toNat (keep 7 (by decide))).trans (di n h),
      fun _ h => (Option.some.inj h) ▸ value,
      fun h => (congrArg BitVec.toNat (keep 14 (by decide))).trans (out h),fun _ => nofun,stage⟩⟩

/-- The stdout and stderr calls copy descriptor 5 from R14 into RDI. -/
theorem dup_source_step (k : DupCall) (later : k.k ≠ 0) {s : KernelState} {tid p j} (held : Holds rules tid p (.setup j) s)
    (ref : KernelData.UserExecution s.external tid) (user : s.external.userExecution? tid = some ref)
    (image : VM.CodeInSpace Img.image s.external ref.task.space) (i : StepInputs)
    (ready : ReadyToStepAt i.tsc i.pageFaultPresent s) (pc : s.RIP = k.afterTarget) :
    ∃ u, Engine.step P s (.run i) = .next u [] ∧ u.RIP = k.pc ∧ u.external = s.external ∧
      ReadyToStepAt i.tsc i.pageFaultPresent u ∧ Holds rules tid p (.setup j) u := by
  let r := match k with | .stderr => F4011a0P13.row4044aa | _ => F4011a0P13.row404487
  have notInput : k ≠ .input := by rintro rfl; exact later rfl
  have atPc : s.RIP = r.pc := by cases k <;> first | contradiction | exact pc
  have row := arm_source (k := k.k) (regs := {r14 := true,rsi := some k.k}) held ref (congrArg BitVec.toNat atPc)
    (by cases k <;> first | contradiction | decide +kernel) (by cases k <;> decide +kernel)
  obtain ⟨u,ran,next,holds,frame⟩ := census_run r ref user image i ready atPc (by cases k <;> exact atPc)
  have rip : u.RIP = k.pc := by cases k <;> first | contradiction | exact holds.rip
  have same : u.external = s.external := by cases k <;> exact frame
  have keep (ridx : BitVec 5) (apart : ridx ≠ 7) : u.GPR[gprIndex ridx] = s.GPR[gprIndex ridx] := by
    apply holds.agrees.agree (.reg ridx) _ rfl
    cases k <;> change Component.reg ridx ∉ [.reg 7,.rip] <;> simp <;> exact apart
  obtain ⟨_,_,_,_,_,_,si,out,_,stage⟩ := row
  have value : u.regValue .rdi = s.regValue .r14 := by cases k <;> exact holds.writes
  have src := (congrArg BitVec.toNat value).trans (out rfl)
  have dest : (u.regValue .rsi).toNat = k.k := (congrArg BitVec.toNat (keep 6 (by decide))).trans (si _ rfl)
  have outReg : (u.regValue .r14).toNat = 5 := (congrArg BitVec.toNat (keep 14 (by decide))).trans (out rfl)
  refine ⟨u,ran,rip,same,next,arm_target held ref same (k.pc.toNat,k.k,{r14 := true,rdi := some 5,rsi := some k.k})
    (by cases k <;> first | contradiction | decide +kernel) (congrArg BitVec.toNat rip) ?_⟩
  simpa [ArmRegs.holds,Machine.ThreadContext.capture,Machine.ThreadContext.get,X86.State.regValue]
    using And.intro src (And.intro dest (And.intro outReg stage))

end ProvableZdr.Gate.Proof.Extra.ChildTrack
