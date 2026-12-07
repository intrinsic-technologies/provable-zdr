import ProvableZdr.Gate.Proof.Machine.Extra.ChildPostBody
import ProvableZdr.Gate.Contracts.CallSetup.JumpForm

namespace ProvableZdr.Gate.Proof.Extra.ChildTrack
open Spec Spec.Gate LinuxUser LinuxUserProofs X86 X86.Helpers X86.UserProcess X86Proofs CallSetup

def jumpTaken (s : KernelState) : JumpForm → Bool
  | .jmp8 _ | .jmp32 _ => true
  | .jcc8 cc _ | .jcc32 cc _ => condHolds cc (StatusFlags.ofRFLAGS s.RFLAGS)

/-- Use the measured JMP/Jcc encoding in the running child's address space.
The source flags select the destination; fetching and executing the branch
preserves all general registers and kernel data. -/
theorem region_jump {s : KernelState} {tid} {addr : BitVec 64} (f : JumpForm)
    (ref : KernelData.UserExecution s.external tid) (user : s.external.userExecution? tid = some ref)
    (image : VM.CodeInSpace Img.image s.external ref.task.space) (i : StepInputs)
    (ready : ReadyToStepAt i.tsc i.pageFaultPresent s) (pc : s.RIP = addr)
    (checked : f.check addr = true) :
    ∃ u, Engine.step P s (.run i) = .next u [] ∧ ReadyToStepAt i.tsc i.pageFaultPresent u ∧
      u.external = s.external ∧ (∀ r : BitVec 5, u.GPR[gprIndex r] = s.GPR[gprIndex r]) ∧
      u.RIP = (if jumpTaken s f then f.target addr else addr + BitVec.ofNat 64 f.length) := by
  obtain ⟨bytes,chunk,bounds,place,_,free,short,target,_,_⟩ := of_decide_eq_true (show decide _ = true from checked)
  have img := VM.codeIn_of_space ref.selected (TaskAt.lookup ref.toTaskAt) rfl image
  have code : CodeIn (codeRange addr f.bytes) s := fun x hx => img x
    (Lift.codeRange_sub_section (sections := Img.sections) (s := Img.textSection) (by simp [Img.sections])
      _ _ bytes chunk bounds place x hx)
  obtain ⟨fetched,low⟩ := codeAt_of_codeIn (show CodeIn (codeRange s.RIP f.bytes) s from pc ▸ code)
    (refusalFree_ne_nil free) short
  have allowed := refusal_of_codeAt s f.bytes free fetched low
  letI := Platform.Profile.bindings i.tsc
  letI : Translate_Linear_To_Physical.Semantics KernelData := ⟨LinuxUser.Machine.Platform.translate (pageFaultPresent := i.pageFaultPresent)⟩
  letI : Handle_Vectored_Event.Semantics KernelData := ⟨LinuxUser.Machine.Platform.deliver⟩
  letI := memoryModel i.tsc i.pageFaultPresent
  letI := dataModel i.tsc i.pageFaultPresent
  letI := stackModel i.tsc i.pageFaultPresent
  have one {pre : KernelState → Prop} {eff : KernelState → X86Proofs.Effect}
      (model : StepEffectAt i.tsc i.pageFaultPresent pre (codeRange addr f.bytes) eff)
      (exactModel : StepExactAt i.tsc i.pageFaultPresent pre (codeRange addr f.bytes) eff)
      (guard : pre (attemptState s i.bits)) (empty : (eff (attemptState s i.bits)).writes = [])
      (components : (eff (attemptState s i.bits)).components = [.rip]) :
      ∃ u, Engine.step P s (.run i) = .next u [] ∧ ReadyToStepAt i.tsc i.pageFaultPresent u ∧
        u.external = s.external ∧ (∀ r : BitVec 5, u.GPR[gprIndex r] = s.GPR[gprIndex r]) ∧
        u.RIP = (eff (attemptState s i.bits)).rip := by
    obtain ⟨u,run,next,hold,mem⟩ := engineStep_of_stepExact s tid ref i user ready model exactModel code guard allowed
    exact ⟨u,run,next,by simpa only [empty,applyWrites,List.foldl_nil] using mem,
      fun r => hold.agrees.agree (.reg r) (by simp [components]) rfl,hold.rip⟩
  cases f with
  | jmp8 d => exact one (jmp_rel8_effect_step_data addr d target) (jmp_rel8_effect_exact_data addr d target) pc rfl rfl
  | jmp32 d => exact one (jmp_rel32_effect_step_data addr d target) (jmp_rel32_effect_exact_data addr d target) pc rfl rfl
  | jcc8 cc d => exact one (jcc_rel8_effect_step addr cc d) (jcc_rel8_effect_exact addr cc d) ⟨pc,fun _ => target⟩ rfl rfl
  | jcc32 cc d => exact one (jcc_rel32_effect_step addr cc d) (jcc_rel32_effect_exact addr cc d) ⟨pc,fun _ => target⟩ rfl rfl

structure PostJump (pc : BitVec 64) where
  form : JumpForm
  checked : form.check pc = true := by decide +kernel
  taken : (form.target pc).toNat ∈ failPcs := by decide +kernel
  fdBefore : (form.target pc).toNat ∉ reporterFdPcs := by decide +kernel
  loadSource : (form.target pc).toNat = 0x405db1 → pc = 0x4046b6 := by decide +kernel
  fall : form.conditional = true → (pc + BitVec.ofNat 64 form.length).toNat ∈ postPcs := by decide +kernel

noncomputable def postJump? : (pc : BitVec 64) → Option (PostJump pc)
  | 0x4044d5 => some {form := .jcc32 8 0x1863}
  | 0x4044f5 => some {form := .jcc32 8 0x1848}
  | 0x404528 => some {form := .jcc32 8 0x185d}
  | 0x40455b => some {form := .jcc32 8 0x182f}
  | 0x40458e => some {form := .jcc32 8 0x1801}
  | 0x4045c3 => some {form := .jcc32 8 0x17e0}
  | 0x4045f8 => some {form := .jcc32 8 0x17b0}
  | 0x4046b6 => some {form := .jmp32 0x16f6}
  | _ => none

/-- A branch that reaches a reporter body PC establishes the reporter phase.
At the descriptor load we also need the saved base and four status-fd bytes. -/
theorem reporter_body_target {s u : KernelState} {tid p j} (setup : SetupRow s tid p j)
    (ref : KernelData.UserExecution s.external tid) {backing}
    (frame : u.external = {s.external with backing := backing}) (member : u.RIP.toNat ∈ failPcs)
    (atLoad : u.RIP.toNat = 0x405db1 → (u.regValue .rbx).toNat = 0x44e040 ∧
      taskBytes u tid 0x451094 (leBytes 4 p.statusFd)) : Holds rules tid p (.reporter j) u := by
  have region : ∀ r, taskResume? u tid = some r → InRegion u tid failPcs failWrappers r := by
    intro r hr
    cases Option.some.inj ((live_frame ref frame).symm.trans hr)
    exact .inl ⟨rfl,member⟩
  have load : ReporterLoad u tid p := by
    intro r hr _ hit
    cases Option.some.inj ((live_frame ref frame).symm.trans hr)
    exact atLoad hit
  exact ⟨⟨⟨region,load⟩,fun _ => unblocked_frame ref frame⟩,setup_frame setup ref frame
    (fun r hr => .inr (.inr (.inr (region r hr)))),load⟩

theorem post_jump_step {s : KernelState} {tid p addr} (site : PostJump addr)
    (held : Holds rules tid p (.setup 3) s) (ref : KernelData.UserExecution s.external tid)
    (user : s.external.userExecution? tid = some ref) (image : VM.CodeInSpace Img.image s.external ref.task.space)
    (i : StepInputs) (ready : ReadyToStepAt i.tsc i.pageFaultPresent s) (pc : s.RIP = addr)
    (status : jumpTaken s site.form = true → (site.form.target addr).toNat = 0x405db1 →
      (s.regValue .rbx).toNat = 0x44e040 ∧ taskBytes s tid 0x451094 (leBytes 4 p.statusFd)) :
    ∃ u, Engine.step P s (.run i) = .next u [] ∧ ReadyToStepAt i.tsc i.pageFaultPresent u ∧
      u.external = s.external ∧ u.RIP = (if jumpTaken s site.form then site.form.target addr
        else addr + BitVec.ofNat 64 site.form.length) ∧
      Holds rules tid p (if jumpTaken s site.form then .reporter 3 else .setup 3) u := by
  obtain ⟨u,run,next,frame,regs,rip⟩ := region_jump site.form ref user image i ready pc site.checked
  refine ⟨u,run,next,frame,rip,?_⟩
  cases take : jumpTaken s site.form with
  | true =>
    have hit : u.RIP = site.form.target addr := by simpa only [take,ite_true] using rip
    apply reporter_body_target held.2 ref frame (hit ▸ site.taken)
    intro load
    obtain ⟨bx,word⟩ := status take ((congrArg BitVec.toNat hit).symm.trans load)
    exact ⟨(congrArg BitVec.toNat (regs 3)).trans bx,by simpa only [taskBytes,taskByte,frame] using word⟩
  | false =>
    have hit : u.RIP = addr + BitVec.ofNat 64 site.form.length := by simpa only [take,Bool.false_eq_true,ite_false] using rip
    have cond : site.form.conditional = true := by cases f : site.form <;> simp_all [jumpTaken,JumpForm.conditional]
    exact post_body_target held ref frame (hit ▸ site.fall cond)

end ProvableZdr.Gate.Proof.Extra.ChildTrack
