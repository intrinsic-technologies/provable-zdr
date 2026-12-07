import ProvableZdr.Gate.Proof.Machine.Extra.ChildForkRun
import ProvableZdr.Gate.Census.Rows.F4011a0P13
import ProvableZdr.Gate.Census.Rows.F4011a0P19

namespace ProvableZdr.Gate.Proof.Extra.ChildTrack
open Spec Spec.Gate LinuxUser LinuxUserProofs X86 X86.UserProcess X86.Helpers X86Proofs Census

/-- Run a census instruction in the selected child's image, using its own
operand precondition. -/
theorem census_run (row : FastEffectSite) {s : KernelState} {tid}
    (ref : KernelData.UserExecution s.external tid) (user : s.external.userExecution? tid = some ref)
    (image : VM.CodeInSpace Img.image s.external ref.task.space) (i : StepInputs)
    (ready : ReadyToStepAt i.tsc i.pageFaultPresent s) (pc : s.RIP = row.pc)
    (pre : row.pre (attemptState s i.bits)) :
    ∃ u, Engine.step P s (.run i) = .next u [] ∧ ReadyToStepAt i.tsc i.pageFaultPresent u ∧
      (row.effect (attemptState s i.bits)).Holds s u ∧
      u.external = (applyWrites s (row.effect (attemptState s i.bits)).writes).external := by
  have code : CodeIn Img.code s := VM.codeIn_of_space ref.selected (TaskAt.lookup ref.toTaskAt) rfl image
  have fetch : CodeIn (codeRange row.pc row.bytes) s := fun x hx => code x (row.text x hx)
  obtain ⟨encoded,low⟩ := codeAt_of_codeIn (show CodeIn (codeRange s.RIP row.bytes) s from pc ▸ fetch)
    (refusalFree_ne_nil row.free) row.short
  exact engineStep_of_stepExact s tid ref i user ready (row.model _ _) (row.exactModel _ _)
    fetch pre (refusal_of_codeAt s _ row.free encoded low)

/-- The three MOVSXD instructions that read a descriptor out of the fork
session record, including the reporter's load into RDI. -/
inductive DescriptorLoad | input | output | status

def DescriptorLoad.disp : DescriptorLoad → BitVec 32
  | .input => 0x3040 | .output => 0x304c | .status => 0x3054

def DescriptorLoad.addr : DescriptorLoad → BitVec 64
  | .input => 0x451080 | .output => 0x45108c | .status => 0x451094

def DescriptorLoad.dst : DescriptorLoad → BitVec 5
  | .input | .status => 7 | .output => 14

noncomputable def DescriptorLoad.row : DescriptorLoad → FastEffectSite
  | .input => F4011a0P13.row40444b
  | .output => F4011a0P13.row40445e
  | .status => F4011a0P19.row405db1

/-- The destination register receives exactly the sign extension of the four
bytes held by the child at RBX plus the instruction's displacement. -/
theorem descriptor_load_step (site : DescriptorLoad) {s : KernelState} {tid}
    (ref : KernelData.UserExecution s.external tid) (user : s.external.userExecution? tid = some ref)
    (image : VM.CodeInSpace Img.image s.external ref.task.space) (i : StepInputs)
    (ready : ReadyToStepAt i.tsc i.pageFaultPresent s) (pc : s.RIP = site.row.pc)
    (base : s.regValue .rbx = 0x44e040) (word : BitVec 32)
    (bytes : taskBytes s tid site.addr.toNat (leBytes 4 word.toNat)) :
    ∃ u, Engine.step P s (.run i) = .next u [] ∧ u.RIP = site.row.pc + (7 : BitVec 64) ∧ u.external = s.external ∧
      ReadyToStepAt i.tsc i.pageFaultPresent u ∧ u.GPR[gprIndex site.dst] = word.signExtend 64 ∧
      ∀ r : BitVec 5, r ≠ site.dst → u.GPR[gprIndex r] = s.GPR[gprIndex r] := by
  obtain ⟨read,loaded⟩ := operand_of_taskBytes (n := 4) word (by decide) ref.selected bytes
  let am := AddrMode.base 3 (.d32 site.disp)
  have addr : am.addr (attemptState s i.bits) (site.row.pc + (7 : BitVec 64)) = site.addr := by
    change s.regValue .rbx + _ = _
    rw [base]
    cases site <;> rfl
  have pre := (forAllInputs_dataLoadPre (addr := fun m => am.addr m (site.row.pc + (7 : BitVec 64)))
    (s := attemptState s i.bits) (len := 4) pc).mpr (by rw [addr]; exact read)
  obtain ⟨u,ran,next,holds,frame⟩ := census_run site.row ref user image i ready pc (by cases site <;> exact pre)
  have value : u.GPR[gprIndex site.dst] = (memLoad s.external (am.addr (attemptState s i.bits) (site.row.pc + (7 : BitVec 64))) 32).signExtend 64 := by
    cases site <;> exact holds.writes
  rw [addr,loaded] at value
  refine ⟨u,ran,?_,?_,next,value,?_⟩
  · cases site <;> exact holds.rip
  · cases site <;> exact frame
  · intro r other
    apply holds.agrees.agree (.reg r) _ rfl
    cases site <;> change Component.reg r ∉ [Component.reg _,.rip] <;> simp <;> exact other

/-- The first descriptor load gets the child input fd into RDI. -/
theorem input_load_step {s : KernelState} {tid p j} (held : Holds rules tid p (.setup j) s)
    (ref : KernelData.UserExecution s.external tid) (user : s.external.userExecution? tid = some ref)
    (image : VM.CodeInSpace Img.image s.external ref.task.space) (i : StepInputs)
    (ready : ReadyToStepAt i.tsc i.pageFaultPresent s) (pc : s.RIP = 0x40444b) :
    ∃ u, Engine.step P s (.run i) = .next u [] ∧ u.RIP = 0x404452 ∧ u.external = s.external ∧
      ReadyToStepAt i.tsc i.pageFaultPresent u ∧ Holds rules tid p (.setup j) u := by
  have row := arm_source (k := 0) (regs := {base := true}) held ref (congrArg BitVec.toNat pc)
    (by decide +kernel) (by decide +kernel)
  obtain ⟨_,_,_,_,base,_,_,_,_,stage⟩ := row
  obtain ⟨bx,input,output⟩ := base rfl
  obtain ⟨u,ran,rip,same,next,value,keep⟩ := descriptor_load_step .input ref user image i ready pc
    (BitVec.toNat_inj.mp bx) 2 input
  refine ⟨u,ran,rip,same,next,arm_target held ref same (0x404452,0,{rdi := some 2,base := true})
    (by decide +kernel) (congrArg BitVec.toNat rip) ?_⟩
  have rbx : (u.regValue .rbx).toNat = 0x44e040 := (congrArg BitVec.toNat (keep 3 (by decide))).trans bx
  have fd : (u.regValue .rdi).toNat = 2 := congrArg BitVec.toNat value
  simp [ArmRegs.holds,Machine.ThreadContext.capture,Machine.ThreadContext.get]
  exact ⟨⟨rbx,by simpa only [taskBytes,taskByte,same] using input,
    by simpa only [taskBytes,taskByte,same] using output⟩,fd,Fin.ext stage⟩

/-- The second descriptor load puts the output fd in R14 and retains RDI. -/
theorem output_load_step {s : KernelState} {tid p j} (held : Holds rules tid p (.setup j) s)
    (ref : KernelData.UserExecution s.external tid) (user : s.external.userExecution? tid = some ref)
    (image : VM.CodeInSpace Img.image s.external ref.task.space) (i : StepInputs)
    (ready : ReadyToStepAt i.tsc i.pageFaultPresent s) (pc : s.RIP = 0x40445e) :
    ∃ u, Engine.step P s (.run i) = .next u [] ∧ u.RIP = 0x404465 ∧ u.external = s.external ∧
      ReadyToStepAt i.tsc i.pageFaultPresent u ∧ Holds rules tid p (.setup j) u := by
  have row := arm_source (k := 0) (regs := {rdi := some 2,base := true}) held ref (congrArg BitVec.toNat pc)
    (by decide +kernel) (by decide +kernel)
  obtain ⟨_,_,_,_,base,rdi,_,_,_,stage⟩ := row
  obtain ⟨bx,_,output⟩ := base rfl
  obtain ⟨u,ran,rip,same,next,value,keep⟩ := descriptor_load_step .output ref user image i ready pc
    (BitVec.toNat_inj.mp bx) 5 output
  refine ⟨u,ran,rip,same,next,arm_target held ref same (0x404465,0,{rdi := some 2,r14 := true})
    (by decide +kernel) (congrArg BitVec.toNat rip) ?_⟩
  have inp : (u.regValue .rdi).toNat = 2 := (congrArg BitVec.toNat (keep 7 (by decide))).trans (rdi _ rfl)
  have out : (u.regValue .r14).toNat = 5 := congrArg BitVec.toNat value
  simp [ArmRegs.holds,Machine.ThreadContext.capture,Machine.ThreadContext.get]
  exact ⟨inp,out,Fin.ext stage⟩

def reporterFdPcs : List Nat :=
  [0x405db8,0x405dc0,0x405dc8,0x405dcd,0x400160,0x400163,0x400166,0x400169,0x40016e,0x400170]

/-- From the load's fallthrough through the write wrapper and its saved
entry, the reporter carries this incarnation's status fd in RDI. -/
def ReporterFd (s : KernelState) (tid : Tid) (p : AttemptChannels) : Prop :=
  ∀ r, taskResume? s tid = some r →
    r.pc ∈ reporterFdPcs →
    (r.ctx.get .rdi).toNat = p.statusFd

theorem ReporterFd.of_live {s u : KernelState} {tid} {p : AttemptChannels} (ref : KernelData.UserExecution s.external tid)
    (same : u.external = s.external) (fd : (u.regValue .rdi).toNat = p.statusFd) : ReporterFd u tid p := by
  intro r hr _
  cases Option.some.inj ((live_frame ref same).symm.trans hr)
  exact fd

/-- The reporter's tightened source row loads this fork's status descriptor.
The descriptor bound is the one established at birth. -/
theorem reporter_load_step {s : KernelState} {tid p j} (held : Holds rules tid p (.reporter j) s)
    (small : p.statusFd < 8)
    (ref : KernelData.UserExecution s.external tid) (user : s.external.userExecution? tid = some ref)
    (image : VM.CodeInSpace Img.image s.external ref.task.space) (i : StepInputs)
    (ready : ReadyToStepAt i.tsc i.pageFaultPresent s) (pc : s.RIP = 0x405db1) :
    ∃ u, Engine.step P s (.run i) = .next u [] ∧ u.RIP = 0x405db8 ∧ u.external = s.external ∧
      ReadyToStepAt i.tsc i.pageFaultPresent u ∧ (u.regValue .rdi).toNat = p.statusFd ∧
      Holds rules tid p (.reporter j) u ∧ ReporterFd u tid p := by
  obtain ⟨bx,bytes⟩ := held.2.2 _ (resume_live ref) rfl (congrArg BitVec.toNat pc)
  have low : p.statusFd < 2^32 := by omega
  let word := BitVec.ofNat 32 p.statusFd
  have repr : word.toNat = p.statusFd := Nat.mod_eq_of_lt low
  obtain ⟨u,ran,rip,same,next,value,_⟩ := descriptor_load_step .status ref user image i ready pc
    (BitVec.toNat_inj.mp bx) word (by rw [repr]; exact bytes)
  have sign : ∀ k : Fin 8, ((BitVec.ofNat 32 k.val).signExtend 64).toNat = k.val := by decide +kernel
  have fd : (u.regValue .rdi).toNat = p.statusFd := (congrArg BitVec.toNat value).trans (sign ⟨_,small⟩)
  refine ⟨u,ran,rip,same,next,fd,?_,ReporterFd.of_live ref same fd⟩
  have region : ∀ r, taskResume? u tid = some r → InRegion u tid failPcs failWrappers r := by
    intro r hr
    cases Option.some.inj ((live_frame ref same).symm.trans hr)
    exact .inl ⟨rfl,by change u.RIP.toNat ∈ failPcs; rw [rip]; decide +kernel⟩
  have later : ReporterLoad u tid p := by
    intro r hr _ atPc
    cases Option.some.inj ((live_frame ref same).symm.trans hr)
    have address : u.RIP = 0x405db8 := rip
    change u.RIP.toNat = 0x405db1 at atPc
    rw [address] at atPc
    contradiction
  exact ⟨⟨⟨region,later⟩,fun _ => unblocked_frame ref same⟩,
    setup_frame held.2.1 ref same (fun r hr => .inr (.inr (.inr (region r hr)))),later⟩

end ProvableZdr.Gate.Proof.Extra.ChildTrack
