import ProvableZdr.Gate.Proof.Machine.Extra.ChildCheck

namespace ProvableZdr.Gate.Proof.Extra.ChildTrack
open Spec Spec.Gate LinuxUser LinuxUserProofs X86 X86.Helpers X86.UserProcess X86Proofs Census

noncomputable def DupCall.testResult : DupCall → FastEffectSite
  | .input => F4011a0P13.row40446c | .stdout => F4011a0P13.row40448f | .stderr => F4011a0P13.row4044b2

def DupCall.signPc : DupCall → BitVec 64
  | .input => 0x40446f | .stdout => 0x404492 | .stderr => 0x4044b5

/-- TEST RAX,RAX carries the saved dup2 result into SF. R14 and the
descriptor stage are preserved for either signed outcome. -/
theorem dup_result_test (k : DupCall) {s : KernelState} {tid p j} (held : Holds rules tid p (.setup j) s)
    (ref : KernelData.UserExecution s.external tid) (user : s.external.userExecution? tid = some ref)
    (image : VM.CodeInSpace Img.image s.external ref.task.space) (i : StepInputs)
    (ready : ReadyToStepAt i.tsc i.pageFaultPresent s) (pc : s.RIP = k.testResult.pc) :
    ∃ u, Engine.step P s (.run i) = .next u [] ∧ u.RIP = k.signPc ∧ u.external = s.external ∧
      ReadyToStepAt i.tsc i.pageFaultPresent u ∧ Holds rules tid p (.setup j) u := by
  have row := arm_source (k := k.k) (regs := {r14 := true,result := true}) held ref (congrArg BitVec.toNat pc)
    (by cases k <;> decide +kernel) (by cases k <;> decide +kernel)
  obtain ⟨u,ran,next,holds,frame⟩ := census_run k.testResult ref user image i ready pc (by cases k <;> exact pc)
  have rip : u.RIP = k.signPc := by cases k <;> exact holds.rip
  have same : u.external = s.external := by cases k <;> exact frame
  have keep (r : BitVec 5) : u.GPR[gprIndex r] = s.GPR[gprIndex r] := by
    apply holds.agrees.agree (.reg r) _ rfl
    cases k <;> change Component.reg r ∉ [.flags,.rip] <;> simp
  have raw : u.RFLAGS.getLsbD 7 = (s.regValue .rax &&& s.regValue .rax).msb := by
    cases k <;> exact holds.flags.2.2.2.2.1
  have rax : u.regValue .rax = s.regValue .rax := keep 0
  have out : (u.regValue .r14).toNat = 5 := (congrArg BitVec.toNat (keep 14)).trans (row.2.2.2.2.2.2.2.1 rfl)
  refine ⟨u,ran,rip,same,next,arm_target held ref same (k.signPc.toNat,k.k,{r14 := true,sfRax := true,result := true})
    (by cases k <;> decide +kernel) (congrArg BitVec.toNat rip) ?_⟩
  obtain ⟨_,_,_,_,_,_,_,_,_,stage⟩ := row
  have sf : u.RFLAGS.getLsbD 7 = (u.regValue .rax).msb := by simpa only [rax,BitVec.and_self] using raw
  exact ⟨nofun,fun _ => nofun,fun _ => nofun,fun _ => sf,nofun,fun _ => nofun,fun _ => nofun,
    fun _ => out,fun _ => nofun,by change ((u.regValue .rax).msb = false → _) ∧ ((u.regValue .rax).msb = true → _); rw [rax]; exact stage⟩

/-- A negative dup2 return enters the reporter with its fork's saved
status word. A success advances to the next stage, or to post-dup code
after the third return. -/
theorem dup_result_jump (k : DupCall) {s : KernelState} {tid p j} (held : Holds rules tid p (.setup j) s)
    (ref : KernelData.UserExecution s.external tid) (user : s.external.userExecution? tid = some ref)
    (image : VM.CodeInSpace Img.image s.external ref.task.space) (i : StepInputs)
    (ready : ReadyToStepAt i.tsc i.pageFaultPresent s) (pc : s.RIP = k.signPc)
    (status : (s.regValue .rax).msb = true → (s.regValue .rbx).toNat = 0x44e040 ∧
      taskBytes s tid 0x451094 (leBytes 4 p.statusFd)) :
    ∃ u, Engine.step P s (.run i) = .next u [] ∧ u.external = s.external ∧ ReadyToStepAt i.tsc i.pageFaultPresent u ∧
      u.RIP = (if (s.regValue .rax).msb then 0x405db1 else k.signPc + (6 : BitVec 64)) ∧
      Holds rules tid p (if (s.regValue .rax).msb then .reporter j else .setup j) u := by
  have row := arm_source (k := k.k) (regs := {r14 := true,sfRax := true,result := true}) held ref (congrArg BitVec.toNat pc)
    (by cases k <;> decide +kernel) (by cases k <;> decide +kernel)
  obtain ⟨_,_,_,sf,_,_,_,out,_,stage⟩ := row
  let disp := ((0x405db1 : BitVec 64) - (k.signPc + (6 : BitVec 64))).setWidth 32
  have code : ∀ x ∈ codeRange k.signPc (0x0f :: jccOpcode32 8 :: immBytes 32 disp), x ∈ Img.code := by
    apply Lift.codeRange_sub_section (sections := Img.sections) (s := Img.textSection) (by simp [Img.sections]) (k.signPc.toNat - 0x400000) 6
    all_goals cases k <;> decide +kernel
  obtain ⟨u,ran,rip,same,next,keep⟩ := branch_to_reporter ref user image i ready k.signPc 8 disp pc
    (by cases k <;> decide +kernel) code (by cases k <;> decide +kernel)
  have flags : (StatusFlags.ofRFLAGS s.RFLAGS).SF = (s.regValue .rax).msb := sf rfl
  rw [condHolds_8,flags] at rip
  refine ⟨u,ran,same,next,rip,?_⟩
  cases sign : (s.regValue .rax).msb with
  | true =>
    have ip : u.RIP = 0x405db1 := by simpa only [sign,ite_true] using rip
    obtain ⟨bx,word⟩ := status sign
    have src : (u.regValue .rbx).toNat = 0x44e040 := (congrArg BitVec.toNat (keep 3)).trans bx
    have region : ∀ r, taskResume? u tid = some r → InRegion u tid failPcs failWrappers r := by
      intro r hr
      cases Option.some.inj ((live_frame ref same).symm.trans hr)
      exact .inl ⟨rfl,by change u.RIP.toNat ∈ failPcs; rw [ip]; decide +kernel⟩
    have load : ReporterLoad u tid p := by
      intro r hr _ _
      cases Option.some.inj ((live_frame ref same).symm.trans hr)
      exact ⟨src,by simpa only [taskBytes,taskByte,same] using word⟩
    exact ⟨⟨⟨region,load⟩,fun _ => unblocked_frame ref same⟩,setup_frame held.2 ref same
      (fun r hr => .inr (.inr (.inr (region r hr)))),load⟩
  | false =>
    have ip : u.RIP = k.signPc + (6 : BitVec 64) := by simpa only [sign,Bool.false_eq_true,ite_false] using rip
    have advance : j.val = k.k + 1 := stage.1 sign
    have r14 : (u.regValue .r14).toNat = 5 := (congrArg BitVec.toNat (keep 14)).trans (out rfl)
    by_cases finalCall : k = .stderr
    · subst k
      have region : ∀ r, taskResume? u tid = some r → InRegion u tid postPcs postWrappers r := by
        intro r hr
        cases Option.some.inj ((live_frame ref same).symm.trans hr)
        exact .inl ⟨rfl,by change u.RIP.toNat ∈ postPcs; rw [ip]; decide +kernel⟩
      have pos : Position u tid p (.setup j) := fun r hr => .inr (.inr ⟨advance,region r hr⟩)
      exact ⟨⟨pos,fun _ => unblocked_frame ref same⟩,setup_frame held.2 ref same
        (fun r hr => .inr (.inr (.inl ⟨advance,region r hr⟩)))⟩
    · refine arm_target held ref same ((k.signPc + (6 : BitVec 64)).toNat,k.k+1,{r14 := true})
        (by cases k <;> first | contradiction | decide +kernel) (congrArg BitVec.toNat ip) ?_
      exact ⟨nofun,fun _ => nofun,fun _ => nofun,nofun,nofun,fun _ => nofun,fun _ => nofun,
        fun _ => r14,fun _ => nofun,advance⟩

end ProvableZdr.Gate.Proof.Extra.ChildTrack
