import ProvableZdr.Gate.Proof.Machine.Extra.ChildArm
import ProvableZdr.Gate.Proof.Machine.Extra.ChildPostRun
import ProvableZdr.Gate.Proof.Machine.Extra.ChildReporterRun
import ProvableZdr.Gate.Proof.Machine.Extra.DupChannels

namespace ProvableZdr.Gate.Proof.Extra.ChildTrack
open Spec Spec.Gate LinuxUser LinuxUserProofs X86 X86.Helpers X86.UserProcess X86Proofs

/-- Source-side operands and saved registers needed by the measured child
instructions. Image ownership and CPU readiness are separate inputs from
the selected task's machine state. -/
structure PreExecRunFacts (s : KernelState) (tid : Tid) (p : AttemptChannels) : Prop where
  syscallSetup : ∀ addr ∈ 0x400190 :: childServices.map (fun k => k.wrapper.sys), s.RIP.toNat = addr → VM.SyscallSetup s
  dupNumber : s.RIP = 0x400190 → DupNumber s tid
  serviceNumbers : ServiceNumbers s tid
  reporterFd : ReporterFd s tid p
  reporterReturn : ReporterReturn s tid
  markerArgs : MarkerArgs s tid
  markerByte : MarkerByte s tid
  flagWrite : s.RIP = 0x404444 → Accessible .Memory_Write s.external 0x44e000 1
  dupPush : ∀ k : DupCall, s.RIP = k.pc → (pushAddr s).toNat + 8 ≤ AddressSpace.userAddressLimit ∧
    Accessible .Memory_Write s.external (pushAddr s) 8
  dupFailure : ∀ k : DupCall, s.RIP = k.signPc → (s.regValue .rax).msb = true →
    (s.regValue .rbx).toNat = 0x44e040 ∧ taskBytes s tid 0x451094 (leBytes 4 p.statusFd)
  post : PostBodyGuards s tid p
  reporter : ReporterGuards s tid p

/-- Operands retained in the live or saved context between accepted edges. -/
structure SavedOperands (s : KernelState) (tid : Tid) (p : AttemptChannels) : Prop where
  dupNumber : DupNumber s tid
  serviceNumbers : ServiceNumbers s tid
  reporterFd : ReporterFd s tid p
  reporterReturn : ReporterReturn s tid
  markerArgs : MarkerArgs s tid
  markerByte : MarkerByte s tid

private abbrev BeforeReporter (pc : Nat) : Prop :=
  pc ∉ reporterFdPcs ∧ (∀ w ∈ failWrappers, pc ∉ w.pcs ∧ pc ≠ w.sys + 2) ∧
  pc ∉ ([0x405dc0,0x405dc8,0x405dcd] : List Nat) ∧ pc ∉ ChildService.write.wrapper.pcs

private abbrev BeforeServices (pc : Nat) : Prop :=
  (∀ svc ∈ childServices, pc ≠ svc.wrapper.sys ∧ pc ≠ svc.wrapper.sys + 2) ∧ BeforeReporter pc

private theorem before_reporter {s tid p} (dup : DupNumber s tid) (numbers : ServiceNumbers s tid)
    (early : ∀ r, taskResume? s tid = some r → BeforeReporter r.pc) : SavedOperands s tid p := by
  refine ⟨dup,numbers,?_,?_,?_,?_⟩
  · intro r hr hit
    exact ((early r hr).1 hit).elim
  · intro r hr w hw loc
    have off := (early r hr).2.1 w hw
    rcases loc with hit | ⟨_,hit⟩
    · exact (off.1 hit).elim
    · exact (off.2 hit).elim
  · intro r hr
    obtain ⟨off,write⟩ := (early r hr).2.2
    exact ⟨fun h => (off (by rw [h]; decide)).elim,fun h => (off (by rw [h]; decide)).elim,fun h => (write h).elim⟩
  · intro r hr
    obtain ⟨off,write⟩ := (early r hr).2.2
    exact ⟨fun h => (off h).elim,fun h => (write h).elim⟩

private theorem before_services {s tid p} (dup : DupNumber s tid)
    (early : ∀ r, taskResume? s tid = some r → BeforeServices r.pc) : SavedOperands s tid p := by
  apply before_reporter dup _ (fun r hr => (early r hr).2)
  intro svc r hr loc
  have off := (early r hr).1 svc svc.listed
  rcases loc with ⟨_,a⟩ | ⟨_,a⟩
  · exact (off.1 a).elim
  · exact (off.2 a).elim

private theorem dup_away {s tid} (away : ∀ r, taskResume? s tid = some r → r.pc ≠ 0x400190 ∧ r.pc ≠ 0x400192) :
    DupNumber s tid := by
  intro r hr loc
  rcases loc with ⟨_,ip⟩ | ⟨_,ip⟩
  · exact ((away r hr).1 ip).elim
  · exact ((away r hr).2 ip).elim

/-- PID 1's saved fork return is the child's parked first PC. None of
the syscall or marker operands is live at that birth row. -/
theorem Birth.savedOperands {pre f tid p} (birth : Birth pre f tid p) (atFork : PendingForkAt f.before) :
    SavedOperands f.after tid p := by
  obtain ⟨call,_,nr,child,hit,phase⟩ := birth.2.2.2.1
  obtain ⟨_,found,issued⟩ := pendingSyscall_lookup call
  have ip := (atFork _ _ found issued nr).2.1
  have atPc (r) (hr : taskResume? f.after tid = some r) : r.pc = 0x400216 := by
    simp only [taskResume?,hit,Option.bind_some,Option.bind_eq_bind,phase] at hr
    cases Option.some.inj hr
    exact ip
  have before : BeforeServices 0x400216 := by decide +kernel
  exact before_services (dup_away (fun r hr => by rw [atPc r hr]; decide))
    (fun r hr => by rw [atPc r hr]; exact before)

private theorem region_away_dup (family : WrapperRegion) {s tid r} (reg : InRegion s tid family.body family.wrappers r) :
    r.pc ≠ 0x400190 ∧ r.pc ≠ 0x400192 := by
  have body : ∀ a ∈ family.body, a ≠ 0x400190 ∧ a ≠ 0x400192 := by cases family <;> decide +kernel
  have inside : ∀ w ∈ family.wrappers, (∀ a ∈ w.pcs, a ≠ 0x400190 ∧ a ≠ 0x400192) ∧
      w.sys + 2 ≠ 0x400190 ∧ w.sys + 2 ≠ 0x400192 := by cases family <;> decide +kernel
  rcases reg with ⟨_,mem⟩ | ⟨w,hw,_,_,_,⟨_,mem⟩ | ⟨_,ip,_⟩⟩
  · exact body _ mem
  · exact (inside w hw).1 _ mem
  · exact ip ▸ (inside w hw).2

private theorem post_stage_dup {s tid p} (held : Holds rules tid p (.setup 3) s) : DupNumber s tid := by
  intro r hr loc
  rcases held.1.1 r hr with ⟨live,row,mem,eq,g⟩ | ⟨pending,k,lt,_,g⟩ | ⟨_,reg⟩
  · rcases loc with ⟨_,ip⟩ | ⟨bad,_⟩
    · have table : ∀ x ∈ armRows, x.1 = 0x400190 → x.2.1 < 3 ∧ x.2.2.result = false := by decide +kernel
      obtain ⟨small,stage⟩ := table _ mem (eq.trans ip)
      have idx := g.2.2.2.2.2.2.2.2.2
      simp only [stage,Bool.false_eq_true,ite_false] at idx
      change 3 = row.2.1 at idx
      omega
    · simp [live] at bad
  · have idx : 3 = k := g.2.2.2.2.2.2.2.2.2
    omega
  · rcases loc with ⟨_,ip⟩ | ⟨_,ip⟩
    · exact ((region_away_dup .post reg).1 ip).elim
    · exact ((region_away_dup .post reg).2 ip).elim

inductive PreExecPhase : Phase → Prop
  | setup (j : Fin 4) : PreExecPhase (.setup j)
  | reporter (j : Fin 4) : PreExecPhase (.reporter j)

theorem wrapper_service (family : WrapperRegion) {w : Wrapper} (mem : w ∈ family.wrappers) :
    ∃ svc : ChildService, svc.region = family ∧ svc.wrapper = w := by
  cases family with
  | post =>
    simp only [WrapperRegion.wrappers,postWrappers,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl
    · exact ⟨.gid,rfl,rfl⟩
    · exact ⟨.uid,rfl,rfl⟩
    · exact ⟨.limit,rfl,rfl⟩
    · exact ⟨.exec,rfl,rfl⟩
  | reporter =>
    simp only [WrapperRegion.wrappers,failWrappers,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl | rfl
    · exact ⟨.write,rfl,rfl⟩
    · exact ⟨.exitGroup,rfl,rfl⟩
    · exact ⟨.pause,rfl,rfl⟩

/-- The complete reporter arm, including pending write formation. Every
accepted selected instruction preserves the arguments and the marker byte
until the reporter leaves the corresponding part of the table. -/
theorem reporter_run {s : KernelState} {tid p j} (held : Holds rules tid p (.reporter j) s)
    (ref : KernelData.UserExecution s.external tid) (user : s.external.userExecution? tid = some ref)
    (image : VM.CodeInSpace Img.image s.external ref.task.space) (i : StepInputs)
    (ready : ReadyToStepAt i.tsc i.pageFaultPresent s) (facts : PreExecRunFacts s tid p) (small : p.statusFd < 8) :
    ∃ u, Engine.step P s (.run i) = .next u [] ∧ Holds rules tid p (.reporter j) u ∧
      ServiceNumbers u tid ∧ ReporterFd u tid p ∧ ReporterReturn u tid ∧ MarkerArgs u tid ∧ MarkerByte u tid := by
  rcases held.1.1.1 _ (resume_live ref) with ⟨_,body⟩ | ⟨w,mem,_,_,_,⟨_,atPc⟩ | ⟨bad,_⟩⟩
  · obtain ⟨u,run,_,target,observations⟩ := reporter_body_run held facts.reporterFd facts.markerArgs facts.markerByte small
      ref user image i ready body facts.reporter
    exact ⟨u,run,target,observations⟩
  · obtain ⟨svc,side,rfl⟩ := wrapper_service .reporter mem
    have old : Holds rules tid p (svc.region.phase j) s := by rw [side]; exact held
    have setup := facts.syscallSetup _ (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨svc,svc.listed,rfl⟩))
    obtain ⟨u,run,_,target,nr,fd,caller,_⟩ := service_run svc old facts.serviceNumbers facts.reporterFd facts.reporterReturn
      ref user image i ready atPc setup
    obtain ⟨v,same,args⟩ := marker_args_service svc old facts.serviceNumbers facts.reporterFd facts.reporterReturn
      facts.markerArgs ref user image i ready atPc setup
    cases (Step.Result.next.inj (run.symm.trans same)).1
    obtain ⟨v,same,byte⟩ := marker_byte_service svc old facts.serviceNumbers facts.reporterFd facts.reporterReturn
      facts.markerByte ref user image i ready atPc setup
    cases (Step.Result.next.inj (run.symm.trans same)).1
    rw [side] at target
    exact ⟨u,run,target,nr,fd,caller,args,byte⟩
  · cases bad

/-- Run an executing child from any of the 185 measured pre-exec PCs.
All target rows and phase transitions follow from the actual instruction.
A pending task enters through the kernel reply/resume proof instead. -/
theorem preexec_run {s : KernelState} {tid p ph} (phase : PreExecPhase ph) (held : Holds rules tid p ph s)
    (ref : KernelData.UserExecution s.external tid) (user : s.external.userExecution? tid = some ref)
    (image : VM.CodeInSpace Img.image s.external ref.task.space) (i : StepInputs)
    (ready : ReadyToStepAt i.tsc i.pageFaultPresent s) (facts : PreExecRunFacts s tid p) (small : p.statusFd < 8) :
    ∃ u ph', Engine.step P s (.run i) = .next u [] ∧ Changes tid ph ⟨s,.run i,u,[]⟩ ph' ∧ Holds rules tid p ph' u ∧ SavedOperands u tid p := by
  have wrapper {w : Wrapper} (old : Holds rules tid p (.setup 3) s)
      (mem : w ∈ postWrappers) (atPc : s.RIP.toNat ∈ w.pcs) :
      ∃ u ph', Engine.step P s (.run i) = .next u [] ∧ Changes tid (.setup 3) ⟨s,.run i,u,[]⟩ ph' ∧
        Holds rules tid p ph' u ∧ SavedOperands u tid p := by
    obtain ⟨svc,side,rfl⟩ := wrapper_service .post mem
    have h : Holds rules tid p (svc.region.phase (3 : Fin 4)) s := by rw [side]; exact old
    have setup := facts.syscallSetup _ (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨svc,svc.listed,rfl⟩))
    obtain ⟨u,run,change,target,nr,fd,caller,_⟩ := service_run svc h facts.serviceNumbers facts.reporterFd facts.reporterReturn
      ref user image i ready atPc setup
    obtain ⟨v,ran,args⟩ := marker_args_service svc h facts.serviceNumbers facts.reporterFd facts.reporterReturn
      facts.markerArgs ref user image i ready atPc setup
    cases (Step.Result.next.inj (run.symm.trans ran)).1
    obtain ⟨v,ran,byte⟩ := marker_byte_service svc h facts.serviceNumbers facts.reporterFd facts.reporterReturn
      facts.markerByte ref user image i ready atPc setup
    cases (Step.Result.next.inj (run.symm.trans ran)).1
    rw [side] at change target
    exact ⟨u,_,run,change,target,post_stage_dup target,nr,fd,caller,args,byte⟩
  cases phase with
  | setup j =>
    rcases held.1.1 _ (resume_live ref) with ⟨_,row,member,hit,_⟩ | ⟨bad,_⟩ | ⟨stage,region⟩
    · obtain ⟨u,ph,run,change,target,nr,whereTo⟩ := fork_dup_run_position held ref user image i ready (fun pc =>
        ⟨facts.syscallSetup _ List.mem_cons_self (congrArg BitVec.toNat pc),facts.dupNumber pc⟩)
        facts.flagWrite facts.dupPush facts.dupFailure ⟨row,member,hit⟩
      have off : ∀ a ∈ forkDestinations, BeforeServices a := by decide +kernel
      exact ⟨u,ph,run,change,target,before_services nr (fun r hr => off _ (whereTo r hr))⟩
    · cases bad
    · have eq : j = 3 := Fin.ext stage
      subst j
      rcases region with ⟨_,body⟩ | ⟨w,mem,_,_,_,⟨_,atPc⟩ | ⟨bad,_⟩⟩
      · obtain ⟨u,ph,run,_,change,target,_,whereTo⟩ := post_body_run_position held ref user image i ready body facts.post
        have off : ∀ a ∈ postDestinations, BeforeServices a ∧ a ≠ 0x400190 ∧ a ≠ 0x400192 := by decide +kernel
        exact ⟨u,ph,run,change,target,before_services (dup_away (fun r hr => (off _ (whereTo r hr)).2))
          (fun r hr => (off _ (whereTo r hr)).1)⟩
      · exact wrapper held mem atPc
      · cases bad
  | reporter j =>
    obtain ⟨u,run,target,nr,fd,caller,args,byte⟩ := reporter_run held ref user image i ready facts small
    have dup := dup_away (fun r hr => region_away_dup .reporter (target.1.1.1 r hr))
    exact ⟨u,.reporter j,run,rfl,target,dup,nr,fd,caller,args,byte⟩

end ProvableZdr.Gate.Proof.Extra.ChildTrack
