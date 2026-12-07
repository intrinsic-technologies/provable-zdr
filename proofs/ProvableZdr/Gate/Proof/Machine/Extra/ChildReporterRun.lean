import ProvableZdr.Gate.Proof.Machine.Extra.ChildMarkerByte
import ProvableZdr.Gate.Proof.Machine.Extra.ChildReporterJump

namespace ProvableZdr.Gate.Proof.Extra.ChildTrack
open Spec Spec.Gate LinuxUser LinuxUserProofs X86 X86.Helpers X86.UserProcess X86Proofs

theorem reporter_body_coverage : ∀ a ∈ failPcs, (reporterReg? a).isSome = true ∨
    a = 0x405db1 ∨ a = 0x405db8 ∨ (reporterCall? (BitVec.ofNat 64 a)).isSome = true ∨
    (reporterJump? (BitVec.ofNat 64 a)).isSome = true := by decide +kernel

structure ReporterGuards (s : KernelState) (tid : Tid) (p : AttemptChannels) : Prop where
  status : s.RIP.toNat ∈ statusLoadPredecessors → (s.regValue .rbx).toNat = 0x44e040 ∧
    taskBytes s tid 0x451094 (leBytes 4 p.statusFd)
  store : s.RIP.toNat = 0x405db8 → (s.regValue .rsp + (0x1e0 : BitVec 64)).toNat + 1 ≤ AddressSpace.userAddressLimit ∧
    Accessible .Memory_Write s.external (s.regValue .rsp + 0x1e0) 1
  push : (reporterCall? s.RIP).isSome = true → (pushAddr s).toNat + 8 ≤ AddressSpace.userAddressLimit ∧
    Accessible .Memory_Write s.external (pushAddr s) 8

theorem table_body_saved {u : KernelState} {tid} (family : WrapperRegion)
    (saved : taskResume? u tid = some (live u)) (member : u.RIP.toNat ∈ family.body) :
    ServiceNumbers u tid ∧ ReporterReturn u tid := by
  constructor
  · intro svc r hr sys
    cases Option.some.inj (saved.symm.trans hr)
    rcases sys with ⟨_,atPc⟩ | ⟨bad,_⟩
    · have outside : ∀ a ∈ family.body, a ≠ svc.wrapper.sys := by cases family <;> cases svc <;> decide +kernel
      exact (outside _ member atPc).elim
    · cases bad
  · intro r hr w wm wrapped
    cases Option.some.inj (saved.symm.trans hr)
    rcases wrapped with atPc | ⟨bad,_⟩
    · have outside : ∀ a ∈ family.body, ∀ w ∈ failWrappers, a ∉ w.pcs := by cases family <;> decide +kernel
      exact (outside _ member w wm atPc).elim
    · cases bad

private theorem call_not_sys {addr} {site : ReporterCall addr} (found : reporterCall? addr = some site) :
    ∀ k ∈ childServices, site.entry.toNat ≠ k.wrapper.sys := by
  unfold reporterCall? at found
  split at found <;> cases found <;> decide +kernel

private theorem jump_not_args {addr} {site : ReporterJump addr} (found : reporterJump? addr = some site) :
    ∀ b : Bool, let next := (if b then site.form.target addr else addr + BitVec.ofNat 64 site.form.length).toNat
    next ∉ ([0x405dc0,0x405dc8,0x405dcd] : List Nat) ∧ next ∉ ChildService.write.wrapper.pcs := by
  unfold reporterJump? at found
  split at found <;> cases found <;> decide +kernel

/-- All 26 reporter body instructions, starting from the actual child
registers and memory. The write wrapper receives the stored byte together
with its buffer address, length, status fd and matching caller. -/
theorem reporter_body_run {s : KernelState} {tid p j} (held : Holds rules tid p (.reporter j) s)
    (fd : ReporterFd s tid p) (args : MarkerArgs s tid) (byte : MarkerByte s tid) (small : p.statusFd < 8)
    (ref : KernelData.UserExecution s.external tid) (user : s.external.userExecution? tid = some ref)
    (image : VM.CodeInSpace Img.image s.external ref.task.space) (i : StepInputs)
    (ready : ReadyToStepAt i.tsc i.pageFaultPresent s) (body : s.RIP.toNat ∈ failPcs)
    (guards : ReporterGuards s tid p) :
    ∃ u, Engine.step P s (.run i) = .next u [] ∧ ReadyToStepAt i.tsc i.pageFaultPresent u ∧
      Holds rules tid p (.reporter j) u ∧ ServiceNumbers u tid ∧ ReporterFd u tid p ∧ ReporterReturn u tid ∧ MarkerArgs u tid ∧ MarkerByte u tid := by
  have cover := reporter_body_coverage _ body
  have repr : BitVec.ofNat 64 s.RIP.toNat = s.RIP := BitVec.toNat_inj.mp (Nat.mod_eq_of_lt s.RIP.isLt)
  rw [repr] at cover
  rcases cover with ordinary | load | store | call | jump
  · obtain ⟨site,found⟩ := Option.isSome_iff_exists.mp ordinary
    obtain ⟨u,run,next,rip,same,eff,target,status⟩ := reporter_reg_step site held fd ref user image i ready rfl
      (fun pc => guards.status (by rw [pc]; decide +kernel))
    have member : u.RIP.toNat ∈ failPcs := by rw [rip]; exact site.member
    obtain ⟨nr,caller⟩ := table_body_saved .reporter (live_frame ref same) member
    exact ⟨u,run,next,target,nr,status,caller,marker_args_at_reg found ref rfl args same rip i eff,
      marker_byte_at_reg site byte ref rfl rip same i eff⟩
  · obtain ⟨u,run,rip,same,next,_,target,status⟩ := reporter_load_step held small ref user image i ready (BitVec.toNat_inj.mp load)
    obtain ⟨nr,caller⟩ := table_body_saved .reporter (live_frame ref same) (by change u.RIP.toNat ∈ failPcs; rw [rip]; decide +kernel)
    exact ⟨u,run,next,target,nr,status,caller,MarkerArgs.away ref same (by rw [rip]; decide +kernel),
      MarkerByte.away ref same (by rw [rip]; decide +kernel)⟩
  · obtain ⟨low,write⟩ := guards.store store
    obtain ⟨u,run,next,rip,sp,word,eff,mem,target,status⟩ := reporter_store_step held fd ref user image i ready (BitVec.toNat_inj.mp store) low write
    have frame := mem.trans (CallSetup.applyWrites_byteStores _ _)
    obtain ⟨nr,caller⟩ := table_body_saved .reporter (live_frame ref frame) (by change u.RIP.toNat ∈ failPcs; rw [rip]; decide +kernel)
    have bp : u.regValue .rbp = s.regValue .rbp := eff.agrees.agree (.reg 5)
      (by change Component.reg 5 ∉ [Component.mem _ _,.rip]; simp) rfl
    exact ⟨u,run,next,target,nr,status,caller,MarkerArgs.away ref frame (by rw [rip]; decide +kernel),
      marker_byte_at_store ref frame rip sp bp word⟩
  · obtain ⟨site,found⟩ := Option.isSome_iff_exists.mp call
    obtain ⟨low,write⟩ := guards.push call
    obtain ⟨u,run,rip,next,target,status⟩ := reporter_call_step site held fd ref user image i ready rfl low write
    obtain ⟨v,also,caller⟩ := reporter_return_at_call found ref user image i ready rfl low write
    cases (Step.Result.next.inj (run.symm.trans also)).1
    obtain ⟨v,also,argv⟩ := marker_args_at_call found args ref user image i ready rfl low write
    cases (Step.Result.next.inj (run.symm.trans also)).1
    obtain ⟨v,also,marker⟩ := marker_byte_at_call found byte args ref user image i ready rfl low write
    cases (Step.Result.next.inj (run.symm.trans also)).1
    obtain ⟨v,also,_,_,mem,_,_,_⟩ := region_call_step site.toRegionCall ref user image i ready rfl low write
    cases (Step.Result.next.inj (run.symm.trans also)).1
    obtain ⟨_,back⟩ := memStore_kernel_eq s.external (pushAddr s) (BitVec.add s.RIP 5)
    refine ⟨u,run,next,target,?_,status,caller,argv,marker⟩
    intro svc r hr sys
    cases Option.some.inj ((live_frame ref (mem.trans back)).symm.trans hr)
    rcases sys with ⟨_,atPc⟩ | ⟨bad,_⟩
    · exact (call_not_sys found _ svc.listed ((congrArg BitVec.toNat rip).symm.trans atPc)).elim
    · cases bad
  · obtain ⟨site,found⟩ := Option.isSome_iff_exists.mp jump
    obtain ⟨u,run,next,same,rip,member,target,status⟩ := reporter_jump_step site held ref user image i ready rfl guards.status
    obtain ⟨nr,caller⟩ := table_body_saved .reporter (live_frame ref same) member
    have dest := jump_not_args found (jumpTaken s site.form)
    rw [← rip] at dest
    have short : u.RIP.toNat ≠ 0x405dc8 ∧ u.RIP.toNat ≠ 0x405dcd := by
      simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at dest
      exact dest.1.2
    exact ⟨u,run,next,target,nr,status,caller,MarkerArgs.away ref same ⟨short.1,short.2,dest.2⟩,MarkerByte.away ref same dest⟩

end ProvableZdr.Gate.Proof.Extra.ChildTrack
