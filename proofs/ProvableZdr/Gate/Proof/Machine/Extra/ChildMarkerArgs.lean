import ProvableZdr.Gate.Proof.Machine.Extra.ChildReporterBody
import ProvableZdr.Gate.Proof.Machine.Extra.ChildServiceRun

namespace ProvableZdr.Gate.Proof.Extra.ChildTrack
open Spec Spec.Gate LinuxUser LinuxUserProofs X86 X86.Helpers X86.UserProcess X86Proofs Census

/-- Before CALL, the byte is at RSP+0x1e0. The CALL pushes eight bytes,
so the same buffer in the write wrapper is at saved RSP+0x1e8. -/
def MarkerArgs (s : KernelState) (tid : Tid) : Prop :=
  ∀ r, taskResume? s tid = some r →
    (r.pc = 0x405dc8 → r.ctx.get .rsi = r.ctx.get .rsp + 0x1e0) ∧
    (r.pc = 0x405dcd → r.ctx.get .rsi = r.ctx.get .rsp + 0x1e0 ∧ r.ctx.get .rdx = 1) ∧
    (r.pc ∈ ChildService.write.wrapper.pcs → r.ctx.get .rsi = r.ctx.get .rsp + 0x1e8 ∧ r.ctx.get .rdx = 1)

theorem MarkerArgs.of_saved {s u tid} (old : MarkerArgs s tid) (same : taskResume? u tid = taskResume? s tid) :
    MarkerArgs u tid := by simpa only [MarkerArgs,same] using old

theorem MarkerArgs.away {s u : KernelState} {tid backing} (ref : KernelData.UserExecution s.external tid)
    (frame : u.external = {s.external with backing := backing})
    (away : u.RIP.toNat ≠ 0x405dc8 ∧ u.RIP.toNat ≠ 0x405dcd ∧ u.RIP.toNat ∉ ChildService.write.wrapper.pcs) :
    MarkerArgs u tid := by
  intro r hr
  cases Option.some.inj ((live_frame ref frame).symm.trans hr)
  exact ⟨fun bad => (away.1 bad).elim,fun bad => (away.2.1 bad).elim,fun bad => (away.2.2 bad).elim⟩

set_option maxRecDepth 4096 in
/-- Derive the user buffer and count from the actual LEA and MOV EDX,1.
Register-only instructions cannot change the physical stack. -/
theorem marker_args_at_reg {s u : KernelState} {tid addr} {site : ReporterReg addr}
    (found : reporterReg? addr = some site) (ref : KernelData.UserExecution s.external tid)
    (pc : s.RIP.toNat = addr) (old : MarkerArgs s tid) (same : u.external = s.external) (rip : u.RIP = site.next)
    (i : StepInputs) (eff : (site.row.effect (attemptState s i.bits)).Holds s u) : MarkerArgs u tid := by
  have none : ∀ a ∈ failPcs, a ∉ ChildService.write.wrapper.pcs := by decide +kernel
  intro r hr
  cases Option.some.inj ((live_frame ref same).symm.trans hr)
  refine ⟨?_,?_,fun atWrap => none _ site.member ((congrArg BitVec.toNat rip) ▸ atWrap) |>.elim⟩
  · intro dest
    have src := site.leaSource ((congrArg BitVec.toNat rip).symm.trans dest)
    subst src
    cases Option.some.inj found
    have buf : u.regValue .rsi = s.regValue .rsp + (0x1e0 : BitVec 64) := eff.writes
    have sp : u.regValue .rsp = s.regValue .rsp := eff.agrees.agree (.reg 4) (by change Component.reg 4 ∉ [.reg 6,.rip]; decide) rfl
    change u.regValue .rsi = u.regValue .rsp + _
    rwa [sp]
  · intro dest
    have src := site.widthSource ((congrArg BitVec.toNat rip).symm.trans dest)
    subst src
    cases Option.some.inj found
    have lead := (old _ (resume_live ref)).1 pc
    have buf : u.regValue .rsi = s.regValue .rsi := eff.agrees.agree (.reg 6) (by change Component.reg 6 ∉ [.reg 2,.rip]; decide) rfl
    have sp : u.regValue .rsp = s.regValue .rsp := eff.agrees.agree (.reg 4) (by change Component.reg 4 ∉ [.reg 2,.rip]; decide) rfl
    have one : u.regValue .rdx = 1 := eff.writes
    refine ⟨?_,one⟩
    change u.regValue .rsi = u.regValue .rsp + _
    rw [sp,buf]
    exact lead

/-- The write CALL preserves the absolute buffer address across the stack
push. The exit-group and pause calls enter disjoint wrappers. -/
theorem marker_args_at_call {s : KernelState} {tid addr} {site : ReporterCall addr}
    (found : reporterCall? addr = some site) (old : MarkerArgs s tid) (ref : KernelData.UserExecution s.external tid)
    (user : s.external.userExecution? tid = some ref) (image : VM.CodeInSpace Img.image s.external ref.task.space)
    (i : StepInputs) (ready : ReadyToStepAt i.tsc i.pageFaultPresent s) (pc : s.RIP = addr)
    (low : (pushAddr s).toNat + 8 ≤ AddressSpace.userAddressLimit)
    (writable : Accessible .Memory_Write s.external (pushAddr s) 8) :
    ∃ u, Engine.step P s (.run i) = .next u [] ∧ MarkerArgs u tid := by
  obtain ⟨u,run,hit,sp,mem,next,_,keep⟩ := child_call_rel32 ref user image i ready pc site.text site.allowed
    (site.target ▸ site.low) low writable
  obtain ⟨_,back⟩ := memStore_kernel_eq s.external (pushAddr s) (addr + (5 : BitVec 64))
  have rip := hit.trans site.target
  have targets : site.entry.toNat ≠ 0x405dc8 ∧ site.entry.toNat ≠ 0x405dcd ∧
      (site.entry.toNat ∈ ChildService.write.wrapper.pcs → addr = 0x405dcd) := by
    unfold reporterCall? at found
    split at found <;> cases found <;> decide +kernel
  refine ⟨u,run,?_⟩
  intro r hr
  cases Option.some.inj ((live_frame ref (mem.trans back)).symm.trans hr)
  refine ⟨fun bad => (targets.1 ((congrArg BitVec.toNat rip).symm.trans bad)).elim,
    fun bad => (targets.2.1 ((congrArg BitVec.toNat rip).symm.trans bad)).elim,?_⟩
  intro inside
  have write := targets.2.2 (by change u.RIP.toNat ∈ _ at inside; rwa [rip] at inside)
  obtain ⟨buf,one⟩ := (old _ (resume_live ref)).2.1 (congrArg BitVec.toNat (pc.trans write))
  have pushed : (stackPtr s - 8) + (0x1e8 : BitVec 64) = stackPtr s + 0x1e0 := by
    rw [BitVec.sub_eq_add_neg,BitVec.add_assoc]; rfl
  change u.regValue .rsi = stackPtr u + _ ∧ u.regValue .rdx = 1
  exact ⟨(keep 6 (by decide)).trans (buf.trans (by rw [sp]; exact pushed.symm)),(keep 2 (by decide)).trans one⟩

private theorem marker_args_in_wrapper {s u : KernelState} {tid r} (svc : ChildService)
    (old : MarkerArgs s tid) (ref : KernelData.UserExecution s.external tid) (source : s.RIP.toNat ∈ svc.wrapper.pcs)
    (saved : taskResume? u tid = some r) (dest : r.pc ∈ svc.wrapper.pcs)
    (sp : r.ctx.get .rsp = s.regValue .rsp)
    (args : svc = .write → r.ctx.get .rsi = s.regValue .rsi ∧ r.ctx.get .rdx = s.regValue .rdx) : MarkerArgs u tid := by
  have places : ∀ k ∈ childServices, ∀ a ∈ k.wrapper.pcs, a ≠ 0x405dc8 ∧ a ≠ 0x405dcd ∧
      (a ∈ ChildService.write.wrapper.pcs → k = .write) := by decide +kernel
  obtain ⟨a,b,unique⟩ := places svc svc.listed _ dest
  intro x hx
  cases Option.some.inj (saved.symm.trans hx)
  refine ⟨fun bad => (a bad).elim,fun bad => (b bad).elim,?_⟩
  intro inWrite
  obtain rfl := unique inWrite
  obtain ⟨buf,one⟩ := (old _ (resume_live ref)).2.2 source
  obtain ⟨si,dx⟩ := args rfl
  rw [si,dx,sp]
  exact ⟨buf,one⟩

/-- The status buffer and count persist through all seven wrappers. A write
entry keeps them in the pending context, including while its owner is parked. -/
theorem marker_args_service {s : KernelState} {tid p j} (svc : ChildService)
    (held : Holds rules tid p (svc.region.phase j) s) (numbers : ServiceNumbers s tid)
    (fd : ReporterFd s tid p) (caller : ReporterReturn s tid) (old : MarkerArgs s tid)
    (ref : KernelData.UserExecution s.external tid) (user : s.external.userExecution? tid = some ref)
    (image : VM.CodeInSpace Img.image s.external ref.task.space) (i : StepInputs)
    (ready : ReadyToStepAt i.tsc i.pageFaultPresent s) (inside : s.RIP.toNat ∈ svc.wrapper.pcs)
    (setup : s.RIP.toNat = svc.wrapper.sys → VM.SyscallSetup s) :
    ∃ u, Engine.step P s (.run i) = .next u [] ∧ MarkerArgs u tid := by
  rcases wrapper_line_coverage svc svc.listed _ inside with issue | ret | ordinary
  · obtain ⟨run,_,_,_,_,_,regs⟩ := service_issue svc held numbers fd caller ref image i ready (setup issue) issue
    let u := Syscall.pending s tid ref.task i.bits
    let entry := Syscall.entryOf (attemptState s i.bits)
    let updated := {ref.task with phase := Task.Phase.syscall entry}
    have installed : u.external.task? tid = some updated := by
      simp [u,updated,entry,Syscall.pending,Syscall.entryOf,task?_setTask]
    have saved : taskResume? u tid = some ⟨true,entry.returnPoint.rip.toNat,entry.context⟩ := by
      simp [taskResume?,installed,updated]
    have ip : entry.returnPoint.rip.toNat ∈ svc.wrapper.pcs := by
      unfold entry
      rw [Syscall.entryOf_returnPoint]
      change (BitVec.add s.RIP 2).toNat ∈ _
      have exactAddr : (BitVec.ofNat 64 svc.wrapper.sys).toNat = svc.wrapper.sys := by cases svc <;> rfl
      rw [BitVec.toNat_inj.mp (issue.trans exactAddr.symm)]
      cases svc <;> decide +kernel
    exact ⟨u,run,marker_args_in_wrapper svc old ref inside saved ip (regs .rsp (by decide) (by decide))
      (fun _ => ⟨regs .rsi (by decide) (by decide),regs .rdx (by decide) (by decide)⟩)⟩
  · obtain ⟨u,run,_,same,_,member,_,_,_,exactRet,_⟩ := service_ret_step svc held (fun _ => caller) ref user image i ready ret
    refine ⟨u,run,MarkerArgs.away ref same ?_⟩
    cases side : svc.region with
    | post =>
      rw [side] at member
      have clear : ∀ a ∈ postPcs, a ≠ 0x405dc8 ∧ a ≠ 0x405dcd ∧ a ∉ ChildService.write.wrapper.pcs := by decide +kernel
      exact clear _ member
    | reporter =>
      rw [exactRet side]
      have wr := svc.member
      rw [side] at wr
      have clear : ∀ w ∈ failWrappers, reporterContinuation w ≠ 0x405dc8 ∧ reporterContinuation w ≠ 0x405dcd ∧
          reporterContinuation w ∉ ChildService.write.wrapper.pcs := by decide +kernel
      exact clear _ wr
  · cases found : wrapperLine? s.RIP.toNat with
    | none => rw [found] at ordinary; cases ordinary
    | some site =>
      have same : site.svc = svc := Option.some.inj (by simpa only [found,Option.map_some] using ordinary)
      subst svc
      obtain ⟨u,run,_,rip,frame,eff,keep,_,_,_⟩ := wrapper_line_step site held ref user image i ready rfl (fun _ => fd)
      refine ⟨u,run,marker_args_in_wrapper site.svc old ref inside (live_frame ref frame)
        (by change u.RIP.toNat ∈ _; rw [rip]; exact site.inside) ?_ ?_⟩
      · exact eff.agrees.agree (.reg 4) (by rw [site.fixed]; exact site.stack) rfl
      · exact fun w => ⟨keep w 6 (by decide),keep w 2 (by decide)⟩

end ProvableZdr.Gate.Proof.Extra.ChildTrack
