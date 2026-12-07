import ProvableZdr.Gate.Proof.Machine.Extra.ChildRegionWrapper
import ProvableZdr.Gate.Proof.Machine.Extra.ChildRegionCall

namespace ProvableZdr.Gate.Proof.Extra.ChildTrack
open Spec Spec.Gate LinuxUser LinuxUserProofs X86 X86.Helpers X86.UserProcess X86Proofs

/-- The only possible continuations of the write, exit-group, and pause
wrappers from this reporter. -/
def reporterReturns : List Nat := [0x405dd2,0x405de5,0x405df5]

def reporterContinuation (w : Wrapper) : Nat :=
  if w.sys = 0x40016e then 0x405dd2 else if w.sys = 0x400367 then 0x405de5 else 0x405df5

theorem reporter_call_continuation {pc} {site : ReporterCall pc} (found : reporterCall? pc = some site) :
    ∀ w ∈ failWrappers, site.entry.toNat ∈ w.pcs → (pc + (5 : BitVec 64)).toNat = reporterContinuation w := by
  unfold reporterCall? at found
  split at found <;> cases found <;> decide +kernel

/-- Each reporter wrapper has exactly one CALL. Its saved return must match
that CALL through intervening scheduling, issue, reply and retry. -/
def ReporterReturn (s : KernelState) (tid : Tid) : Prop :=
  ∀ r, taskResume? s tid = some r → ∀ w ∈ failWrappers,
    (r.pc ∈ w.pcs ∨ (r.pending = true ∧ r.pc = w.sys + 2)) →
    taskBytes s tid (r.ctx.get .rsp).toNat (leBytes 8 (reporterContinuation w))

/-- The write wrapper keeps the status fd, user buffer, and one-byte count
in the task's live or saved registers. -/
def ReporterWriteFrame (s u : KernelState) (tid : Tid) : Prop :=
  ∀ r, taskResume? u tid = some r →
    r.ctx.get .rdi = s.regValue .rdi ∧ r.ctx.get .rsi = s.regValue .rsi ∧ r.ctx.get .rdx = s.regValue .rdx

/-- A measured reporter CALL establishes its own continuation in the child's
physical stack. This also applies when the write or exit wrapper later parks. -/
theorem reporter_return_at_call {s : KernelState} {tid addr} {site : ReporterCall addr}
    (found : reporterCall? addr = some site) (ref : KernelData.UserExecution s.external tid)
    (user : s.external.userExecution? tid = some ref) (image : VM.CodeInSpace Img.image s.external ref.task.space)
    (i : StepInputs) (ready : ReadyToStepAt i.tsc i.pageFaultPresent s) (pc : s.RIP = addr)
    (low : (pushAddr s).toNat + 8 ≤ AddressSpace.userAddressLimit)
    (writable : Accessible .Memory_Write s.external (pushAddr s) 8) :
    ∃ u, Engine.step P s (.run i) = .next u [] ∧ ReporterReturn u tid := by
  obtain ⟨u,run,ip,_,mem,_,saved,_⟩ := child_call_rel32 ref user image i ready pc site.text site.allowed
    (site.target ▸ site.low) low writable
  obtain ⟨_,back⟩ := memStore_kernel_eq s.external (pushAddr s) (addr + (5 : BitVec 64))
  refine ⟨u,run,?_⟩
  intro r hr w wm inWrapper
  cases Option.some.inj ((live_frame ref (mem.trans back)).symm.trans hr)
  rcases inWrapper with mem | ⟨bad,_⟩
  · change u.RIP.toNat ∈ w.pcs at mem
    rw [ip,site.target] at mem
    rw [← reporter_call_continuation found w wm mem]
    exact saved
  · cases bad

/-- Ordinary wrapper instructions preserve the saved caller while they
update the syscall registers. -/
theorem reporter_return_at_wrapper_line {s u : KernelState} {tid addr} (site : WrapperLine addr)
    (ref : KernelData.UserExecution s.external tid) (old : ReporterReturn s tid) (pc : s.RIP.toNat = addr)
    (next : u.RIP = site.next) (same : u.external = s.external) (i : StepInputs)
    (eff : (site.row.effect (attemptState s i.bits)).Holds s u) : ReporterReturn u tid := by
  intro r hr w member atWrapper
  cases Option.some.inj ((live_frame ref same).symm.trans hr)
  rcases atWrapper with atPc | ⟨bad,_⟩
  · change u.RIP.toNat ∈ w.pcs at atPc
    rw [next] at atPc
    have prior : ∀ k ∈ childServices, ∀ x ∈ k.wrapper.pcs, ∀ w ∈ failWrappers, x ∈ w.pcs →
        ∀ y ∈ k.wrapper.pcs, y ∈ w.pcs := by decide +kernel
    have word := old _ (resume_live ref) w member (.inl (by
      change s.RIP.toNat ∈ w.pcs; rw [pc]; exact prior _ site.svc.listed _ site.inside _ member atPc _ site.source))
    have sp : u.regValue .rsp = s.regValue .rsp := eff.agrees.agree (.reg 4) (by rw [site.fixed]; exact site.stack) rfl
    change taskBytes u tid (u.regValue .rsp).toNat _
    change taskBytes s tid (s.regValue .rsp).toNat _ at word
    simpa only [taskBytes,taskByte,same,sp] using word
  · cases bad

/-- Execute a real C3 return for any service, reading its continuation from
the current task's stack. The three reporter returns all precede the exit
or pause loops. -/
theorem service_ret_step {s : KernelState} {tid p j} (svc : ChildService)
    (held : Holds rules tid p (svc.region.phase j) s) (reporterCaller : svc.region = .reporter → ReporterReturn s tid)
    (ref : KernelData.UserExecution s.external tid) (user : s.external.userExecution? tid = some ref)
    (image : VM.CodeInSpace Img.image s.external ref.task.space) (i : StepInputs)
    (ready : ReadyToStepAt i.tsc i.pageFaultPresent s) (pc : s.RIP.toNat = svc.wrapper.sys + 2) :
    ∃ u, Engine.step P s (.run i) = .next u [] ∧ ReadyToStepAt i.tsc i.pageFaultPresent u ∧
      u.external = s.external ∧ stackPtr u = stackPtr s + 8 ∧ u.RIP.toNat ∈ svc.region.body ∧
      Holds rules tid p (svc.region.phase j) u ∧ ServiceNumbers u tid ∧ ReporterFd u tid p ∧
      (svc.region = .reporter → u.RIP.toNat = reporterContinuation svc.wrapper) ∧ ReporterWriteFrame s u tid := by
  let addr := BitVec.ofNat 64 (svc.wrapper.sys + 2)
  have exactAddr : addr.toNat = svc.wrapper.sys + 2 := by cases svc <;> rfl
  have hit := BitVec.toNat_inj.mp (pc.trans exactAddr.symm)
  have caller : ∃ ret ∈ svc.region.body, (svc.region = .reporter → ret = reporterContinuation svc.wrapper) ∧ ret ∉ reporterFdPcs ∧ ret ≠ 0x405db1 ∧
      taskBytes s tid (stackPtr s).toNat (leBytes 8 ret) := by
    cases side : svc.region with
    | post =>
      obtain ⟨ret,member,word⟩ := wrapper_return_word svc.region held ref pc (by cases svc <;> decide +kernel)
        (by cases svc <;> decide +kernel)
      have clean : ∀ ret ∈ postPcs, ret ∉ reporterFdPcs ∧ ret ≠ 0x405db1 := by decide +kernel
      rw [side] at member
      exact ⟨ret,member,nofun,(clean ret member).1,(clean ret member).2,word⟩
    | reporter =>
      have wmem := svc.member
      rw [side] at wmem
      have inside : svc.wrapper.sys + 2 ∈ svc.wrapper.pcs := by cases svc <;> decide +kernel
      have word := reporterCaller side _ (resume_live ref) _ wmem (.inl (by
        change s.RIP.toNat ∈ _; rw [pc]; exact inside))
      have clean : ∀ ret ∈ reporterReturns, ret ∈ failPcs ∧ ret ∉ reporterFdPcs ∧ ret ≠ 0x405db1 := by decide +kernel
      have listed : ∀ w ∈ failWrappers, reporterContinuation w ∈ reporterReturns := by decide +kernel
      obtain ⟨member,fd,apart⟩ := clean _ (listed _ wmem)
      exact ⟨_,member,fun _ => rfl,fd,apart,word⟩
  obtain ⟨ret,member,exactCaller,noFd,away,word⟩ := caller
  let target := BitVec.ofNat 64 ret
  have bounds : ∀ ret ∈ svc.region.body, ret < LinuxUserProofs.Memory.userLimit := by cases svc <;> decide +kernel
  have low := bounds ret member
  have repr : target.toNat = ret := Nat.mod_eq_of_lt (by unfold LinuxUserProofs.Memory.userLimit at low; omega)
  obtain ⟨read,saved⟩ := operand_of_taskBytes (a := stackPtr s) (n := 8) target (by decide) ref.selected
    (by rw [repr]; exact word)
  have img := VM.codeIn_of_space ref.selected (TaskAt.lookup ref.toTaskAt) rfl image
  have text : ∀ x ∈ codeRange addr [0xc3], x ∈ Img.code := by
    apply Lift.codeRange_sub_section (sections := Img.sections) (s := Img.textSection)
      (by simp [Img.sections]) (addr.toNat - 0x400000) 1
    all_goals cases svc <;> decide +kernel
  obtain ⟨u,run,rip,frame,next,sp,keep⟩ := gate_ret_frame ref i user ready hit (fun x hx => img x (text x hx))
    (by cases svc <;> decide +kernel) read saved (repr ▸ low)
  have value := (congrArg BitVec.toNat rip).trans repr
  have region : ∀ r, taskResume? u tid = some r → InRegion u tid svc.region.body svc.region.wrappers r := by
    intro r hr
    cases Option.some.inj ((live_frame ref frame).symm.trans hr)
    exact .inl ⟨rfl,by change u.RIP.toNat ∈ _; rw [value]; exact member⟩
  refine ⟨u,run,next,frame,sp,value ▸ member,wrapper_target svc.region held ref frame region (value ▸ away),?_,?_,fun side => value.trans (exactCaller side),?_⟩
  · intro k r hr sys
    cases Option.some.inj ((live_frame ref frame).symm.trans hr)
    rcases sys with ⟨_,atPc⟩ | ⟨bad,_⟩
    · have disjoint : ∀ ret ∈ svc.region.body, ret ≠ k.wrapper.sys := by cases svc <;> cases k <;> decide +kernel
      exact (disjoint ret member (value.symm.trans atPc)).elim
    · cases bad
  · intro r hr fd
    cases Option.some.inj ((live_frame ref frame).symm.trans hr)
    exact (noFd (show ret ∈ reporterFdPcs by change u.RIP.toNat ∈ reporterFdPcs at fd; rwa [value] at fd)).elim

  · intro r hr
    cases Option.some.inj ((live_frame ref frame).symm.trans hr)
    exact ⟨keep 7 (by decide),keep 6 (by decide),keep 2 (by decide)⟩

end ProvableZdr.Gate.Proof.Extra.ChildTrack
