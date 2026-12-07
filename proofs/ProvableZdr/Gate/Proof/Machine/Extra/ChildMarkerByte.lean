import ProvableZdr.Gate.Proof.Machine.Extra.ChildMarkerArgs
import ProvableZdr.Gate.Proof.Machine.Extra.ChildStore

namespace ProvableZdr.Gate.Proof.Extra.ChildTrack
open Spec Spec.Gate LinuxUser LinuxUserProofs X86 X86.Helpers X86.UserProcess X86Proofs

/-- The reporter's CALL pushes a return word eight bytes below RSP. Its
eight physical writes all have different page offsets from the outgoing
status byte 0x1e0 bytes above RSP, including with aliased mappings. -/
theorem taskByte_call_marker {s u : KernelState} {tid} (v : BitVec 64)
    (mem : u.external = memStore s.external (pushAddr s) v) :
    taskByte u tid (s.regValue .rsp + (0x1e0 : BitVec 64)).toNat =
      taskByte s tid (s.regValue .rsp + (0x1e0 : BitVec 64)).toNat := by
  let slot := (s.regValue .rsp + (0x1e0 : BitVec 64)).toNat
  let put := fun (k : KernelData) (n : Nat) =>
    X86.Machine.PhysicalMemory.write k (pushAddr s + BitVec.ofNat 64 n) (UInt8.ofNat (v.toNat >>> (8*n)))
  have apart (n : Nat) (small : n < 8) :
      (pushAddr s + BitVec.ofNat 64 n).toNat % BackingStore.pageSize ≠ slot % BackingStore.pageSize := by
    change ((s.regValue .rsp - (8 : BitVec 64)) + BitVec.ofNat 64 n).toNat % 4096 ≠
      (s.regValue .rsp + (0x1e0 : BitVec 64)).toNat % 4096
    simp only [BitVec.toNat_add,BitVec.toNat_sub,BitVec.toNat_ofNat]
    rw [show (8 : BitVec 64).toNat = 8 from rfl,show (0x1e0 : BitVec 64).toNat = 480 from rfl]
    omega
  have fold (ns : List Nat) (base : KernelState) (bound : ∀ n ∈ ns, n < 8) :
      taskByte {base with external := ns.foldl put base.external} tid slot = taskByte base tid slot := by
    induction ns generalizing base with
    | nil => rfl
    | cons n rest ih =>
      let next : KernelState := {base with external := put base.external n}
      have one : taskByte next tid slot = taskByte base tid slot := taskByte_store_apart rfl (apart n (bound _ List.mem_cons_self))
      exact (ih next (fun i hi => bound i (List.mem_cons_of_mem _ hi))).trans one
  have result := fold (List.range 8) s (fun i hi => List.mem_range.mp hi)
  simpa only [taskByte,mem,memStore,put,slot] using result

/-- From the byte store through the write entry, the actual task buffer
contains BPL. Before the CALL its offset is relative to the caller's stack.
In the wrapper the saved RSI is the address passed to the kernel. -/
def MarkerByte (s : KernelState) (tid : Tid) : Prop :=
  ∀ r, taskResume? s tid = some r →
    (r.pc ∈ ([0x405dc0,0x405dc8,0x405dcd] : List Nat) →
      taskByte s tid (r.ctx.get .rsp + (0x1e0 : BitVec 64)).toNat = some (UInt8.ofNat (r.ctx.get .rbp).toNat)) ∧
    (r.pc ∈ ChildService.write.wrapper.pcs →
      taskByte s tid (r.ctx.get .rsi).toNat = some (UInt8.ofNat (r.ctx.get .rbp).toNat))

theorem MarkerByte.away {s u : KernelState} {tid backing} (ref : KernelData.UserExecution s.external tid)
    (frame : u.external = {s.external with backing := backing})
    (away : u.RIP.toNat ∉ ([0x405dc0,0x405dc8,0x405dcd] : List Nat) ∧ u.RIP.toNat ∉ ChildService.write.wrapper.pcs) :
    MarkerByte u tid := by
  intro r hr
  cases Option.some.inj ((live_frame ref frame).symm.trans hr)
  exact ⟨fun x => (away.1 x).elim,fun x => (away.2 x).elim⟩

theorem marker_byte_at_store {s u : KernelState} {tid} {backing}
    (ref : KernelData.UserExecution s.external tid) (frame : u.external = {s.external with backing := backing})
    (rip : u.RIP = 0x405dc0) (sp : u.regValue .rsp = s.regValue .rsp)
    (bp : u.regValue .rbp = s.regValue .rbp)
    (bytes : taskBytes u tid (s.regValue .rsp + (0x1e0 : BitVec 64)).toNat (leBytes 1 ((s.regValue .rbp).setWidth 8).toNat)) :
    MarkerByte u tid := by
  intro r hr
  cases Option.some.inj ((live_frame ref frame).symm.trans hr)
  constructor
  · intro _
    have one := bytes 0 (by simp [leBytes])
    change taskByte u tid (u.regValue .rsp + (0x1e0 : BitVec 64)).toNat = some (UInt8.ofNat (u.regValue .rbp).toNat)
    rw [sp,bp]
    change taskByte u tid (_ + 0) = some (UInt8.ofNat (((s.regValue .rbp).setWidth 8).toNat / 1)) at one
    simpa only [Nat.add_zero,Nat.div_one,BitVec.toNat_setWidth,UInt8.ofNat_mod_size] using one
  · intro mem
    change u.RIP.toNat ∈ ChildService.write.wrapper.pcs at mem
    rw [rip] at mem
    exact (of_decide_eq_false (by decide : decide ((0x405dc0 : BitVec 64).toNat ∈ ChildService.write.wrapper.pcs) = false) mem).elim

theorem marker_byte_at_call {s : KernelState} {tid addr} {site : ReporterCall addr}
    (found : reporterCall? addr = some site) (old : MarkerByte s tid) (args : MarkerArgs s tid)
    (ref : KernelData.UserExecution s.external tid) (user : s.external.userExecution? tid = some ref)
    (image : VM.CodeInSpace Img.image s.external ref.task.space) (i : StepInputs)
    (ready : ReadyToStepAt i.tsc i.pageFaultPresent s) (pc : s.RIP = addr)
    (low : (pushAddr s).toNat + 8 ≤ AddressSpace.userAddressLimit) (writable : Accessible .Memory_Write s.external (pushAddr s) 8) :
    ∃ u, Engine.step P s (.run i) = .next u [] ∧ MarkerByte u tid := by
  obtain ⟨u,run,hit,_,mem,_,_,keep⟩ := child_call_rel32 ref user image i ready pc site.text site.allowed
    (site.target ▸ site.low) low writable
  obtain ⟨_,back⟩ := memStore_kernel_eq s.external (pushAddr s) (addr + (5 : BitVec 64))
  have rip := hit.trans site.target
  have targets : site.entry.toNat ∉ ([0x405dc0,0x405dc8,0x405dcd] : List Nat) ∧
      (site.entry.toNat ∈ ChildService.write.wrapper.pcs → addr = 0x405dcd) := by
    unfold reporterCall? at found
    split at found <;> cases found <;> decide +kernel
  refine ⟨u,run,?_⟩
  intro r hr
  cases Option.some.inj ((live_frame ref (mem.trans back)).symm.trans hr)
  constructor
  · intro before
    change u.RIP.toNat ∈ _ at before
    rw [rip] at before
    exact (targets.1 before).elim
  · intro inside
    change u.RIP.toNat ∈ _ at inside
    rw [rip] at inside
    have write := pc.trans (targets.2 inside)
    have source := (old _ (resume_live ref)).1 (by change s.RIP.toNat ∈ _; rw [write]; decide +kernel)
    have buf : s.regValue .rsi = s.regValue .rsp + (0x1e0 : BitVec 64) :=
      ((args _ (resume_live ref)).2.1 (congrArg BitVec.toNat write)).1
    have si : u.regValue .rsi = s.regValue .rsi := keep 6 (by decide)
    have bp : u.regValue .rbp = s.regValue .rbp := keep 5 (by decide)
    change taskByte u tid (u.regValue .rsi).toNat = some (UInt8.ofNat (u.regValue .rbp).toNat)
    rw [si,buf,bp,taskByte_call_marker _ mem]
    exact source

theorem marker_byte_at_reg {s u : KernelState} {tid addr} (site : ReporterReg addr) (old : MarkerByte s tid)
    (ref : KernelData.UserExecution s.external tid) (pc : s.RIP.toNat = addr) (rip : u.RIP = site.next)
    (same : u.external = s.external) (i : StepInputs) (eff : (site.row.effect (attemptState s i.bits)).Holds s u) :
    MarkerByte u tid := by
  intro r hr
  cases Option.some.inj ((live_frame ref same).symm.trans hr)
  constructor
  · intro inside
    change u.RIP.toNat ∈ _ at inside
    rw [rip] at inside
    obtain ⟨before,stack,base⟩ := site.byteRegs inside
    have word := (old _ (resume_live ref)).1 (by change s.RIP.toNat ∈ _; rw [pc]; exact before)
    have sp : u.regValue .rsp = s.regValue .rsp := eff.agrees.agree (.reg 4) (by rw [site.fixed]; exact stack) rfl
    have bp : u.regValue .rbp = s.regValue .rbp := eff.agrees.agree (.reg 5) (by rw [site.fixed]; exact base) rfl
    change taskByte u tid (u.regValue .rsp + (0x1e0 : BitVec 64)).toNat = some (UInt8.ofNat (u.regValue .rbp).toNat)
    simp only [sp,bp,taskByte,same]
    exact word
  · intro inWrite
    have outside : ∀ a ∈ failPcs, a ∉ ChildService.write.wrapper.pcs := by decide +kernel
    exact (outside _ site.member (by change u.RIP.toNat ∈ _ at inWrite; rwa [rip] at inWrite)).elim

private theorem marker_byte_in_wrapper {s u : KernelState} {tid r} (svc : ChildService)
    (old : MarkerByte s tid) (ref : KernelData.UserExecution s.external tid) (source : s.RIP.toNat ∈ svc.wrapper.pcs)
    (saved : taskResume? u tid = some r) (dest : r.pc ∈ svc.wrapper.pcs)
    (args : svc = .write → r.ctx.get .rsi = s.regValue .rsi ∧ r.ctx.get .rbp = s.regValue .rbp)
    (bytes : ∀ a, taskByte u tid a = taskByte s tid a) : MarkerByte u tid := by
  have places : ∀ k ∈ childServices, ∀ a ∈ k.wrapper.pcs, a ∉ ([0x405dc0,0x405dc8,0x405dcd] : List Nat) ∧
      (a ∈ ChildService.write.wrapper.pcs → k = .write) := by decide +kernel
  obtain ⟨apart,unique⟩ := places svc svc.listed _ dest
  intro x hx
  cases Option.some.inj (saved.symm.trans hx)
  refine ⟨fun bad => (apart bad).elim,?_⟩
  intro inWrite
  obtain rfl := unique inWrite
  have word := (old _ (resume_live ref)).2 source
  obtain ⟨si,bp⟩ := args rfl
  rw [si,bp,bytes]
  exact word

/-- The kernel sees the same physical byte at saved RSI on issuing write.
Ordinary wrapper instructions preserve RSI, RBP and the backing store. -/
theorem marker_byte_service {s : KernelState} {tid p j} (svc : ChildService)
    (held : Holds rules tid p (svc.region.phase j) s) (numbers : ServiceNumbers s tid)
    (fd : ReporterFd s tid p) (caller : ReporterReturn s tid) (old : MarkerByte s tid)
    (ref : KernelData.UserExecution s.external tid) (user : s.external.userExecution? tid = some ref)
    (image : VM.CodeInSpace Img.image s.external ref.task.space) (i : StepInputs)
    (ready : ReadyToStepAt i.tsc i.pageFaultPresent s) (inside : s.RIP.toNat ∈ svc.wrapper.pcs)
    (setup : s.RIP.toNat = svc.wrapper.sys → VM.SyscallSetup s) :
    ∃ u, Engine.step P s (.run i) = .next u [] ∧ MarkerByte u tid := by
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
    refine ⟨u,run,marker_byte_in_wrapper svc old ref inside saved ip
      (fun _ => ⟨regs .rsi (by decide) (by decide),regs .rbp (by decide) (by decide)⟩) ?_⟩
    intro a
    simp only [taskByte,TaskAt.lookup ref.toTaskAt,installed,Option.bind_eq_bind,Option.bind_some]
    rfl
  · obtain ⟨u,run,_,same,_,member,_,_,_,exactRet,_⟩ := service_ret_step svc held (fun _ => caller) ref user image i ready ret
    refine ⟨u,run,MarkerByte.away ref same ?_⟩
    cases side : svc.region with
    | post =>
      rw [side] at member
      have clear : ∀ a ∈ postPcs, a ∉ ([0x405dc0,0x405dc8,0x405dcd] : List Nat) ∧
          a ∉ ChildService.write.wrapper.pcs := by decide +kernel
      exact clear _ member
    | reporter =>
      rw [exactRet side]
      have wr := svc.member
      rw [side] at wr
      have clear : ∀ w ∈ failWrappers, reporterContinuation w ∉ ([0x405dc0,0x405dc8,0x405dcd] : List Nat) ∧
          reporterContinuation w ∉ ChildService.write.wrapper.pcs := by decide +kernel
      exact clear _ wr
  · cases found : wrapperLine? s.RIP.toNat with
    | none => rw [found] at ordinary; cases ordinary
    | some site =>
      have equal : site.svc = svc := Option.some.inj (by simpa only [found,Option.map_some] using ordinary)
      subst svc
      obtain ⟨u,run,_,rip,frame,eff,keep,_,_,_⟩ := wrapper_line_step site held ref user image i ready rfl (fun _ => fd)
      refine ⟨u,run,marker_byte_in_wrapper site.svc old ref inside (live_frame ref frame)
        (by change u.RIP.toNat ∈ _; rw [rip]; exact site.inside) ?_ (fun a => by simp only [taskByte,frame])⟩
      exact fun w => ⟨keep w 6 (by decide),eff.agrees.agree (.reg 5) (by rw [site.fixed]; exact site.rbp) rfl⟩

/-- The write wrapper and its pending return PC both identify the fork's
status fd and the exact one-byte user buffer offered to the kernel. -/
theorem reporter_write_operands {s : KernelState} {tid p r} (fd : ReporterFd s tid p)
    (args : MarkerArgs s tid) (byte : MarkerByte s tid) (saved : taskResume? s tid = some r)
    (pc : r.pc ∈ ChildService.write.wrapper.pcs) :
    (r.ctx.get .rdi).toNat = p.statusFd ∧ r.ctx.get .rsi = r.ctx.get .rsp + 0x1e8 ∧
      r.ctx.get .rdx = 1 ∧ taskByte s tid (r.ctx.get .rsi).toNat = some (UInt8.ofNat (r.ctx.get .rbp).toNat) := by
  have inside : ∀ a ∈ ChildService.write.wrapper.pcs, a ∈ reporterFdPcs := by decide +kernel
  obtain ⟨buf,one⟩ := (args r saved).2.2 pc
  exact ⟨fd r saved (inside _ pc),buf,one,(byte r saved).2 pc⟩

end ProvableZdr.Gate.Proof.Extra.ChildTrack
