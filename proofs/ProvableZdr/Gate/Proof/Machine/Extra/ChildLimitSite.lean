import ProvableZdr.Gate.Proof.Machine.Extra.ChildLimitArgs
import LinuxUserProofs.VM.AccessBacking

namespace ProvableZdr.Gate.Proof.Extra.ChildTrack
open Spec Spec.Gate LinuxUser LinuxUserProofs X86 X86.Helpers X86.UserProcess X86Proofs Census

/-- The five CALLs to the prlimit64 wrapper, in release order. -/
inductive LimitCall
  | stack | core | nofile | addressSpace | data

def LimitCall.pc : LimitCall → BitVec 64
  | .stack => 0x404520 | .core => 0x404553 | .nofile => 0x404586 | .addressSpace => 0x4045bb | .data => 0x4045f0

def LimitCall.resource : LimitCall → BitVec 64
  | .stack => 3 | .core => 4 | .nofile => 7 | .addressSpace => 9 | .data => 2

def LimitCall.ret (c : LimitCall) : Nat := (c.pc + (5 : BitVec 64)).toNat

private def foundCall (c : LimitCall) : RegionCall c.pc postPcs postWrappers :=
  (postCall? c.pc).get (by cases c <;> rfl)

private def pairReg (pc : Nat) : Syntax.Reg := if pc = 0x400120 then .rsi else .rdx
private def resourceReg (pc : Nat) : Syntax.Reg := if pc = 0x400120 ∨ pc = 0x400123 then .rdi else .rsi

private def pidZeroPcs : List Nat := [0x400128,0x40012b,0x40012e,0x400131,0x400136,0x400138]

/-- A particular caller's physical continuation, resource number and pair
pointer in the live or parked registers of this invocation. -/
def LimitCaller (s : KernelState) (tid : Tid) (c : LimitCall) (pair : BitVec 64) : Prop :=
  ∀ r, taskResume? s tid = some r → r.pc ∈ ChildService.limit.wrapper.pcs →
    taskBytes s tid (r.ctx.get .rsp).toNat (leBytes 8 c.ret) ∧
      r.ctx.get (pairReg r.pc) = pair ∧ r.ctx.get (resourceReg r.pc) = c.resource ∧
      (r.pc ∈ pidZeroPcs → r.ctx.get .rdi = 0)

theorem limit_caller_at_call {s : KernelState} {tid} (c : LimitCall) (ref : KernelData.UserExecution s.external tid)
    (user : s.external.userExecution? tid = some ref) (image : VM.CodeInSpace Img.image s.external ref.task.space)
    (i : StepInputs) (ready : ReadyToStepAt i.tsc i.pageFaultPresent s) (pc : s.RIP = c.pc)
    (resource : s.regValue .rdi = c.resource)
    (low : (pushAddr s).toNat + 8 ≤ AddressSpace.userAddressLimit) (write : Accessible .Memory_Write s.external (pushAddr s) 8) :
    ∃ u, Engine.step P s (.run i) = .next u [] ∧ u.RIP = 0x400120 ∧
      LimitCaller u tid c (s.regValue .rsi) ∧
      (VM.AccessOk s.external .read (s.regValue .rsi).toNat 16 → VM.AccessOk u.external .read (s.regValue .rsi).toNat 16) := by
  let site := foundCall c
  obtain ⟨u,run,ip,_,mem,_,saved,keep⟩ := child_call_rel32 ref user image i ready pc site.text site.allowed
    (site.target ▸ site.low) low write
  have entry : site.entry = 0x400120 := by cases c <;> rfl
  have rip := (ip.trans site.target).trans entry
  obtain ⟨b,back⟩ := memStore_kernel_eq s.external (pushAddr s) (c.pc + (5 : BitVec 64))
  refine ⟨u,run,rip,?_,?_⟩
  · intro r hr _
    cases Option.some.inj ((live_frame ref (mem.trans back)).symm.trans hr)
    change _ ∧ u.regValue (pairReg u.RIP.toNat) = _ ∧ u.regValue (resourceReg u.RIP.toNat) = _ ∧ (u.RIP.toNat ∈ pidZeroPcs → _)
    rw [rip]
    exact ⟨saved,keep 6 (by decide),(keep 7 (by decide)).trans resource,fun h => absurd h (by decide +kernel)⟩
  · intro old
    rw [mem,back]
    have cursor := nextPage_memStore s.external (pushAddr s) (c.pc + (5 : BitVec 64))
    rw [back] at cursor
    exact old.withBacking cursor

private theorem line_regs {s u : KernelState} {addr site} (found : wrapperLine? addr = some site)
    (inside : addr ∈ ChildService.limit.wrapper.pcs) (i : StepInputs)
    (eff : (site.row.effect (attemptState s i.bits)).Holds s u) :
    u.regValue (pairReg site.next.toNat) = s.regValue (pairReg addr) ∧
      u.regValue (resourceReg site.next.toNat) = s.regValue (resourceReg addr) := by
  have stable (reg : Syntax.Reg) (out : Component.reg reg.fin.val ∉ (site.row.effect default).components) :
      u.regValue reg = s.regValue reg := by
    have h := eff.agrees.agree (.reg reg.fin.val) (by rw [site.fixed]; exact out) rfl
    cases reg <;> exact h
  unfold wrapperLine? at found
  split at found <;> cases found <;> first
    | exact absurd inside (by decide +kernel)
    | constructor <;> first | apply stable <;> decide +kernel | exact eff.writes

private theorem pid_at_line {s u : KernelState} {addr site} (found : wrapperLine? addr = some site)
    (i : StepInputs) (eff : (site.row.effect (attemptState s i.bits)).Holds s u)
    (old : addr ∈ pidZeroPcs → s.regValue .rdi = 0) (active : site.next.toNat ∈ pidZeroPcs) :
    u.regValue .rdi = 0 := by
  by_cases clear : addr = 0x400126
  · subst addr
    cases found
    have value := eff.writes
    change u.regValue .rdi = (((s.regValue .rdi).setWidth 32 ^^^ (s.regValue .rdi).setWidth 32).setWidth 64) at value
    simpa using value
  · have prior : addr ∈ pidZeroPcs ∧ Component.reg 7 ∉ (site.row.effect default).components := by
      unfold wrapperLine? at found
      split at found <;> cases found <;> first
        | contradiction
        | decide +kernel
        | exact absurd active (by decide +kernel)
    have same : u.regValue .rdi = s.regValue .rdi := eff.agrees.agree (.reg 7) (by rw [site.fixed]; exact prior.2) rfl
    exact same.trans (old prior.1)

theorem limit_caller_line {s u : KernelState} {tid c pair addr site} (found : wrapperLine? addr = some site)
    (inside : addr ∈ ChildService.limit.wrapper.pcs) (old : LimitCaller s tid c pair)
    (ref : KernelData.UserExecution s.external tid) (pc : s.RIP.toNat = addr) (i : StepInputs)
    (same : u.external = s.external) (next : u.RIP = site.next) (eff : (site.row.effect (attemptState s i.bits)).Holds s u) :
    LimitCaller u tid c pair := by
  obtain ⟨ptr,id⟩ := line_regs found inside i eff
  have sp : u.regValue .rsp = s.regValue .rsp := eff.agrees.agree (.reg 4) (by rw [site.fixed]; exact site.stack) rfl
  obtain ⟨word,pointer,resource,pid⟩ := old _ (resume_live ref) (by change s.RIP.toNat ∈ _; rw [pc]; exact inside)
  change s.regValue (pairReg s.RIP.toNat) = pair at pointer
  change s.regValue (resourceReg s.RIP.toNat) = c.resource at resource
  change s.RIP.toNat ∈ pidZeroPcs → s.regValue .rdi = 0 at pid
  rw [pc] at pointer resource pid
  intro r hr _
  cases Option.some.inj ((live_frame ref same).symm.trans hr)
  change taskBytes u tid (u.regValue .rsp).toNat _ ∧ u.regValue (pairReg u.RIP.toNat) = _ ∧ u.regValue (resourceReg u.RIP.toNat) = _ ∧ (u.RIP.toNat ∈ pidZeroPcs → u.regValue .rdi = 0)
  rw [next]
  change taskBytes s tid (s.regValue .rsp).toNat _ at word
  exact ⟨by simpa only [taskBytes,taskByte,same,sp] using word,ptr.trans pointer,id.trans resource,pid_at_line found i eff pid⟩

private theorem readable_at_issue {s : KernelState} {tid pair} (ref : KernelData.UserExecution s.external tid)
    (i : StepInputs) (old : VM.AccessOk s.external .read pair 16) :
    VM.AccessOk (Syscall.pending s tid ref.task i.bits).external .read pair 16 := by
  let u := Syscall.pending s tid ref.task i.bits
  let entry := Syscall.entryOf (attemptState s i.bits)
  let t := {ref.task with phase := Task.Phase.syscall entry}
  have hit : u.external.task? tid = some t := by simp [u,t,entry,Syscall.pending,Syscall.entryOf,task?_setTask]
  have selected : u.external.current = some tid := ref.selected
  intro task got
  have current : u.external.currentTask? = some t := by simp [KernelData.currentTask?,selected,hit]
  cases Option.some.inj (current.symm.trans got)
  exact old ref.task (by rw [KernelData.currentTask?,ref.selected]; exact TaskAt.lookup ref.toTaskAt)

/-- Follow this one limit invocation through each ordinary wrapper
instruction and through SYSCALL, which parks both argument registers. -/
theorem limit_wrapper_step {s : KernelState} {tid p} (c : LimitCall) (pair : BitVec 64)
    (held : Holds rules tid p (.setup 3) s) (numbers : ServiceNumbers s tid) (fd : ReporterFd s tid p)
    (caller : ReporterReturn s tid) (old : LimitCaller s tid c pair) (input : VM.AccessOk s.external .read pair.toNat 16)
    (ref : KernelData.UserExecution s.external tid) (user : s.external.userExecution? tid = some ref)
    (image : VM.CodeInSpace Img.image s.external ref.task.space) (i : StepInputs) (ready : ReadyToStepAt i.tsc i.pageFaultPresent s)
    (inside : s.RIP.toNat ∈ ChildService.limit.wrapper.pcs) (beforeRet : s.RIP.toNat ≠ 0x400138)
    (setup : s.RIP.toNat = 0x400136 → VM.SyscallSetup s) :
    ∃ u, Engine.step P s (.run i) = .next u [] ∧ LimitCaller u tid c pair ∧ VM.AccessOk u.external .read pair.toNat 16 := by
  rcases wrapper_line_coverage .limit ChildService.limit.listed _ inside with issue | ret | ordinary
  · obtain ⟨run,_,_,_,_,_,regs⟩ := service_issue (j := (3 : Fin 4)) .limit held numbers fd caller ref image i ready (setup issue) issue
    let u := Syscall.pending s tid ref.task i.bits
    let entry := Syscall.entryOf (attemptState s i.bits)
    have installed : u.external.task? tid = some {ref.task with phase := .syscall entry} := by
      simp [u,entry,Syscall.pending,Syscall.entryOf,task?_setTask]
    have saved : taskResume? u tid = some ⟨true,entry.returnPoint.rip.toNat,entry.context⟩ := by simp [taskResume?,installed]
    have ip : entry.returnPoint.rip.toNat = 0x400138 := by
      unfold entry
      rw [Syscall.entryOf_returnPoint]
      change (BitVec.add s.RIP 2).toNat = _
      rw [show s.RIP = 0x400136 from BitVec.toNat_inj.mp issue]
      rfl
    have bytes (a : Nat) : taskByte u tid a = taskByte s tid a := by
      simp only [taskByte,TaskAt.lookup ref.toTaskAt,installed,Option.bind_eq_bind,Option.bind_some]
      rfl
    have sp : entry.context.get .rsp = s.regValue .rsp := regs .rsp (by decide) (by decide)
    obtain ⟨word,ptr,id,pid⟩ := old _ (resume_live ref) inside
    change s.regValue (pairReg s.RIP.toNat) = pair at ptr
    change s.regValue (resourceReg s.RIP.toNat) = c.resource at id
    change s.RIP.toNat = 0x400136 at issue
    change s.RIP.toNat ∈ pidZeroPcs → s.regValue .rdi = 0 at pid
    rw [issue] at ptr id pid
    refine ⟨u,run,?_,readable_at_issue ref i input⟩
    intro r hr _
    cases Option.some.inj (saved.symm.trans hr)
    change _ ∧ entry.context.get (pairReg entry.returnPoint.rip.toNat) = _ ∧ entry.context.get (resourceReg entry.returnPoint.rip.toNat) = _ ∧ (entry.returnPoint.rip.toNat ∈ pidZeroPcs → entry.context.get .rdi = 0)
    rw [ip]
    refine ⟨?_,(regs .rdx (by decide) (by decide)).trans ptr,(regs .rsi (by decide) (by decide)).trans id,
      fun _ => (regs .rdi (by decide) (by decide)).trans (pid (by decide +kernel))⟩
    change taskBytes u tid (entry.context.get .rsp).toNat _
    change taskBytes s tid (s.regValue .rsp).toNat _ at word
    simpa only [sp,taskBytes,bytes] using word
  · exact (beforeRet ret).elim
  · cases found : wrapperLine? s.RIP.toNat with
    | none => rw [found] at ordinary; cases ordinary
    | some site =>
      have same : site.svc = .limit := Option.some.inj (by simpa only [found,Option.map_some] using ordinary)
      have source : Holds rules tid p (site.svc.region.phase (3 : Fin 4)) s := by rw [same]; exact held
      obtain ⟨u,run,_,rip,frame,eff,_⟩ := wrapper_line_step site source ref user image i ready rfl (fun _ => fd)
      exact ⟨u,run,limit_caller_line found inside old ref rfl i frame rip eff,by rw [frame]; exact input⟩

theorem LimitCaller.arguments {s : KernelState} {tid c pair} (old : LimitCaller s tid c pair)
    (call : KernelData.PendingSyscall s.external tid) (ip : call.entry.returnPoint.rip.toNat = 0x400138) :
    let args := Engine.syscallArguments call.entry.context
    taskBytes s tid (call.entry.context.get .rsp).toNat (leBytes 8 c.ret) ∧
      args.arg1 = 0 ∧ args.arg2 = c.resource ∧ args.arg3 = pair := by
  let r : Resume := ⟨true,call.entry.returnPoint.rip.toNat,call.entry.context⟩
  have saved : taskResume? s tid = some r :=
    (privconst% ProvableZdr.Gate.Proof.Machine.ExtraDefs ProvableZdr.Gate.Proof.Extra.resume_of_pending) call
  have hit : r.pc = 0x400138 := ip
  obtain ⟨word,ptr,id,pid⟩ := old r saved (by rw [hit]; decide +kernel)
  rw [hit] at ptr id pid
  exact ⟨word,pid (by decide +kernel),id,ptr⟩

end ProvableZdr.Gate.Proof.Extra.ChildTrack
