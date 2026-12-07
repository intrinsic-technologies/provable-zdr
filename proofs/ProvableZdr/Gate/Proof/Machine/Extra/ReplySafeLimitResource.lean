import ProvableZdr.Gate.Proof.Machine.Extra.ReplySafeLimitHistory
import ProvableZdr.Gate.Proof.Machine.Extra.ChildLimitPrep

namespace ProvableZdr.Gate.Proof.Extra.KernelStop.ReplyCases.LimitResource
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs X86 X86.Helpers X86.UserProcess X86Proofs Census
open Extra Extra.ChildTrack Sub.ChildExecPath CallSetup KernelFrame

set_option quotPrecheck false
local notation "ResourceReg" => privconst% ProvableZdr.Gate.Proof.Machine.Extra.ChildLimitSite
  ProvableZdr.Gate.Proof.Extra.ChildTrack.resourceReg
local notation "LineRegs" => privconst% ProvableZdr.Gate.Proof.Machine.Extra.ChildLimitSite
  ProvableZdr.Gate.Proof.Extra.ChildTrack.line_regs

/-- The five CALLs to the prlimit64 wrapper. -/
def callPcs : List Nat := [0x404520,0x404553,0x404586,0x4045bb,0x4045f0]

/-- The resource numbers of the five calls: stack, core, nofile, address space and data. -/
def limitResources : List (BitVec 64) := [3,4,7,9,2]

theorem LimitCall.pc_mem (c : LimitCall) : c.pc.toNat ∈ callPcs := by cases c <;> decide

/-- Each CALL carries its own resource number in RDI. Inside the wrapper the
number moves from RDI to RSI and stays one of the five through 0x400138. -/
structure ResourceRow (r : Extra.Resume) : Prop where
  call : ∀ c : LimitCall, r.pc = c.pc.toNat → r.ctx.get .rdi = c.resource
  wrapper : r.pc ∈ ChildService.limit.wrapper.pcs → r.ctx.get (ResourceReg r.pc) ∈ limitResources

def HoldsResource (s : KernelState) (tid : Tid) : Prop :=
  ∀ r, taskResume? s tid = some r → ResourceRow r

theorem ResourceRow.inactive {r : Extra.Resume} (call : r.pc ∉ callPcs)
    (wrapper : r.pc ∉ ChildService.limit.wrapper.pcs) : ResourceRow r :=
  ⟨fun c hit => (call (hit ▸ LimitCall.pc_mem c)).elim,fun hit => (wrapper hit).elim⟩

private theorem resourceReg_cases (pc : Nat) : ResourceReg pc = .rdi ∨ ResourceReg pc = .rsi := by
  by_cases h : pc = 0x400120 ∨ pc = 0x400123
  · exact .inl (if_pos h)
  · exact .inr (if_neg h)

/-- A completed syscall changes only RAX. -/
theorem ResourceRow.complete {e : SyscallEntry} (row : ResourceRow (Sub.ChildExecPath.entryView e)) (v : BitVec 64) :
    ResourceRow (Sub.ChildExecPath.contextView (e.complete v)) := by
  have rdi : (e.complete v).get .rdi = e.context.get .rdi := Vector.getElem_set_ne (by decide) (by decide) (by decide)
  have rsi : (e.complete v).get .rsi = e.context.get .rsi := Vector.getElem_set_ne (by decide) (by decide) (by decide)
  constructor
  · intro c hit
    exact rdi.trans (row.call c hit)
  · intro inside
    have prior := row.wrapper inside
    change (e.complete v).get (ResourceReg (Sub.ChildExecPath.entryView e).pc) ∈ _
    change e.context.get (ResourceReg (Sub.ChildExecPath.entryView e).pc) ∈ _ at prior
    rcases resourceReg_cases (Sub.ChildExecPath.entryView e).pc with reg | reg <;> rw [reg] at prior ⊢
    · rw [rdi]; exact prior
    · rw [rsi]; exact prior

private theorem of_live {u : KernelState} {tid} (hit : taskResume? u tid = some (live u))
    (row : ResourceRow (live u)) : HoldsResource u tid := by
  intro r shown
  cases Option.some.inj (hit.symm.trans shown)
  exact row

/-- Outside the five resource MOVs, no body instruction falls into a CALL or the wrapper. -/
private theorem body_off {addr site} (found : postBody? addr = some site) :
    (∀ c : LimitCall, addr ≠ c.loadId) →
      (site.row.pc + BitVec.ofNat 64 site.row.bytes.length).toNat ∉ callPcs ∧
      (site.row.pc + BitVec.ofNat 64 site.row.bytes.length).toNat ∉ ChildService.limit.wrapper.pcs := by
  unfold postBody? at found
  split at found <;> cases found <;> intro notLoad <;> first
    | exact ⟨by decide +kernel,by decide +kernel⟩
    | exact absurd rfl (notLoad .stack)
    | exact absurd rfl (notLoad .core)
    | exact absurd rfl (notLoad .nofile)
    | exact absurd rfl (notLoad .addressSpace)
    | exact absurd rfl (notLoad .data)

/-- Only the five limit CALLs enter the prlimit64 wrapper. -/
private theorem call_off {addr site} (found : postCall? addr = some site) :
    (∀ c : LimitCall, addr ≠ c.pc) → site.entry.toNat ∉ callPcs ∧ site.entry.toNat ∉ ChildService.limit.wrapper.pcs := by
  unfold postCall? at found
  split at found <;> cases found <;> intro notCall <;> first
    | exact ⟨by decide +kernel,by decide +kernel⟩
    | exact absurd rfl (notCall .stack)
    | exact absurd rfl (notCall .core)
    | exact absurd rfl (notCall .nofile)
    | exact absurd rfl (notCall .addressSpace)
    | exact absurd rfl (notCall .data)

/-- The body's jumps go to failure stubs or fall through to ordinary instructions. -/
private theorem jump_off {addr site} (found : postJump? addr = some site) :
    (site.form.target addr).toNat ∉ callPcs ∧ (site.form.target addr).toNat ∉ ChildService.limit.wrapper.pcs ∧
      (addr + BitVec.ofNat 64 site.form.length).toNat ∉ callPcs ∧
      (addr + BitVec.ofNat 64 site.form.length).toNat ∉ ChildService.limit.wrapper.pcs := by
  unfold postJump? at found
  split at found <;> cases found <;> decide +kernel

/-- One post-body instruction: a resource MOV installs its call's number,
a limit CALL carries it into the wrapper, and nothing else reaches either. -/
private theorem body {s u : KernelState} {tid p} {i : StepInputs} {es} (held : Holds rules tid p (.setup 3) s)
    (old : ResourceRow (live s)) (ref : KernelData.UserExecution s.external tid)
    (image : VM.CodeInSpace Img.image s.external ref.task.space) (ready : ReadyToStepAt i.tsc i.pageFaultPresent s)
    (member : s.RIP.toNat ∈ postPcs) (guards : PostBodyGuards s tid p)
    (step : Engine.step P s (.run i) = .next u es) : HoldsResource u tid := by
  have user := user_execution_lookup ref
  by_cases load : ∃ c : LimitCall, s.RIP.toNat = c.loadId
  · obtain ⟨c,pc⟩ := load
    obtain ⟨_,run,_,rip,same,rdi,_⟩ := limit_resource_mov c held ref user image i ready pc
    obtain ⟨rfl,rfl⟩ := Step.Result.next.inj (step.symm.trans run)
    apply of_live (live_frame ref same)
    constructor
    · intro k hit
      change u.RIP.toNat = _ at hit
      rw [rip] at hit
      have : k = c := by cases c <;> cases k <;> first | rfl | exact absurd hit (by decide)
      subst this
      exact rdi
    · intro inside
      change u.RIP.toNat ∈ _ at inside
      rw [rip] at inside
      exact absurd inside (by cases c <;> decide +kernel)
  by_cases call : ∃ c : LimitCall, s.RIP = c.pc
  · obtain ⟨c,pc⟩ := call
    have isCall : (postCall? s.RIP).isSome = true := by rw [pc]; cases c <;> rfl
    obtain ⟨low,write⟩ := guards.push isCall
    have resource : s.regValue .rdi = c.resource := old.call c (by change s.RIP.toNat = _; rw [pc])
    obtain ⟨site,found⟩ := Option.isSome_iff_exists.mp isCall
    obtain ⟨v,ran,_,_,mem,_⟩ := region_call_step site ref user image i ready rfl low write
    obtain ⟨w,run,rip,caller,_⟩ := limit_caller_at_call c ref user image i ready pc resource low write
    cases (Step.Result.next.inj (run.symm.trans ran)).1
    obtain ⟨rfl,rfl⟩ := Step.Result.next.inj (step.symm.trans run)
    obtain ⟨_,back⟩ := memStore_kernel_eq s.external (pushAddr s) ((s.RIP : BitVec 64) + 5)
    have hit := live_frame ref (mem.trans back)
    have entry : u.RIP.toNat ∈ ChildService.limit.wrapper.pcs := by rw [rip]; decide +kernel
    obtain ⟨_,_,res,_⟩ := caller _ hit entry
    apply of_live hit
    constructor
    · intro k onCall
      change u.RIP.toNat = _ at onCall
      rw [rip] at onCall
      exact absurd onCall (by cases k <;> decide)
    · intro _
      change u.regValue (ResourceReg u.RIP.toNat) ∈ _
      change u.regValue (ResourceReg u.RIP.toNat) = _ at res
      rw [res]
      cases c <;> decide
  have cover := post_body_coverage _ member
  have repr : BitVec.ofNat 64 s.RIP.toNat = s.RIP := BitVec.toNat_inj.mp (Nat.mod_eq_of_lt s.RIP.isLt)
  rw [repr] at cover
  rcases cover with ordinary | callSite | jump
  · obtain ⟨site,found⟩ := Option.isSome_iff_exists.mp ordinary
    obtain ⟨_,run,_,rip,_,written,_⟩ := post_body_step site held ref user image i ready rfl (guards.operand site found)
    obtain ⟨rfl,rfl⟩ := Step.Result.next.inj (step.symm.trans run)
    have off := body_off found (fun c eq => load ⟨c,eq⟩)
    apply of_live (live_frame ref (written.trans (CallSetup.applyWrites_byteStores _ _)))
    apply ResourceRow.inactive
    · change u.RIP.toNat ∉ _; rw [rip]; exact off.1
    · change u.RIP.toNat ∉ _; rw [rip]; exact off.2
  · obtain ⟨site,found⟩ := Option.isSome_iff_exists.mp callSite
    obtain ⟨low,write⟩ := guards.push callSite
    obtain ⟨_,ran,rip,_,mem,_⟩ := region_call_step site ref user image i ready rfl low write
    obtain ⟨rfl,rfl⟩ := Step.Result.next.inj (step.symm.trans ran)
    obtain ⟨_,back⟩ := memStore_kernel_eq s.external (pushAddr s) ((s.RIP : BitVec 64) + 5)
    have off := call_off found (fun c eq => call ⟨c,eq⟩)
    apply of_live (live_frame ref (mem.trans back))
    apply ResourceRow.inactive
    · change u.RIP.toNat ∉ _; rw [rip]; exact off.1
    · change u.RIP.toNat ∉ _; rw [rip]; exact off.2
  · obtain ⟨site,found⟩ := Option.isSome_iff_exists.mp jump
    obtain ⟨_,run,_,frame,rip,_⟩ := post_jump_step site held ref user image i ready rfl
      (fun _ load => guards.status (site.loadSource load))
    obtain ⟨rfl,rfl⟩ := Step.Result.next.inj (step.symm.trans run)
    have off := jump_off found
    apply of_live (live_frame ref frame)
    split at rip
    · apply ResourceRow.inactive
      · change u.RIP.toNat ∉ _; rw [rip]; exact off.1
      · change u.RIP.toNat ∉ _; rw [rip]; exact off.2.1
    · apply ResourceRow.inactive
      · change u.RIP.toNat ∉ _; rw [rip]; exact off.2.2.1
      · change u.RIP.toNat ∉ _; rw [rip]; exact off.2.2.2

/-- Wrapper instructions of the limit service keep the number in its register;
the other wrappers stay outside the CALLs and the limit wrapper. -/
private theorem line_resource {s u : KernelState} {addr site} (found : wrapperLine? addr = some site)
    (pc : s.RIP.toNat = addr) (i : StepInputs) (eff : (site.row.effect (attemptState s i.bits)).Holds s u)
    (rip : u.RIP = site.next) (old : ResourceRow (live s)) : ResourceRow (live u) := by
  have shape : (addr ∈ ChildService.limit.wrapper.pcs ∧ site.next.toNat ∉ callPcs) ∨
      (site.next.toNat ∉ callPcs ∧ site.next.toNat ∉ ChildService.limit.wrapper.pcs) := by
    unfold wrapperLine? at found
    split at found <;> cases found <;> first
      | exact .inl ⟨by decide +kernel,by decide +kernel⟩
      | exact .inr ⟨by decide +kernel,by decide +kernel⟩
  constructor
  · intro c hit
    change u.RIP.toNat = _ at hit
    rw [rip] at hit
    rcases shape with ⟨_,off⟩ | ⟨off,_⟩ <;> exact (off (hit ▸ LimitCall.pc_mem c)).elim
  · intro inside
    change u.RIP.toNat ∈ _ at inside
    change u.regValue (ResourceReg u.RIP.toNat) ∈ _
    rw [rip] at inside ⊢
    rcases shape with ⟨was,_⟩ | ⟨_,off⟩
    · rw [(LineRegs found was i eff).2]
      have prior := old.wrapper (by change s.RIP.toNat ∈ _; rw [pc]; exact was)
      change s.regValue (ResourceReg s.RIP.toNat) ∈ _ at prior
      rwa [pc] at prior
    · exact absurd inside off

private theorem service_ret_text (svc : ChildService) :
    ∀ x ∈ codeRange (BitVec.ofNat 64 (svc.wrapper.sys + 2)) [0xc3], x ∈ Img.code := by
  apply Lift.codeRange_sub_section (sections := Img.sections) (s := Img.textSection)
    (by simp [Img.sections]) (svc.wrapper.sys + 2 - 0x400000) 1
  all_goals cases svc <;> decide +kernel

/-- A wrapper RET reads the child's own pushed continuation, which follows a CALL. -/
private theorem ret_row {s u : KernelState} {tid i es addr} (old : PathState s tid)
    (ref : KernelData.UserExecution s.external tid) (pc : s.RIP = addr) (inside : addr.toNat < 0x401000)
    (text : ∀ x ∈ codeRange addr [0xc3], x ∈ Img.code) (step : Engine.step P s (.run i) = .next u es) :
    HoldsResource u tid := by
  have inner : s.RIP.toNat < 0x401000 := pc ▸ inside
  have row := old.stack _ (resume_live ref)
  obtain ⟨ret,member,word⟩ := row.2 inner
  have source : stackPtr s = 0x4479c8 := by
    rw [old.stack_at ref,setupSp,ite_eq_left inner]
  let target := BitVec.ofNat 64 ret
  have bounds := (by decide +kernel : ∀ a ∈ setupReturns, 0x401000 ≤ a ∧ a < 0x407000 ∧ a ∉ callPcs ∧
    a ∉ ChildService.limit.wrapper.pcs) _ member
  have repr : target.toNat = ret := Nat.mod_eq_of_lt (by have := bounds.2.1; omega)
  obtain ⟨read,saved⟩ := operand_of_taskBytes (a := stackPtr s) (n := 8) target (by decide) ref.selected
    (by rw [source,repr]; exact word)
  have hit := TaskAt.lookup ref.toTaskAt
  have image := (old.storage.memory _ hit).1
  have code := VM.codeIn_of_space ref.selected hit rfl image
  have ready := old.cpu.ready ref i
  have low : target.toNat < LinuxUserProofs.Memory.userLimit := by
    rw [repr]; unfold LinuxUserProofs.Memory.userLimit; have := bounds.2.1; omega
  obtain ⟨v,run,ip,same,_,_,_⟩ := gate_ret_frame ref i (user_execution_lookup ref) ready pc
    (fun x h => code x (text x h)) (by unfold LinuxUserProofs.Memory.userLimit; omega) read saved low
  obtain ⟨rfl,rfl⟩ := Step.Result.next.inj (step.symm.trans run)
  have atRet := (congrArg BitVec.toNat ip).trans repr
  apply of_live (live_frame ref same)
  apply ResourceRow.inactive
  · change u.RIP.toNat ∉ _; rw [atRet]; exact bounds.2.2.1
  · change u.RIP.toNat ∉ _; rw [atRet]; exact bounds.2.2.2

/-- A wrapper SYSCALL parks RSI at 0x400138; a RET reads a CALL continuation. -/
private theorem service {s u : KernelState} {tid p j} {i : StepInputs} {es} (svc : ChildService)
    (held : Holds rules tid p (svc.region.phase j) s) (old : ResourceRow (live s))
    (ref : KernelData.UserExecution s.external tid) (image : VM.CodeInSpace Img.image s.external ref.task.space)
    (ready : ReadyToStepAt i.tsc i.pageFaultPresent s) (inside : s.RIP.toNat ∈ svc.wrapper.pcs)
    (facts : PreExecRunFacts s tid p) (path : PathState s tid)
    (step : Engine.step P s (.run i) = .next u es) : HoldsResource u tid := by
  rcases wrapper_line_coverage svc svc.listed _ inside with issue | ret | line
  · have setup := facts.syscallSetup _ (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨svc,svc.listed,rfl⟩)) issue
    obtain ⟨run,_,_,_,_,_,registers⟩ := service_issue svc held facts.serviceNumbers
      facts.reporterFd facts.reporterReturn ref image i ready setup issue
    obtain ⟨rfl,rfl⟩ := Step.Result.next.inj (step.symm.trans run)
    let en := Syscall.entryOf (attemptState s i.bits)
    let next := Syscall.pending s tid ref.task i.bits
    have row : next.external.task? tid = some {ref.task with phase := .syscall en} := by
      simp [next,en,Syscall.pending,Syscall.entryOf,task?_setTask]
    have saved : taskResume? next tid = some ⟨true,en.returnPoint.rip.toNat,en.context⟩ := by simp [taskResume?,row]
    have ip : en.returnPoint.rip.toNat = svc.wrapper.sys + 2 := by
      unfold en
      rw [Syscall.entryOf_returnPoint]
      change (s.RIP + 2).toNat = _
      rw [BitVec.toNat_inj.mp (issue.trans (show svc.wrapper.sys = (BitVec.ofNat 64 svc.wrapper.sys).toNat by cases svc <;> rfl))]
      cases svc <;> rfl
    have shape := (by decide +kernel : ∀ svc ∈ childServices, svc.wrapper.sys + 2 ∉ callPcs ∧
      (svc.wrapper.sys + 2 ∈ ChildService.limit.wrapper.pcs → svc.wrapper.sys ∈ ChildService.limit.wrapper.pcs ∧
        ResourceReg (svc.wrapper.sys + 2) = .rsi ∧ ResourceReg svc.wrapper.sys = .rsi)) svc svc.listed
    intro r shown
    cases Option.some.inj (saved.symm.trans shown)
    constructor
    · intro c hit
      change en.returnPoint.rip.toNat = _ at hit
      rw [ip] at hit
      exact (shape.1 (hit ▸ LimitCall.pc_mem c)).elim
    · intro active
      change en.returnPoint.rip.toNat ∈ _ at active
      change en.context.get (ResourceReg en.returnPoint.rip.toNat) ∈ _
      rw [ip] at active ⊢
      obtain ⟨was,atRet,atSys⟩ := shape.2 active
      have keep : en.context.get .rsi = s.regValue .rsi := registers .rsi (by decide) (by decide)
      rw [atRet,keep]
      have prior := old.wrapper (by change s.RIP.toNat ∈ _; rw [issue]; exact was)
      change s.regValue (ResourceReg s.RIP.toNat) ∈ _ at prior
      rwa [issue,atSys] at prior
  · let addr := BitVec.ofNat 64 (svc.wrapper.sys + 2)
    have pc : s.RIP = addr := BitVec.toNat_inj.mp (ret.trans (by cases svc <;> rfl))
    exact ret_row path ref pc (by cases svc <;> decide +kernel) (service_ret_text svc) step
  · obtain ⟨site,found,kind⟩ := Option.map_eq_some_iff.mp line
    subst svc
    obtain ⟨_,run,_,rip,same,eff,_⟩ := wrapper_line_step site held ref (user_execution_lookup ref) image i ready rfl
      (fun _ => facts.reporterFd)
    obtain ⟨rfl,rfl⟩ := Step.Result.next.inj (step.symm.trans run)
    exact of_live (live_frame ref same) (line_resource found rfl i eff rip old)

/-- One instruction of the child's setup. -/
theorem run {s u : KernelState} {tid p j i es} (held : Holds rules tid p (.setup j) s)
    (frame : SetupFrame s tid p) (old : HoldsResource s tid) (ref : KernelData.UserExecution s.external tid)
    (step : Engine.step P s (.run i) = .next u es) : HoldsResource u tid := by
  obtain ⟨base,word⟩ := frame.session _ (resume_live ref)
  have facts := PathState.setup_run_facts frame.path held ref base word frame.saved.dupNumber frame.saved.serviceNumbers
  have image := (frame.path.storage.memory _ (TaskAt.lookup ref.toTaskAt)).1
  have ready := frame.path.cpu.ready ref i
  have now := old _ (resume_live ref)
  rcases held.1.1 _ (resume_live ref) with ⟨_,row,member,hit,_⟩ | ⟨bad,_⟩ | ⟨stage,region⟩
  · obtain ⟨_,_,ran,_,_,_,dest⟩ := fork_dup_run_position held ref (user_execution_lookup ref) image i ready
      (fun pc => ⟨facts.syscallSetup _ List.mem_cons_self (congrArg BitVec.toNat pc),facts.dupNumber pc⟩)
      facts.flagWrite facts.dupPush facts.dupFailure ⟨row,member,hit⟩
    obtain ⟨rfl,rfl⟩ := Step.Result.next.inj (step.symm.trans ran)
    have away := (by decide +kernel : ∀ a ∈ forkDestinations, a ∉ callPcs ∧ a ∉ ChildService.limit.wrapper.pcs)
    exact fun r hr => ResourceRow.inactive (away _ (dest r hr)).1 (away _ (dest r hr)).2
  · cases bad
  · have eq : j = 3 := Fin.ext stage
    subst j
    rcases region with ⟨_,member⟩ | ⟨wrap,listed,_,_,_,⟨_,atPc⟩ | ⟨bad,_⟩⟩
    · exact body held now ref image ready member facts.post step
    · obtain ⟨svc,side,rfl⟩ := wrapper_service .post listed
      exact service svc (j := 3) (by rw [side]; exact held) now ref image ready atPc facts frame.path step
    · cases bad

private theorem born {pre f tid p} (birth : Birth pre f tid p) (fork : PendingForkAt f.before) :
    HoldsResource f.after tid := by
  obtain ⟨call,_,nr,t,row,phase⟩ := birth.2.2.2.1
  obtain ⟨_,was,issued⟩ := pendingSyscall_lookup call
  have pc := (fork _ _ was issued nr).2.1
  intro r shown
  simp only [taskResume?,row,Option.bind_eq_bind,Option.bind_some,phase] at shown
  cases Option.some.inj shown
  apply ResourceRow.inactive
  · change call.entry.returnPoint.rip.toNat ∉ _; rw [pc]; decide +kernel
  · change call.entry.returnPoint.rip.toNat ∉ _; rw [pc]; decide +kernel

private theorem parentRun {h s w u tid i es} (inv : Invariant installed h s w) (mi : MachineInv s)
    (other : tid ≠ pid1) (on : Control.selected s) (step : Engine.step P s (.run i) = .next u es)
    (old : HoldsResource s tid) : HoldsResource u tid := by
  have selected : u.external.current = some pid1 := by
    rcases pid1_run_row_or_syscall inv on step with row | ⟨_,_,_,_,issue⟩
    · exact row.current.trans on.1
    · obtain ⟨_,_,eq,_⟩ := Pid1Prov.measuredSyscall_pending inv on issue.site step
      exact eq ▸ on.1
  have same := (privconst% ProvableZdr.Gate.Proof.Sub.ChildExecPath.WalkParentRun
    ProvableZdr.Gate.Proof.Sub.ChildExecPath.parent_run_task) mi other on.1 selected step
  intro r shown
  apply old r
  cases row : u.external.task? tid with
  | none => simp [taskResume?,row] at shown
  | some t =>
    cases ph : t.phase <;> simp [taskResume?,row,← same,ph,selected,on.1,Ne.symm other] at shown ⊢ <;> exact shown

private theorem stepResource {h s w u d es tid p j} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (other : tid ≠ pid1) (index : outstandingChild h = some tid) (inside : ¬ Outside s tid)
    (held : Holds rules tid p (.setup j) s) (frame : SetupFrame s tid p)
    (plain : ∀ t e code, s.external.task? tid = some t → t.phase ≠ .interrupted e code)
    (old : HoldsResource s tid) (step : Engine.step P s d = .next u es) : Outside u tid ∨ HoldsResource u tid := by
  by_cases kernel : SetupFrame.KernelDecision s d
  · rcases (privconst% ProvableZdr.Gate.Proof.Machine.Extra.ChildSetupWalkSource
      ProvableZdr.Gate.Proof.Sub.ChildExecPath.SetupFrame.kernel_step) frame.path inv src other index inside held step kernel
      Sub.ExecIsolation.CompleteNoGrowthProof.execNoGrowth with outside | path
    · exact .inl outside
    right
    intro r shown
    cases path.context _ shown with
    | saved prior => exact old _ prior
    | completed e v prior => exact (old _ prior).complete v
    | restarted t e code found ph => exact (plain t e code found ph).elim
  have who {id t} (row : s.external.task? id = some t) : id = pid1 ∨ id = tid := by
    have choice := inv.endpoint.refined.lifetime.domain.task id (Std.TreeMap.mem_iff_isSome_getElem?.mpr
      (Option.isSome_of_eq_some row))
    simpa only [index,Option.some.injEq] using choice
  right
  cases d with
  | run i =>
    cases sel : s.external.current with
    | none => simp [Engine.step,sel] at step
    | some id =>
      cases user : s.external.userExecution? id with
      | none => simp [Engine.step,sel,user] at step
      | some ref =>
        rcases who (TaskAt.lookup ref.toTaskAt) with rfl | rfl
        · exact parentRun inv src.machine other (run_selected sel step) step old
        · exact run held frame old ref step
  | schedule t =>
    have sel : s.external.current = some t := Classical.byContradiction kernel
    obtain ⟨rfl,_⟩ := Procs.schedule_current_identity sel step
    exact old
  | network id ev => exact fun r shown => old r ((PeerView.network step tid).saved ▸ shown)
  | resume id ans =>
    obtain ⟨_,_,_,_,_,_,_,found,_⟩ := (KernelFrame.resume src.machine step).trace
    rcases who found with parent | child
    · exact (kernel parent).elim
    · subst id
      exact (setup_no_resume src.machine held (fun eq => inside (fun _ _ => .inl eq)) step).elim
  | reply => exact (kernel trivial).elim
  | trigger _ _ | externalPipeEnd _ | reapExternal _ => exact (show False from KernelFrame.accepted src.machine step).elim

private theorem walkRows {tid p start tail j s} (walk : Walk rules tid p start tail (.setup j) s)
    (initial : HoldsResource start tid)
    (advance : ∀ {xs e rest k}, tail = xs ++ e :: rest → Walk rules tid p start xs (.setup k) e.before →
      Engine.step P e.before e.decision = .next e.after e.events → Outside e.before tid ∨ HoldsResource e.before tid →
      Outside e.after tid ∨ HoldsResource e.after tid) : Outside s tid ∨ HoldsResource s tid := by
  generalize tag : Phase.setup j = ph at walk
  induction walk generalizing j with
  | born held => exact .inr initial
  | @step xs a b e prev edge change _ ih =>
    subst b
    cases a with
    | setup n =>
      apply advance (rest := []) rfl prev edge
      apply ih _ rfl
      intro pre x rest k split prior ran old
      apply advance (rest := rest ++ [e]) _ prior ran old
      simp [split]
    | reporter _ | engine | retired | engineExit | reporterExit | loaderDeath | killed => cases change

/-- Along the actual setup incarnation, a parked prlimit64 at 0x400138 holds
its call's resource number in RSI. -/
theorem atWalk {h s w tid pre f tail p j} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (other : tid ≠ pid1) (spill : ForkWordSrc 0x447a98 0x44e008) (config : ForkWordSrc 0x44e018 pathAddress)
    (kept : PathState.OutsideKept) (cut : h = pre ++ f :: tail) (birth : Birth pre f tid p)
    (live : ∀ n ≤ tail.length, outstandingChild ((pre ++ [f]) ++ tail.take n) = some tid)
    (walk : Walk rules tid p f.after tail (.setup j) s) : Outside s tid ∨ HoldsResource s tid := by
  obtain ⟨⟨_,_⟩,atFork⟩ := (privconst% ProvableZdr.Gate.Proof.Sub.ChildExecPath.Archive
    ProvableZdr.Gate.Proof.Sub.ChildExecPath.source_at_cut) inv src cut
  apply walkRows walk (born birth atFork.extra.pendingFork)
  intro xs e rest k split prior edge old
  have cut' : h = ((pre ++ [f]) ++ xs) ++ e :: rest := by simp [cut,split]
  obtain ⟨⟨_,before⟩,facts⟩ := (privconst% ProvableZdr.Gate.Proof.Sub.ChildExecPath.Archive
    ProvableZdr.Gate.Proof.Sub.ChildExecPath.source_at_cut) inv src cut'
  have stay (n) (bound : n ≤ xs.length) : outstandingChild ((pre ++ [f]) ++ xs.take n) = some tid := by
    simpa only [split,List.take_append_of_le_length bound] using live n (by simp [split]; omega)
  have index : outstandingChild ((pre ++ [f]) ++ xs) = some tid := by simpa using stay xs.length (Nat.le_refl _)
  by_cases outside : Outside e.before tid
  · exact .inl (kept before facts other index edge outside)
  rcases old with bad | saved
  · exact (outside bad).elim
  rcases SetupFrame.along_uninterrupted_of_exec before facts other spill config
    Sub.ExecIsolation.CompleteNoGrowthProof.execNoGrowth kept (by simp) birth stay prior with bad | ⟨frame,plain⟩
  · exact (outside bad).elim
  exact stepResource before facts other index outside prior.last frame plain saved edge

/-- At the wrapper's SYSCALL return the resource sits in RSI, the second argument. -/
theorem HoldsResource.parked {s tid} (held : HoldsResource s tid) (call : KernelData.PendingSyscall s.external tid)
    (ip : call.entry.returnPoint.rip.toNat = 0x400138) :
    (Engine.syscallArguments call.entry.context).arg2 ∈ limitResources := by
  let r : Extra.Resume := ⟨true,call.entry.returnPoint.rip.toNat,call.entry.context⟩
  have saved : taskResume? s tid = some r :=
    (privconst% ProvableZdr.Gate.Proof.Machine.ExtraDefs ProvableZdr.Gate.Proof.Extra.resume_of_pending) call
  have hit : r.pc = 0x400138 := ip
  have mem := (held r saved).wrapper (by rw [hit]; decide +kernel)
  rw [hit] at mem
  exact mem

end ProvableZdr.Gate.Proof.Extra.KernelStop.ReplyCases.LimitResource
