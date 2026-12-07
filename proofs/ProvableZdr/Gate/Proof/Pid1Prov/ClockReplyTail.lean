import ProvableZdr.Gate.Proof.Pid1Prov.ClockDispatch
import ProvableZdr.Gate.Census.Prov.ClockPrelude
import ProvableZdr.Gate.Contracts.CallSetup.WrapperQuietTail
import ProvableZdr.Gate.Contracts.Launch.DeadlinesPrepSyscall
import ProvableZdr.Gate.Contracts.Launch.SyscallEntry

namespace ProvableZdr.Gate.Proof.Pid1Prov
open Spec Spec.Gate LinuxUser LinuxUserProofs CryptoBridge CallSetup Census.Prov

private theorem callerRegs_same {s u} (view : SameProcessView s u) : clockCallerRegisters u = clockCallerRegisters s := by
  calc
    _ = clockCallerRegisters {s with external := u.external} := congrArg clockCallerRegisters view.cpu
    _ = _ := rfl

private theorem quietPrelude {s mid t} (path : DispatcherPath s mid t)
    (source : ∀ e ∈ mid, ∃ h, Control.MachineControl h e.before)
    (solo : Solo pid1 s) (start : s.RIP ∈ clockPrelude.sites ∨ s.RIP = clockPrelude.issue)
    (first : ∀ e ∈ mid, parentInstruction e ≠ some clockPrelude.issue) :
    clockCallerRegisters t = clockCallerRegisters s ∧
    ∀ e ∈ mid, e.call = none ∧ e.after.external.drivers.nsmRequests = e.before.external.drivers.nsmRequests := by
  induction path with
  | nil => simp
  | @cons s d u es rest t step _ _ ih =>
    let e : Edge := ⟨s,d,u,es⟩
    obtain ⟨task,found,user⟩ := solo.user
    have sel : Control.selected s := ⟨solo.current,by simp [found,user,Task.Phase.isUser]⟩
    have next : Solo pid1 u ∧ (u.RIP ∈ clockPrelude.sites ∨ u.RIP = clockPrelude.issue) ∧
        clockCallerRegisters u = clockCallerRegisters s ∧ e.call = none ∧ u.external.drivers.nsmRequests = s.external.drivers.nsmRequests := by
      by_cases run : ∃ i, d = .run i
      · obtain ⟨i,rfl⟩ := run
        have seen : parentInstruction e = some s.RIP := by simp [e,parentInstruction,sel.1,sel.2]
        have pos := start.resolve_right (fun eq => first e List.mem_cons_self (eq ▸ seen))
        obtain ⟨_,inside,cert⟩ := clockPrelude.frame _ pos
        obtain ⟨_,m⟩ := source e List.mem_cons_self
        obtain ⟨rip,_,ext⟩ := cert.frame m sel rfl step
        exact ⟨solo.of_tables (by unfold KernelTables; rw [ext]),rip ▸ inside,clockPrelude_keeps_caller m sel pos step,rfl,congrArg (fun k : KernelData => k.drivers.nsmRequests) ext⟩
      · obtain ⟨view,noCall,ns⟩ := (privconst% ProvableZdr.Gate.Contracts.Launch.DeadlinesForward
          ProvableZdr.Gate.Proof.Launch.nonrun_solo_silent) solo (fun i eq => run ⟨i,eq⟩) step
        exact ⟨view.solo solo,(congrArg (·.RIP) view.cpu).symm ▸ start,callerRegs_same view,noCall,ns⟩
    obtain ⟨regs,silent⟩ := ih (fun a mem => source a (List.mem_cons_of_mem _ mem)) next.1 next.2.1
      (fun a mem => first a (List.mem_cons_of_mem _ mem))
    refine ⟨regs.trans next.2.2.1,?_⟩
    intro x member
    rcases List.mem_cons.mp member with rfl | later
    · exact next.2.2.2
    · exact silent _ later

private theorem clockIssueDomain {h s w i u es task entry} (inv : Invariant installed h s w) (solo : Solo pid1 s)
    (site : s.RIP = 0x400328) (step : Engine.step P s (.run i) = .next u es) :
    u.external.task? pid1 = some task → task.phase = .syscall entry →
    (entry.context.get .r13,entry.context.get .rbp) = clockCallerRegisters s ∧
    VM.OnlyTask u pid1 ∧ VM.NoExternalZombie u.external ∧ u.external.drivers.nsmRequests = s.external.drivers.nsmRequests := by
  intro found phase
  have text_ := (privconst% ProvableZdr.Gate.Contracts.Launch.SyscallEntry ProvableZdr.Gate.Proof.syscall_bytes)
    (pc := 0x400328) (.inr (.inl rfl))
  obtain ⟨call,_,_,_,gpr,only,zombies,_,_,_,ns,_⟩ :=
    (privconst% ProvableZdr.Gate.Contracts.Launch.DeadlinesPrepSyscall ProvableZdr.Gate.Proof.Launch.syscall_enter_prep)
      inv solo site (by decide) (by decide) (by decide +kernel) text_ (by decide +kernel) step
  obtain ⟨_,hit,issued⟩ := pendingSyscall_lookup call
  cases Option.some.inj (found.symm.trans hit)
  cases Task.Phase.syscall.inj (phase.symm.trans issued)
  exact ⟨Prod.ext (gpr 13 (by decide) (by decide) (by decide)) (gpr 5 (by decide) (by decide) (by decide)),only,zombies,ns⟩

private theorem pendingDomain {s t body task entry} (path : DispatcherPath s body t)
    (cur : s.external.current = some pid1) (found : s.external.task? pid1 = some task)
    (phase : task.phase = .syscall entry) (only : VM.OnlyTask s pid1) (zombies : VM.NoExternalZombie s.external)
    (waiting : ∀ e ∈ body, ∀ a, e.decision ≠ .reply a) : VM.OnlyTask t pid1 ∧ VM.NoExternalZombie t.external ∧
    ∀ e ∈ body, e.call = none ∧ e.after.external.drivers.nsmRequests = e.before.external.drivers.nsmRequests := by
  induction path with
  | nil => exact ⟨only,zombies,by simp⟩
  | @cons s d u es rest t step _ _ ih =>
    let e : Edge := ⟨s,d,u,es⟩
    obtain ⟨view,nc,ns⟩ := (privconst% ProvableZdr.Gate.Contracts.Launch.DeadlinesForward
      ProvableZdr.Gate.Proof.Launch.pending_nonreply_silent) cur found phase zombies (waiting e List.mem_cons_self) step
    have atU : u.external.task? pid1 = some task := by simpa only [KernelData.task?,view.tasks] using found
    obtain ⟨single,nz,tail⟩ := ih (view.current.trans cur) atU (fun tid task hit => only tid task
      (by simpa only [KernelData.task?,view.tasks] using hit)) (zombies.of_processes view.processes)
      (fun x mem => waiting x (List.mem_cons_of_mem _ mem))
    exact ⟨single,nz,fun x mem => (List.mem_cons.mp mem).elim (fun eq => eq ▸ ⟨nc,ns⟩) (tail x)⟩

private theorem resumedClockSolo {h s w answers u es} (inv : Invariant installed h s w) (src : SourceFacts h s)
    {call : KernelData.PendingSyscall s.external pid1} (pending : s.external.pendingSyscall? pid1 = some call)
    (nr : Engine.syscallNumber call.entry.context = 228) (back : call.entry.returnPoint.rip = 0x40032a)
    (only : VM.OnlyTask s pid1) (zombies : VM.NoExternalZombie s.external)
    (step : Engine.step P s (.reply answers) = .next u es) : Solo pid1 u ∧
      clockCallerRegisters u = (call.entry.context.get .r13,call.entry.context.get .rbp) := by
  obtain ⟨_,found,ph⟩ := pendingSyscall_lookup call
  obtain ⟨a1,a2⟩ := savedClockArguments inv src ⟨_,found,Or.inl ph⟩ back
  have noNotify := src.extra.prefixRest.noNotify pid1 call.task (Option.get_mem call.present)
  obtain ⟨_,v,nextTime,_,backing,_,_,_,_,state,_,_⟩ := Launch.clock_reply_dispatch inv pending nr a1 a2 noNotify step
  have regs : clockCallerRegisters u = (call.entry.context.get .r13,call.entry.context.get .rbp) := by
    rw [state]
    change ((call.entry.complete v).get .r13,(call.entry.complete v).get .rbp) = _
    apply Prod.ext <;> simp only [SyscallEntry.complete,Machine.ThreadContext.get,Machine.ThreadContext.set] <;>
      exact Vector.getElem_set_ne _ _ (by decide)
  refine ⟨?_,regs⟩
  rw [state]
  refine ⟨call.selected,⟨{call.task with phase := .user},?_,rfl⟩,?_,zombies.of_processes rfl⟩
  · exact (task?_setTask _ _ _ _).trans (ite_eq_left rfl)
  · intro tid task hit
    by_cases eq : tid = pid1
    · exact eq
    · apply only tid task
      change (({s.external with time := nextTime, backing := backing} : KernelData).setTask pid1
        {call.task with phase := .user}).task? tid = some task at hit
      rw [task?_setTask,ite_eq_right (Ne.symm eq)] at hit
      exact hit

/-- Passive decisions preserve the memory that the observer decodes as a timespec. -/
theorem timespec_sameProcessView {s u} (view : SameProcessView s u) (ptr : BitVec 64) :
    timespec u ptr = timespec s ptr := by
  simp only [timespec,memory,KernelData.task?,KernelData.space?,view.tasks,view.spaces,view.backing]

private theorem quietRetPath {s tail t} (path : DispatcherPath s tail t) (solo : Solo pid1 s)
    (idle : ∀ e ∈ tail, parentInstruction e = none) : t.RIP = s.RIP ∧ t.regValue .rax = s.regValue .rax ∧
    clockCallerRegisters t = clockCallerRegisters s ∧ timespec t 0x447bb0 = timespec s 0x447bb0 ∧
    ∀ e ∈ tail, e.call = none ∧ e.after.external.drivers.nsmRequests = e.before.external.drivers.nsmRequests := by
  induction path with
  | nil => exact ⟨rfl,rfl,rfl,rfl,by simp⟩
  | @cons s d u es rest t step _ _ ih =>
    let e : Edge := ⟨s,d,u,es⟩
    obtain ⟨task,found,user⟩ := solo.user
    have sel : Control.selected s := ⟨solo.current,by simp [found,user,Task.Phase.isUser]⟩
    have none := idle e List.mem_cons_self
    have other : ∀ i, d ≠ .run i := by intro i eq; simp [e,parentInstruction,eq,sel.1,sel.2] at none
    obtain ⟨view,noCall,requests⟩ := (privconst% ProvableZdr.Gate.Contracts.Launch.DeadlinesForward
      ProvableZdr.Gate.Proof.Launch.nonrun_solo_silent) solo other step
    obtain ⟨pc,rax,regs,sample,quiet⟩ := ih (view.solo solo) (fun x mem => idle x (List.mem_cons_of_mem _ mem))
    refine ⟨pc.trans (congrArg (·.RIP) view.cpu),rax.trans (congrArg (·.regValue .rax) view.cpu),
      regs.trans (callerRegs_same view),sample.trans (timespec_sameProcessView view _),?_⟩
    intro x mem
    exact (List.mem_cons.mp mem).elim (fun eq => eq ▸ ⟨noCall,requests⟩) (quiet x)

/-- The exact Linux observation for the measured clock and its physical result. -/
def ClockReplyValue (e : Edge) (v : BitVec 64) : Prop :=
  ∃ call : KernelData.PendingSyscall e.before.external pid1, ∃ answers,
    e.decision = .reply answers ∧ e.before.external.pendingSyscall? pid1 = some call ∧
    (Engine.syscallArguments call.entry.context).arg1 = 1 ∧ (Engine.syscallArguments call.entry.context).arg2 = 0x447bb0 ∧
    e.events = [] ∧ e.call = some ⟨pid1,228,Engine.syscallArguments call.entry.context,some v.toInt⟩ ∧
    e.after.external.drivers.nsmRequests = e.before.external.drivers.nsmRequests

/-- After the first clock reply, only passive kernel steps can occur before this
frame's RET. It therefore reads the same RAX that Linux put in the observed reply. -/
theorem clockFrameWithCaller_before_matchedRet {start body finish f}
    (path : DispatcherPath start body finish) (span : FrameInterval body [])
    (sources : ∀ x ∈ body, ∃ h w, Invariant installed h x.before w ∧ SourceFacts h x.before)
    (solo : Solo pid1 start) (entryPC : start.RIP = clockPrelude.entry)
    (first : FirstWrapperReply clockPrelude f body finish) :
    clockCallerRegisters finish = clockCallerRegisters start ∧
    ∃ before reply rest v, body = before ++ reply :: rest ∧
      (∀ e ∈ before, e.call = none ∧ e.after.external.drivers.nsmRequests = e.before.external.drivers.nsmRequests) ∧ ClockReplyValue reply v ∧
      (v = 0 ∨ v = Syscalls.Errno.EFAULT.result) ∧ finish.regValue .rax = v ∧ finish.RIP = 0x40032a ∧
      timespec finish 0x447bb0 = timespec reply.after 0x447bb0 ∧
      ∀ e ∈ rest, e.call = none ∧ e.after.external.drivers.nsmRequests = e.before.external.drivers.nsmRequests := by
  obtain ⟨setup,issue,delay,reply,rest,answers,task,entry,split,early,record,cur,found,_,waiting,decision,
    current,look,ph,_,nr,back,_,step,suffix⟩ := first
  have parts : body = setup ++ issue :: (delay ++ reply :: rest) := by simpa using split
  have whole := parts ▸ path
  obtain ⟨setupPath,issueRun,following⟩ := (privconst% ProvableZdr.Gate.Contracts.CallSetup.WrapperQuietPrefix
    ProvableZdr.Gate.Proof.CallSetup.split_path) (pre := setup) (e := issue) whole
  obtain ⟨delayPath,_,_⟩ := (privconst% ProvableZdr.Gate.Contracts.CallSetup.WrapperQuietPrefix
    ProvableZdr.Gate.Proof.CallSetup.split_path) (pre := delay) (e := reply) following
  have machine (e : Edge) (mem : e ∈ body) : ∃ h, Control.MachineControl h e.before := by
    obtain ⟨h,_,prior,_⟩ := sources e mem
    exact ⟨h,prior.endpoint.refined.machine⟩
  have atIssue := (wrapper_before_issue clockPrelude setupPath (fun x mem => machine x
    (parts ▸ List.mem_append_left _ mem)) solo (.inl (entryPC ▸ clockPrelude.begins)) early).1
  obtain ⟨_,_,prior,_⟩ := sources issue (by simp [parts])
  obtain ⟨i,chosen,_,pc⟩ := parentInstruction_source record
  obtain ⟨issuedRegs,single,nz,issueNs⟩ := clockIssueDomain prior atIssue pc (chosen ▸ issueRun) found ph
  obtain ⟨only,zombies,quietDelay⟩ := pendingDomain delayPath cur found ph single nz waiting
  obtain ⟨_,_,prior,archive⟩ := sources reply (by simp [parts])
  obtain ⟨call,pending,_,ent⟩ := pendingSyscall?_of current look ph
  have num : Engine.syscallNumber call.entry.context = 228 := ent ▸ nr
  have retPC : call.entry.returnPoint.rip = 0x40032a := ent ▸ back
  obtain ⟨resumed,restored⟩ := resumedClockSolo prior archive pending num retPC only zombies step
  obtain ⟨v,status,rax,ip,empty,observed,nsm⟩ := clockDispatch_of_source prior archive pending num retPC step
  have clear : ∀ pc ∈ clockPrelude.issue :: clockPrelude.sites, gateKeepsFrames pc.toNat = true :=
    fun pc mem => List.all_eq_true.mp (by decide +kernel :
      ((clockPrelude.issue :: clockPrelude.sites).map BitVec.toNat).all gateKeepsFrames = true) _ (List.mem_map_of_mem mem)
  have untouched := wrapper_prefix_no_younger clockPrelude path split machine solo entryPC clear early record cur found ph waiting decision
  let before := setup ++ issue :: delay
  have cut : body = (before ++ [reply]) ++ rest := by simp [before,parts]
  have idle := matched_ret_tail_idle span cut suffix (by simpa [before] using untouched)
    (fun x mem => machine x (cut ▸ List.mem_append_right _ mem)) resumed (ip ▸ clockPrelude.retSite)
  obtain ⟨loc,same,keptRegs,sample,silent⟩ := quietRetPath suffix resumed idle
  obtain ⟨a1,a2⟩ := savedClockArguments prior archive ⟨_,look,Or.inl (ent ▸ ph)⟩ retPC
  obtain ⟨setupRegs,preQuiet⟩ := quietPrelude setupPath (fun x mem => machine x
    (parts ▸ List.mem_append_left _ mem)) solo (.inl (entryPC ▸ clockPrelude.begins)) early
  have quiet : ∀ e ∈ before, e.call = none ∧ e.after.external.drivers.nsmRequests = e.before.external.drivers.nsmRequests := by
    intro e mem
    rcases List.mem_append.mp mem with setupStep | later
    · exact preQuiet e setupStep
    rcases List.mem_cons.mp later with rfl | afterIssue
    · exact ⟨by change (Edge.mk e.before e.decision e.after e.events).call = none; rw [chosen]; rfl,issueNs⟩
    · exact quietDelay e afterIssue
  rw [ent] at restored
  refine ⟨keptRegs.trans (restored.trans (issuedRegs.trans setupRegs)),before,reply,rest,v,by simpa using cut,quiet,⟨call,answers,decision,pending,a1,a2,empty,?_,nsm⟩,status,
    same.trans rax,loc.trans ip,sample,silent⟩
  change (Edge.mk reply.before reply.decision reply.after reply.events).call = _
  rw [decision]; exact observed

end ProvableZdr.Gate.Proof.Pid1Prov
