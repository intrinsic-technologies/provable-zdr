import ProvableZdr.Gate.Proof.Sub.HandlerWalks.ReadReply
import ProvableZdr.Gate.Proof.Sub.HandlerWalks.PipeRetry
import ProvableZdr.Gate.Proof.Machine.Extra.WaitFormation
import ProvableZdr.Gate.Proof.ReadMachineHistory
import ProvableZdr.Gate.Proof.Sub.HandlerWalks.PassiveWait

namespace ProvableZdr.Gate.Proof.Sub.HandlerWalks
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls
open LinuxUser.Syscalls.Files Contracts Wire Pid1OpenSites.Launch
open Extra.KernelStop (WaitInstalled)

/-- A blocking scalar read has checked the caller's entire buffer and stored its capped length. -/
structure CheckedPipeWait (args : RawArguments) (wait : Wait) : Prop where
  scalar : ∃ file, wait = .pipeRead file args.arg2 (min args.arg3.toNat maxRwCount)
  range : args.arg2.toNat + args.arg3.toNat ≤ AddressSpace.userAddressLimit

def LaunchReadWaitIterator : Prop :=
  ∀ {h s w t entry wait}, Invariant installed h s w → MachineInv s → siteAt h s = .launch →
    s.external.task? pid1 = some t → t.phase = .blocked entry wait → Engine.syscallNumber entry.context = 0 →
    CheckedPipeWait (Engine.syscallArguments entry.context) wait

private theorem initial_pipe_wait (file opened id) (addr count : BitVec 64) :
    WaitInstalled (fun w => w = .pipeRead file addr (min count.toNat maxRwCount)) (Pipe.read file opened id addr count) := by
  let n := min count.toNat maxRwCount
  let bs : List UserBuffer := [⟨addr.toNat,n⟩]
  have pass : WaitInstalled (fun w => w = .pipeRead file addr (min count.toNat maxRwCount))
      ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.readPass) file opened id bs n true) := by
    apply WaitInstalled.widen ((privconst% ProvableZdr.Gate.Proof.Machine.Extra.WaitFormation
    ProvableZdr.Gate.Proof.Extra.KernelStop.pipe_pass_installs) file opened id bs n true)
    intro w eq
    change w = .pipeRead file (BitVec.ofNat 64 addr.toNat) n at eq
    simpa only [BitVec.ofNat_toNat,BitVec.setWidth_eq] using eq
  unfold Pipe.read
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Pipe `LinuxUser.Syscalls.Pipe.readIterator))))
  repeat' (try dsimp only) <;> first
    | exact pass
    | with_reducible apply WaitInstalled.impossible (BlockEntry.NeverBlocks.returns _)
    | with_reducible refine WaitInstalled.bind (fun _ => ?_)
    | split

private theorem read_body_wait {ctx last : Context} (raw : RawArguments)
    (pipe : Nsm.PipeFd (raw.arg1.setWidth 32).toNat ctx.kernel) (selected : ctx.kernel.current = some pid1)
    (body : (Read.execute (.decode raw)).run ctx = .ok (.blocked,last)) :
    ∃ t en w, last.kernel.task? pid1 = some t ∧ t.phase = .blocked en w ∧ CheckedPipeWait raw w := by
  unfold Read.execute at body
  have tail := Transfers.run_get_bind body
  dsimp only at tail
  obtain ⟨table,c1,tableRun,tail⟩ := Attempt.run_bind_ok tail
  obtain ⟨rfl,tableAt⟩ := Transfers.run_getFileTable tableRun
  obtain ⟨space,c2,spaceRun,tail⟩ := Attempt.run_bind_ok tail
  obtain ⟨choice,c3,fdRun,tail⟩ := Attempt.run_bind_ok tail
  have kernel := (Walk.Reads.descriptor _ _ _ fdRun).trans (Walk.Reads.space spaceRun)
  cases choice with
  | none => cases tail
  | some d =>
    have fd := Transfers.run_descriptorContext fdRun
    obtain ⟨p,target⟩ := pipe table d.entry d.openFile tableAt (fd ▸ d.descriptorPresent) d.openFilePresent
    dsimp only at tail
    obtain ⟨check,mid,test,method⟩ := Attempt.run_bind_ok tail
    have same := (Transfers.checkedRead _ _ _ _ test).trans kernel
    cases check with
    | error err => cases method
    | ok access =>
      have range := access.2
      simp only [AddressSpace.isUserRange,Bool.and_eq_true,decide_eq_true_eq] at range
      dsimp only [Read.Arguments.decode] at range
      change (FileOperations.read d space raw.arg2 raw.arg3 access).run mid = .ok (.blocked,last) at method
      unfold FileOperations.read at method
      split at method <;> first
        | (rename_i alternative; rw [target] at alternative; contradiction)
        | contradiction
        | skip
      obtain ⟨tid,t,en,w,cur,found,phase,shape⟩ := initial_pipe_wait _ _ _ _ _ method
      obtain ⟨_,_,_,_,_,_,_,_,update⟩ := ChildFds.pipe_read_parked _ _ _ _ _ method
      have current : last.kernel.current = some pid1 := by rw [update]; exact same ▸ selected
      cases Option.some.inj (cur.symm.trans current)
      exact ⟨t,en,w,found,phase,⟨⟨_,shape⟩,by omega⟩⟩

private theorem entry_cast {k : KernelData} {x y : Tid} (r : k.PendingSyscall x) (eq : x = y) :
    (eq ▸ r : k.PendingSyscall y).entry = r.entry := by cases eq; rfl

theorem read_reply_iterator {h s w answers u es c t en wait} (inv : Invariant installed h s w)
    (mi : MachineInv s) (site : siteAt h s = .launch) (step : Engine.step P s (.reply answers) = .next u es)
    (call : (Edge.mk s (.reply answers) u es).call = some c) (who : c.tid = pid1) (nr : c.nr = 0)
    (active : LaunchActive) (marker : MarkerReadSite) (output : OutputReadSite)
    (found : u.external.task? pid1 = some t) (phase : t.phase = .blocked en wait) :
    CheckedPipeWait (Engine.syscallArguments en.context) wait := by
  obtain ⟨_,_,saved,_,_⟩ := saved_of_call site call who
  obtain ⟨i,q,atQ⟩ := active inv saved
  have cs : CallStep h ⟨s,.reply answers,u,es⟩ c i q := ⟨call,who,atQ⟩
  obtain ⟨f,id,file,kind⟩ := (readSiteFacts inv site cs nr marker output).file
  obtain ⟨r,raw,finish⟩ := Files.pid1_dispatch inv.endpoint.pid1Process step call who
  obtain ⟨ref,pending,num,args,_⟩ := Attempt.call_reply rfl call
  have typed : Syscalls.execute s.external (Engine.syscallNumber ref.entry.context)
      (Engine.syscallArguments ref.entry.context) answers (Engine.cpuInfo P) = .ok r := by
    simpa only [num,args,BitVec.ofNat_toNat,BitVec.setWidth_eq] using raw
  have init := (Fields.Pid1.replyHandler_transfer inv mi ref pending (by rw [← num,nr]; decide) typed).1
  rw [nr] at raw
  have pipe := pipeFd_of_reply_file ref file kind
  have parent : KernelData.PendingSyscall s.external pid1 := who ▸ ref
  have targets := KernelFrame.callerTargets mi parent
  have ready := Files.DeliveryReady.of_process inv.endpoint.pid1Process mi.defaultActions
  obtain ⟨_,restore,exec⟩ := Handlers.read ready mi.sockets targets raw
  cases how : r.outcome with
  | returns v =>
    have user := (Cleanup.completed_reply_value how (fun _ atId => init.quiet.not_pending atId) finish).1
    simp [found,phase] at user
  | blocked =>
    obtain ⟨start,last,⟨tables,pipes⟩,body,kernel⟩ := blocked_catalog_body_at
      (op := fun a => Read.execute (.decode a)) (Nsm.PipeFd (c.args.arg1.setWidth 32).toNat) pipe
      (fun k id n len reg hit old => by unfold StackGrowth.grow; split <;> exact old) rfl raw how
    obtain ⟨b,entry,reason,got,ph,checked⟩ :=
      read_body_wait c.args pipes (tables.current.trans (ref.selected.trans (congrArg some who))) body
    have gotR : r.kernel.task? pid1 = some b := kernel ▸ got
    have obs := ((privconst% ProvableZdr.Gate.Contracts.Wire.ReadReply ProvableZdr.Gate.Contracts.Wire.block_observed)
      how gotR ph finish).1
    have eq : Task.Phase.blocked en wait = .blocked entry reason := by simpa [found,phase] using obs
    obtain ⟨rfl,rfl⟩ := Task.Phase.blocked.inj eq
    obtain ⟨_,_,lookup,old⟩ := (privconst% ProvableZdr.Gate.Proof.Machine.ParentReadFirst
      ProvableZdr.Gate.Proof.read_parked_phase) parent targets mi.sockets raw how
    cases Option.some.inj (lookup.symm.trans gotR)
    have entryEq := (Task.Phase.blocked.inj (old.symm.trans ph)).1
    have parentEntry : parent.entry = ref.entry := entry_cast ref who
    rwa [← entryEq,parentEntry,← args]
  | exits => exact ((read_dispatch_copy pipe inv.endpoint.noKvm raw).1 how).elim
  | restores ctx fp => exact (restore ctx fp how).elim
  | executes ep sp => exact (exec ep sp how).elim

private theorem scalar_retry_frame {h s w a u es task en file addr n}
    (inv : Invariant installed h s w) (found : s.external.task? pid1 = some task)
    (phase : task.phase = .blocked en (.pipeRead file addr n))
    (step : Engine.step P s (.resume pid1 a) = .next u es) :
    PipeRetryFrame s.external task en (.pipeRead file addr n) file [⟨addr.toNat,n⟩] n u.external :=
  (pipe_retry_frame inv found phase (file := file) (buffers := [⟨addr.toNat,n⟩])
    (count := n) rfl trivial (fun _ => rfl) step).2.2

private theorem reblock_same {s u : KernelState} {task en file addr n next entry wait}
    (frame : PipeRetryFrame s.external task en (.pipeRead file addr n) file [⟨addr.toNat,n⟩] n u.external)
    (atSource : s.external.task? pid1 = some task) (old : task.phase = .blocked en (.pipeRead file addr n))
    (ctx : Coverage.CtxFrame s u) (found : u.external.task? pid1 = some next)
    (phase : next.phase = .blocked entry wait) :
    entry = en ∧ wait = .pipeRead file addr n := by
  obtain ⟨b,got,pending | ⟨prev,was⟩ | ⟨code,intr⟩⟩ := carried_before_block ctx found phase
  all_goals cases Option.some.inj (atSource.symm.trans got)
  · rw [old] at pending; contradiction
  · refine ⟨(Task.Phase.blocked.inj (was.symm.trans old)).1,?_⟩
    obtain @⟨grown,start,mid,out,committed,grew,kernel,body,current,record,tasks,spaces⟩ := frame
    cases record with
    | returns tid b v sel got =>
      cases Option.some.inj (sel.symm.trans current)
      have row : u.external.task? pid1 = some (Resume.returnedTask b en (.pipeRead file addr n) v) := by
        change u.external.tasks.get? pid1 = _
        rw [tasks]
        exact (task?_setTask _ _ _ _).trans (ite_eq_left rfl)
      cases Option.some.inj (row.symm.trans found)
      simp only [Resume.returnedTask] at phase
      split at phase <;> contradiction
    | blocked b e reason got saved =>
      have source : mid.kernel.task? pid1 = some next := by
        simpa only [KernelData.task?,← tasks] using found
      obtain ⟨f,id,_,_,pass⟩ := pipe_from_run body
      obtain ⟨tid,t,e',w,atTid,atT,ph,shape⟩ := (privconst% ProvableZdr.Gate.Proof.Machine.Extra.WaitFormation
        ProvableZdr.Gate.Proof.Extra.KernelStop.pipe_pass_installs) file f id [⟨addr.toNat,n⟩] n false pass
      cases Option.some.inj (atTid.symm.trans current)
      cases Option.some.inj (atT.symm.trans source)
      have same := (Task.Phase.blocked.inj (phase.symm.trans ph)).2
      change w = .pipeRead file (BitVec.ofNat 64 addr.toNat) n at shape
      simpa only [BitVec.ofNat_toNat,BitVec.setWidth_eq] using same.trans shape
    | exits => rcases pipe_resume_shape _ _ _ body with ⟨_,eq⟩ | eq <;> contradiction
  · rw [old] at intr; contradiction

/-- The read-history induction needs equality of the blocked reason across other tasks' calls. -/
private theorem read_peers (hiddenFrame : ChildStepHiddenParentFrame)
    {h s w d u es t entry wait} (inv : Invariant installed h s w) (mi : MachineInv s)
    (step : Engine.step P s d = .next u es) (found : u.external.task? pid1 = some t)
    (phase : t.phase = .blocked entry wait) (zero : Engine.syscallNumber entry.context = 0)
    (missed : ∀ c, (Edge.mk s d u es).call = some c → c.tid = pid1 → c.nr ≠ 0) :
    ∃ old, s.external.task? pid1 = some old ∧ old.phase = .blocked entry wait := by
  apply passive_wait_before hiddenFrame inv mi step found phase
  · rintro a rfl current
    obtain ⟨c,call,parent,nr⟩ := blocked_read_parent_reply mi current (Pid1Phase.reply inv mi step) found phase zero
    exact missed c call parent nr
  · rintro a rfl
    obtain ⟨c,call,parent,nr⟩ := blocked_read_parent_resume (Pid1Phase.resume inv mi step) step found phase zero
    exact missed c call parent nr

/-- Trace the launch read's checked scalar iterator from its issuing reply, across retries and
other decisions. The launch site is needed only to identify the descriptor at the first read. -/
theorem launchReadWaitIterator_of
    (machine : ∀ {h s w}, Invariant installed h s w → MachineInv s)
    (hiddenFrame : ChildStepHiddenParentFrame)
    (active : LaunchActive) (marker : MarkerReadSite) (output : OutputReadSite) : LaunchReadWaitIterator := by
  let checked (h : List Edge) (s : KernelState) := ∀ {t entry wait}, siteAt h s = .launch →
    s.external.task? pid1 = some t → t.phase = .blocked entry wait → Engine.syscallNumber entry.context = 0 →
    CheckedPipeWait (Engine.syscallArguments entry.context) wait
  have trace {h s w} (inv : Invariant installed h s w) : checked h s := by
    induction inv.reached generalizing w with
    | boot ok loaded =>
      intro t entry wait _ found phase
      obtain ⟨task,lookup,user⟩ := (boot_pid1_process loaded).2
      cases Option.some.inj (lookup.symm.trans found)
      rw [phase] at user
      contradiction
    | @snoc h s d u es reach step ih =>
      let e := Edge.mk s d u es
      obtain ⟨cursor,arch⟩ := inv.prefix h.length e (by simp [e])
      have source : Invariant installed h s cursor := by simpa [e] using arch
      have mi := machine source
      intro t entry wait site found phase zero
      have clear : enterSite u = none := by simp [enterSite,found,phase,Task.Phase.isUser]
      have before : siteAt h s = .launch := by simpa [siteAt,clear,List.foldl_append] using site
      by_cases observed : ∃ c, e.call = some c ∧ c.tid = pid1 ∧ c.nr = 0
      · obtain ⟨c,call,pid,nr⟩ := observed
        cases d with
        | reply a => exact read_reply_iterator source mi before step call pid nr active marker output found phase
        | resume tid a =>
          obtain ⟨who,prior,en,old,lookup,blocked,num,_,_⟩ := Attempt.call_resume rfl call
          cases who.symm.trans pid
          have read : Engine.syscallNumber en.context = 0 := BitVec.eq_of_toNat_eq (num.symm.trans nr)
          have first := ih source before lookup blocked read
          obtain ⟨file,rfl⟩ := first.scalar
          have frame := scalar_retry_frame source lookup blocked step
          obtain ⟨rfl,rfl⟩ := reblock_same frame lookup blocked (Pid1Phase.resume source mi step) found phase
          exact first
        | _ => cases call
      · obtain ⟨_,lookup,old⟩ := read_peers hiddenFrame source mi step found phase zero
          (fun c got who nr => observed ⟨c,got,who,nr⟩)
        exact ih source before lookup old zero
  intro h s w t entry wait inv _ site found phase zero
  exact trace inv site found phase zero

/-- A successful retry reads back the actual scalar copy, even when a fault caused the pipe
to return a shorter prefix than requested. -/
theorem readResumeCopy_of_iterator (iterator : LaunchReadWaitIterator) : ReadResumeCopy := by
  intro h s w u es answers c i q n inv mi site step cs nr pipe result positive
  obtain ⟨who,task,en,old,found,phase,num,args,observed⟩ := Attempt.call_resume rfl cs.call
  have zero : Engine.syscallNumber en.context = 0 := BitVec.eq_of_toNat_eq (num.symm.trans nr)
  have checked := iterator inv mi site found phase zero
  obtain ⟨file,eq⟩ := checked.scalar
  rw [← args] at eq
  have range : c.args.arg2.toNat + c.args.arg3.toNat ≤ AddressSpace.userAddressLimit := args ▸ checked.range
  subst old
  obtain @⟨grown,start,mid,out,committed,grew,kernel,body,current,record,tasks,spaces⟩ :=
    scalar_retry_frame inv found phase step
  have seen : (Attempt.callValue u pid1).map BitVec.toInt = some n := by simpa only [cs.tid] using observed.symm.trans result
  cases record with
  | returns tid b v selected got =>
    cases Option.some.inj (selected.symm.trans current)
    let wait := Wait.pipeRead file c.args.arg2 (min c.args.arg3.toNat maxRwCount)
    have after : u.external.task? pid1 = some (Resume.returnedTask b en wait v) := by
      change u.external.tasks.get? pid1 = _
      rw [tasks]
      exact (task?_setTask _ _ _ _).trans (ite_eq_left rfl)
    cases code : Errno.restartCode? v with
    | some code => simp [Attempt.callValue,after,Resume.returnedTask,code] at seen
    | none =>
      have value : v.toInt = n := by
        simpa [Attempt.callValue,after,Resume.returnedTask,code,SyscallEntry.complete,
          Machine.ThreadContext.set,Machine.ThreadContext.get] using seen
      have pos : 0 < v.toInt := value ▸ positive
      have fits : min c.args.arg3.toNat maxRwCount ≤ c.args.arg3.toNat := Nat.min_le_left _ _
      have small : min c.args.arg3.toNat maxRwCount < 2^63 := Nat.lt_of_le_of_lt (Nat.min_le_right _ _) (by decide)
      obtain ⟨opened,id,_,_,pass⟩ := pipe_from_run body
      obtain ⟨⟨bound,back⟩,kept,_⟩ := pass_readback (addr := c.args.arg2) pos small (by omega) pass
      have present : start.kernel.currentTask? = some b := by
        have selected : start.kernel.current = some pid1 := kernel ▸ rfl
        simpa only [KernelData.currentTask?,selected,Option.bind_some,KernelData.task?,← kept] using got
      have readable := back b present
      have all (i) (hi : i < v.toInt.toNat) : MappedRead u.external b.space ((c.args.arg2.toNat+i)/BackingStore.pageSize) := by
        simpa only [MappedRead,KernelData.space?,spaces] using readable i hi
      obtain ⟨sp,lookup,_⟩ := all 0 (by omega)
      have memory : ∃ bs, Spec.Gate.memory u pid1 c.args.arg2.toNat v.toInt.toNat = some bs ∧ bs.size = v.toInt.toNat := by
        apply memory_of_readable_pages after lookup
        intro i hi
        obtain ⟨sp',look,ok⟩ := all i hi
        cases Option.some.inj (look.symm.trans lookup)
        exact ⟨by unfold AddressSpace.isUserAddress; simp only [decide_eq_true_eq]; omega,ok⟩
      obtain ⟨bs,read,size⟩ := memory
      refine ⟨bs,?_,by omega⟩
      simpa [returnedBytes,result,cs.tid,show 0 ≤ n by omega,guard,value] using read
  | blocked b entry wait got saved =>
    have after : u.external.task? pid1 = some b := by
      simpa only [KernelData.currentTask?,current,Option.bind_some,KernelData.task?,tasks] using got
    simp [Attempt.callValue,after,saved] at seen
  | exits => rcases pipe_resume_shape _ _ _ body with ⟨_,eq⟩ | eq <;> contradiction

end ProvableZdr.Gate.Proof.Sub.HandlerWalks
