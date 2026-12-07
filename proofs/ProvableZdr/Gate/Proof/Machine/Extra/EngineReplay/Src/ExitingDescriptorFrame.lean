import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.SinkReplies
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.ExitWorkReply
import ProvableZdr.Gate.Proof.Sub.CatalogFrames.KeptSlow
import ProvableZdr.Gate.Proof.Sub.CatalogFrames.KeptWait
import ProvableZdr.Gate.Proof.Sub.ChildExecPath.ParentTime
import ProvableZdr.Gate.Proof.Sub.ChildExecPath.ParentWait
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.ParentKillLate
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.ParentWait
import ProvableZdr.Gate.Proof.Sub.ChildExecPath.WalkParentRun
import ProvableZdr.Gate.Proof.Machine.BlockedSession
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Run
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.ExitStdin
import ProvableZdr.Gate.Proof.Machine.Extra.ChildNetwork
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.SwitchExit

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay.Src
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs

structure ExitingDescriptorFrame (s u : KernelState) (tid : Tid) : Prop where
  stdin : ∀ f pipe, descriptorFile? s tid 0 = some f → f.target = .pipe pipe →
    descriptorFile? u tid 0 = some f
  image : childExecutable u tid = childExecutable s tid
  work : (u.external.task? tid).bind Task.exitWork = (s.external.task? tid).bind Task.exitWork

namespace ExitingDescriptorFrame

theorem ofPeerView {s u tid} (v : ChildTrack.PeerView s u tid) : ExitingDescriptorFrame s u tid := by
  refine ⟨?_,v.image,by rw [v.task]⟩
  intro f pipe before target
  simp only [descriptorFile?,Option.bind_eq_bind,Option.bind_eq_some_iff] at before ⊢
  obtain ⟨t,row,tab,table,entry,slot,opened⟩ := before
  exact ⟨t,v.task.trans row,tab,(v.table _).trans table,entry,slot,v.pipe _ _ _ opened target⟩

theorem ofTables {s u : KernelState} {tid : Tid}
    (task : u.external.task? tid = s.external.task? tid)
    (image : childExecutable u tid = childExecutable s tid)
    (tables : u.external.fileTables = s.external.fileTables)
    (files : u.external.openFiles = s.external.openFiles) : ExitingDescriptorFrame s u tid := by
  refine ⟨?_,image,by rw [task]⟩
  intro f pipe before _
  simpa only [descriptorFile?,task,KernelData.fileTable?,tables,files] using before

theorem network {s u id event es tid} (step : Engine.step P s (.network id event) = .next u es) :
    ExitingDescriptorFrame s u tid := ofPeerView (ChildTrack.PeerView.network step tid)

theorem scheduleAway {s u tid t work es} (mi : MachineInv s) (selected : s.external.current = some tid)
    (found : s.external.task? tid = some t) (phase : t.phase = .exiting work) (other : tid ≠ pid1)
    (step : Engine.step P s (.schedule pid1) = .next u es) : ExitingDescriptorFrame s u tid := by
  obtain ⟨pt,row,proc,_,_⟩ := mi.pid1.pid1Process.task
  obtain ⟨g,gr,alive,_,_⟩ := mi.pid1.pid1Process.group
  have group : (s.external.process? pt.process).bind (·.groupExit) = none := by rw [proc,gr]; simp [alive]
  obtain ⟨_,ctx,_,rfl⟩ := schedule_from_exiting selected found phase other row (mi.pid1.settled pt row).phase
    (mi.pid1.pid1Quiet.not_pending row) (mi.pid1.settled pt row).notify group step
  have keep : (KernelData.setTask {s.external with current := some pid1} pid1 {pt with phase := .user}).task? tid =
      s.external.task? tid := by rw [task?_setTask,ite_eq_right (Ne.symm other)]; rfl
  apply ofTables
  · exact keep
  · unfold childExecutable
    rw [show _ = s.external.task? tid from keep]
    rfl
  · rfl
  · rfl

theorem scheduleBack {h s w u tid t work es} (inv : Invariant installed h s w)
    (src : SourceFacts h s) (away : s.external.current ≠ some tid)
    (found : s.external.task? tid = some t) (phase : t.phase = .exiting work)
    (step : Engine.step P s (.schedule tid) = .next u es) : ExitingDescriptorFrame s u tid := by
  obtain ⟨_,_,_,k,out,ext⟩ := switchBackFrame inv src away found phase step
  have task : u.external.task? tid = s.external.task? tid := by
    rw [ext]; change k.task? tid = _
    rcases out.task? tid with ⟨kept,_⟩ | ⟨_,cur,_⟩
    · exact kept
    · exact (away cur).elim
  apply ofTables task
  · unfold childExecutable
    rw [task]
    rw [ext]; cases out <;> rfl
  · rw [ext]; cases out <;> rfl
  · rw [ext]; cases out <;> rfl

theorem parentRun {h s w u tid i es} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (other : tid ≠ pid1) (old : s.external.current = some pid1)
    (step : Engine.step P s (.run i) = .next u es) : ExitingDescriptorFrame s u tid := by
  have parent := run_selected old step
  have now : u.external.current = some pid1 := by
    rcases Census.pid1_run_row_or_syscall inv parent step with row | ⟨_,_,_,_,issued⟩
    · exact row.current.trans old
    · obtain ⟨_,_,eq,_⟩ := Pid1Prov.measuredSyscall_pending inv parent issued.site step
      exact eq ▸ old
  have task := (privconst% ProvableZdr.Gate.Proof.Sub.ChildExecPath.WalkParentRun
    ProvableZdr.Gate.Proof.Sub.ChildExecPath.parent_run_task) src.machine other old now step
  apply ofTables task
  · unfold childExecutable
    rw [task]
    cases found : s.external.task? tid with
    | none => rfl
    | some t =>
      rcases (KernelFrame.run src.machine step).tasks with kept | ⟨id,mid,caller,e,_,kept,_,eq⟩
      · exact kept.exe t.space
      · change (u.external.space? t.space).bind _ = _
        rw [eq]
        exact kept.exe t.space
  · exact Pid1BlockedSessionDescriptor.run_fileTables src.machine step
  · rcases Files.run_relation_or_trapped (fun k u => u.pipes = k.pipes ∧ u.openFiles = k.openFiles)
      (fun _ t h =>
        have kept := (privconst% ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Run
          ProvableZdr.Gate.Proof.Extra.EngineReplay.attemptPipes) pid1 t h
        ⟨kept.1,kept.2.1⟩)
      (fun _ _ eq => eq) step with keep | ⟨_,caller,_,_,ref,_,_,ran,_,fatal⟩
    · exact keep.2
    · obtain ⟨_,_,_,_,ext⟩ := accepted_trap_groupExit src.machine caller ran ref fatal.2
      have idle : u.external.current = none := ext ▸ rfl
      cases idle.symm.trans now

theorem parentResume {h s w u tid t answers es} (inv : Invariant installed h s w)
    (src : SourceFacts h s) (other : tid ≠ pid1) (found : s.external.task? tid = some t)
    (step : Engine.step P s (.resume pid1 answers) = .next u es) : ExitingDescriptorFrame s u tid := by
  obtain ⟨_,_,pt,entry,wait,_,_,row,blocked,_⟩ := (KernelFrame.resume src.machine step).trace
  have finish (p : Task) (τ) (shape : u.external =
      {s.external with tasks := s.external.tasks.insert pid1 p, time := τ}) :
      ExitingDescriptorFrame s u tid := by
    have keep : u.external.task? tid = s.external.task? tid := by
      rw [shape]; change (s.external.setTask pid1 p).task? tid = _
      rw [task?_setTask,ite_eq_right (Ne.symm other)]
    apply ofTables
    · exact keep
    · unfold childExecutable
      rw [keep,shape]; rfl
    · rw [shape]
    · rw [shape]
  rcases Sub.ChildReadEnds.ForkSlot.pid1ChildWaits inv src other found row blocked with ⟨timer,rfl⟩ | ⟨tg,a,us,rfl⟩
  · obtain ⟨time,kernel,_⟩ := Contracts.Reply.release_sleep_kernel inv rfl row blocked
      (pid1_resume_off_cpu row blocked step) step
    exact finish _ time kernel
  · obtain ⟨next,_,scan⟩ := pid1WaitScan src other found row blocked step
    exact finish _ _ (congrArg (·.external) (scan_shape row scan step).1)

theorem parentClose {h s tid t answers r es u} (src : SourceFacts h s)
    (other : tid ≠ pid1) (found : s.external.task? tid = some t)
    (call : KernelData.PendingSyscall s.external pid1)
    (ran : Syscalls.execute s.external 3 (Engine.syscallArguments call.entry.context) answers
      (Engine.cpuInfo P) = .ok r) (done_ : Engine.completeSyscall P s pid1 r = .next u es) :
    ExitingDescriptorFrame s u tid := by
  let raw := Engine.syscallArguments call.entry.context
  obtain ⟨val,last,space,post,body,out,sweep,eq⟩ := Files.dispatch_return
    (body := fun a => Syscalls.Files.Close.execute (.decode a)) rfl ran
  have ready : KernelStop.ReleaseTables s.external :=
    ⟨src.extra.stop.files,src.extra.stop.ownership.1,src.extra.stop.ownership.2,src.machine.sockets,src.machine.pid1.noKvm⟩
  have frame : VM.NoKvm last.kernel ∧ last.kernel.tasks = s.external.tasks ∧
      last.kernel.spaces = s.external.spaces ∧
      ∀ f, descriptorFile? s tid 0 = some f → descriptorFile? {s with external := last.kernel} tid 0 = some f := by
    rcases Files.close_run_selected (.decode raw) body with same | ⟨owner,id,ev,selected,release⟩
    · rw [same]; exact ⟨src.machine.pid1.noKvm,rfl,rfl,fun _ hx => hx⟩
    · obtain ⟨cur,_,_⟩ := pendingSyscall_lookup call
      have parent : s.external.task? pid1 = some owner := by simpa only [KernelData.currentTask?,cur,Option.bind_some] using selected
      let n := (raw.arg1.setWidth 32).toNat
      let closed := s.external.modifyFileTable owner.fileTable (·.erase n)
      change closed.releaseOpenFileCheckedE id = .ok (last.kernel,ev) at release
      have ready' : KernelStop.ReleaseTables closed := ready.frame rfl rfl rfl rfl
      obtain ⟨_,_,actual,after,kept,_,_,retain⟩ := KernelStop.release_open_frame ready' id
      cases Prod.mk.inj (Except.ok.inj (actual.symm.trans release)) with
      | intro eqU eqE =>
        subst_vars
        refine ⟨after.noKvm,kept.tasks,kept.spaces,?_⟩
        intro f slot
        have rows := Quiet.releaseChecked ready'.protocols release
        have hit : last.kernel.task? tid = some t := by unfold KernelData.task?; rw [kept.tasks]; exact found
        simp only [descriptorFile?,found,hit,Option.bind_eq_bind,Option.bind_some,Option.bind_eq_some_iff] at slot ⊢
        obtain ⟨tab,tabAt,entry,at0,file⟩ := slot
        have tabClosed : closed.fileTable? t.fileTable = some tab := by
          simp only [closed,fileTable?_modifyFileTable,ite_eq_right (src.machine.childFds.own tid t owner other found parent),tabAt]
        exact ⟨tab,by simpa only [KernelData.fileTable?,rows.tables] using tabClosed,entry,at0,
          (retain _ (TwoProcessFrame.held_of_descriptor closed tabClosed at0)).trans file⟩
  obtain ⟨clean,tasks,spaces,stdin⟩ := frame
  change Kvm.releaseUnheld space last = .ok ((),post) at sweep
  rw [VM.releaseUnheld_run_of_allKvmReferenced _ _ clean.allKvmReferenced] at sweep
  obtain ⟨_,rfl⟩ := Prod.mk.inj (Except.ok.inj sweep)
  have rows : ∀ id, r.kernel.task? id = s.external.task? id := fun id => by
    simp only [KernelData.task?,eq,tasks]
  obtain ⟨caller,rfl⟩ := Contracts.Attempt.complete_returns out
    (fun pt hit => ⟨src.machine.pid1.pid1Quiet.not_pending ((rows _).symm.trans hit),
      (src.machine.pid1.settled _ ((rows _).symm.trans hit)).notify⟩) done_
  let v := Engine.resumeSyscall {s with external := r.kernel} caller (Engine.returnFromSyscall caller.entry val)
  have peer : v.external.task? tid = r.kernel.task? tid := by
    change (r.kernel.setTask pid1 _).task? tid = _
    rw [task?_setTask,ite_eq_right (Ne.symm other)]
  refine ⟨?_,?_,by change (v.external.task? tid).bind _ = _; rw [peer,rows]⟩
  · intro f _ slot _
    change descriptorFile? v tid 0 = _
    have atLast := stdin f slot
    simp only [descriptorFile?,peer,eq] at atLast ⊢
    simpa only [Option.bind_eq_bind,v,Engine.resumeSyscall,KernelData.setTask,KernelData.fileTable?,eq] using atLast
  · change childExecutable v tid = _
    unfold childExecutable
    rw [peer,rows]
    simp only [v,Engine.resumeSyscall,KernelData.setTask,KernelData.space?,eq,spaces]

open LinuxUser.Syscalls in
theorem parentKill {h s w answers u es c i q tid old work} (inv : Invariant installed h s w)
    (src : SourceFacts h s) (step : Engine.step P s (.reply answers) = .next u es)
    (call : (Edge.mk s (.reply answers) u es).call = some c) (parent : c.tid = pid1)
    (nr : c.nr = 62) (active : (monAt installed h).active = some i)
    (attempt : (monAt installed h).attempts[i]? = some q) (child : q.child = some tid)
    (oldAt : s.external.task? tid = some old) (exiting : old.phase = .exiting work) :
    ExitingDescriptorFrame s u tid := by
  have scanned := Contracts.Attempt.call_reply rfl call
  rw [parent] at scanned
  obtain ⟨ref,_,num,args,_⟩ := scanned
  obtain ⟨present,ph,current⟩ := Contracts.Attempt.ref_task ref
  obtain ⟨⟨_,_,_,chosen,record,_,childAt,lo,hi,arg,resolved,family,group,_⟩,sig⟩ :=
    inv.endpoint.refined.kill.pending ref.task ref.entry present (.inl ph) (num.symm.trans nr)
  cases Option.some.inj (active.symm.trans chosen)
  cases Option.some.inj (attempt.symm.trans record)
  cases Option.some.inj (child.symm.trans childAt)
  let raw := Engine.syscallArguments ref.entry.context
  have decode : (⟨(raw.arg1.setWidth 32).toNat⟩ : Tid) = tid := by
    simpa only [raw,arg] using Contracts.Attempt.setWidth_tid hi
  have value := congrArg Tid.val decode
  change (raw.arg1.setWidth 32).toNat = tid.val at value
  have signed := BitVec.toInt_eq_toNat_of_lt (x := raw.arg1.setWidth 32) (by
    change 2 * (raw.arg1.setWidth 32).toNat < 2^32
    change tid.val < 2^22 at hi
    omega)
  have separate : tid.toProcessId ≠ .namespaceInit := fun eq => by
    have v := congrArg ProcessId.val eq
    change tid.val = 1 at v
    omega
  obtain ⟨pt,ptAt,owner,_⟩ := inv.endpoint.pid1Process.task
  cases Option.some.inj (present.symm.trans ptAt)
  have caller : s.external.currentTask? = some ref.task := by
    change s.external.current.bind s.external.task? = some ref.task
    rw [show s.external.current = some pid1 from current]
    exact present
  obtain ⟨_, facts⟩ := src.machine.procs
  obtain ⟨r,dispatch,complete⟩ := Files.pid1_dispatch inv.endpoint.pid1Process step call parent
  rw [nr,args] at dispatch
  obtain ⟨last,body,_,_,sweep⟩ := Cleanup.OpenEvents.dispatch_outcome_release (body := Kill.execute) rfl dispatch
  obtain ⟨⟨v,out⟩,kernel⟩ := (privconst% ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.ParentKillLate ProvableZdr.Gate.Proof.Extra.EngineReplay.lateKillBody) raw caller oldAt resolved group separate (owner ▸ separate)
    facts.leaders exiting decode
    (by change ((Engine.syscallArguments ref.entry.context).arg2.setWidth 32).toNat = _; rw [sig]; rfl)
    (by rw [signed,value]; omega) (by rw [signed,value]; exact_mod_cast hi) body
  have clean : VM.NoKvm last.kernel := by
    rcases kernel with same | ⟨q,changed⟩
    · exact same ▸ src.machine.pid1.noKvm
    · rw [changed]; exact ⟨src.machine.pid1.noKvm.files,src.machine.pid1.noKvm.vms⟩
  have exactKernel := sweep clean
  have root : r.kernel.task? pid1 = some ref.task := by
    rw [exactKernel]
    rcases kernel with same | ⟨_,changed⟩
    · rwa [same]
    · rw [changed]; exact present
  have quiet (t) (found : r.kernel.task? pid1 = some t) : t.signalPending = false ∧ t.rseqNotify = false := by
    cases Option.some.inj (root.symm.trans found)
    exact ⟨inv.endpoint.pid1Quiet.not_pending present,src.machine.childCalls.refresh facts.tasks present⟩
  obtain ⟨pending,rfl⟩ := Contracts.Attempt.complete_returns out quiet complete
  have ne : pid1 ≠ tid := fun eq => separate (congrArg Tid.toProcessId eq.symm)
  have kept : (r.kernel.setTask pid1 {pending.task with phase := .user}).task? tid = s.external.task? tid := by
    rw [task?_setTask,ite_eq_right ne,exactKernel]
    rcases kernel with same | ⟨_,changed⟩
    · rw [same]
    · rw [changed]; rfl
  have spaces : r.kernel.spaces = s.external.spaces := by
    rw [exactKernel]; rcases kernel with same | ⟨_,changed⟩ <;> first | rw [same] | rw [changed]; rfl
  apply ofTables kept
  · unfold childExecutable
    change (((r.kernel.setTask pid1 _).task? tid).bind (fun t => r.kernel.space? t.space)).bind _ = _
    rw [kept]; simp only [KernelData.space?,spaces]
  all_goals
    dsimp only [Engine.resumeSyscall,KernelData.setTask]
    rw [exactKernel]; rcases kernel with same | ⟨_,changed⟩ <;> first | rw [same] | rw [changed]; rfl

theorem parentPeerCompletion {h s w tid answers r es u}
    (inv : Invariant installed h s w) (mi : MachineInv s) (other : tid ≠ pid1)
    (call : KernelData.PendingSyscall s.external pid1) (pending : s.external.pendingSyscall? pid1 = some call)
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r)
    (done_ : Engine.completeSyscall P s pid1 r = .next u es) :
    u.external.task? tid = r.kernel.task? tid := by
  obtain ⟨⟨_,_,noRestore⟩,noExec⟩ := KernelFrame.handlerKept mi pending ran
  cases out : r.outcome with
  | returns value =>
    have parent := (Fields.Pid1.replyHandler inv mi call pending ran).1
    obtain ⟨c,rfl⟩ := Contracts.Attempt.complete_returns out
      (fun t found => ⟨parent.quiet.not_pending found,(parent.settled t found).notify⟩) done_
    change (r.kernel.setTask pid1 _).task? tid = _
    rw [task?_setTask,ite_eq_right other.symm]
  | restores ctx fp => exact (noRestore ctx fp out).elim
  | executes ip sp => exact (noExec rfl ip sp out).elim
  | exits => rw [(KernelFrame.completed_exit out done_)]
  | blocked =>
    simp only [Engine.completeSyscall,out,Rseq.guardTransition] at done_
    repeat' first | contradiction | (cases done_; first | rfl | change (r.kernel.modifyTask pid1 _).task? tid = _; rw [task?_modifyTask,ite_eq_right other.symm]) | split at done_

open LinuxUser.Syscalls in
private theorem waitRow {k : KernelData} {tid t raw answers cpu r}
    (current : k.current = some pid1) (other : tid ≠ pid1)
    (row : k.task? tid = some t) (notBlocked : ∀ en w, t.phase ≠ .blocked en w)
    (ran : Syscalls.execute k 61 raw answers cpu = .ok r) : r.kernel.task? tid = some t := by
  let S := fun (k : KernelData) => k.current = some pid1 ∧ k.task? tid = some t
  let Q := fun (_ : Outcome) (k : KernelData) => k.task? tid = some t
  have scan (target addr usage nohang) : Execs.Outcomes S Q
      ((privconst% LinuxUser.Syscalls.Wait4 LinuxUser.Syscalls.Wait4.doWait) target addr usage nohang) := by
    rintro ctx last out ⟨cur,atT⟩ op
    change last.kernel.task? tid = some t
    cases Procs.WaitCall.scan op with
    | unchanged v same => exact same ▸ atT
    | parked blockRun =>
      obtain ⟨_,id,_,_,active,_,_,change⟩ := Contracts.Attempt.block_run_frame blockRun
      cases Option.some.inj (active.symm.trans cur)
      rwa [change,task?_setTask,ite_eq_right (Ne.symm other)]
    | reaped v caller id g account _ _ _ _ memory =>
      have kept := (Contracts.Attempt.reap_frame ctx.kernel id caller.process
        (fun p => {p with reapedUsage := p.reapedUsage.add account})).2.2.2 tid t atT
        notBlocked
      have tables {a b : KernelData} (frame : Procs.MemoryFrame a b) : b.tasks = a.tasks := by cases frame; rfl
      simpa only [KernelData.task?,tables memory] using kept
  have body : Execs.Outcomes S Q (Wait4.execute raw) := by
    unfold Wait4.execute
    repeat' (try dsimp only) <;> (try simp only [pure_bind]) <;> first
      | with_reducible exact scan ..
      | with_reducible apply Execs.Outcomes.ret (fun _ h => h.2)
      | with_reducible apply Execs.Outcomes.stop_bind
      | with_reducible apply Execs.Outcomes.stop
      | split
  obtain ⟨last,execute,_,tasks⟩ := Cleanup.OpenEvents.dispatch_outcome_frame
    (body := fun raw => growingStacks (Wait4.execute raw)) rfl ran
  have remains := KernelFrame.stack_retries (Q := Q) (ctx := ⟨k,answers,[],none,cpu⟩) (by
    intro ctx after value grew op
    exact body ⟨grew.quiet.current.trans current, (show ctx.kernel.task? tid = k.task? tid by
      simp only [KernelData.task?,grew.quiet.tasks]).trans row⟩ op) execute
  simpa only [Q,KernelData.task?,tasks] using remains

open LinuxUser.Syscalls Sub.CatalogFrames in
theorem parentWaitSleepOfNotBlocked {h s w tid t answers r es u}
    (inv : Invariant installed h s w) (src : SourceFacts h s) (other : tid ≠ pid1)
    (found : s.external.task? tid = some t) (notBlocked : ∀ en w, t.phase ≠ .blocked en w)
    (call : KernelData.PendingSyscall s.external pid1) (pending : s.external.pendingSyscall? pid1 = some call)
    (kind : Engine.syscallNumber call.entry.context = 61 ∨ Engine.syscallNumber call.entry.context = 230)
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r)
    (done_ : Engine.completeSyscall P s pid1 r = .next u es) (stored : KernelFrame.Stored r.kernel u.external) :
    ExitingDescriptorFrame s u tid := by
  have mi := src.machine
  have pk := src.extra.prefixData mi
  have peer := parentPeerCompletion inv mi other call pending ran done_
  have frame : Kept .kept s.external r.kernel := by
    rcases kind with wait | sleep
    · rw [wait] at ran
      exact Walk.dispatch_noKvm (fun h : Kept .kept s.external _ => h.noKvm mi.pid1.noKvm)
        (handler := fun raw => growingStacks (Wait4.execute raw)) rfl (fun h => kept_growing (kept_wait4 _) h) ran
    · rw [sleep] at ran
      exact Walk.dispatch_noKvm (fun h : Kept .kept s.external _ => h.noKvm mi.pid1.noKvm)
        (handler := fun raw => growingStacks (Time.Nanosleep.execute (.decode raw))) rfl
        (fun h => kept_growing (kept_nanosleep _) h) ran
  have members : (Engine.syscallNumber call.entry.context).toNat ∈ [8,9,42,61,62,230] := by
    rcases kind with n | n <;> rw [n] <;> decide
  have tabs := (KernelFrame.descriptor_process_calls inv mi call members ran).tables
  have tables : u.external.fileTables = s.external.fileTables := (congrArg KernelData.fileTables stored.fields).trans tabs
  have files : u.external.openFiles.openFiles = s.external.openFiles.openFiles :=
    (congrArg (fun k : KernelData => k.openFiles.openFiles) stored.fields).trans (frame.openFiles rfl)
  have mem : Sub.ChildExecPath.ParentMemory s.external r.kernel := by
    rcases kind with wait | sleep
    · exact Sub.ChildExecPath.parent_wait_handler mi pk.bssValid call wait ran
    · exact Sub.ChildExecPath.parent_time_handler mi pk.bssValid call (.inr sleep) ran
  have row : r.kernel.task? tid = some t := by
    rcases kind with wait | sleep
    · exact waitRow
        call.selected other found notBlocked (wait ▸ ran)
    · rw [sleep] at ran
      obtain ⟨last,body,_,_,_⟩ := Cleanup.OpenEvents.dispatch_outcome_release
        (body := fun raw => growingStacks (Time.Nanosleep.execute (.decode raw))) rfl ran
      have shape : (∃ v, r.outcome = .returns v) ∨ r.outcome = .blocked := by
        apply KernelFrame.stack_retries (Q := fun out _ => (∃ v, out = .returns v) ∨ out = .blocked) _ body
        intro ctx last out _ run
        exact (privconst% ProvableZdr.Gate.Proof.ProcFrames ProvableZdr.Gate.Proof.sleep_outcomes) _ run
      rcases shape with ⟨v,returned⟩ | blocked
      · have growth := KernelStop.catalog_return_growth (body := fun raw => Time.Nanosleep.execute (.decode raw))
          rfl mi.pid1.noKvm (fun h => (KernelStop.sleep_return_facts _ h).1) ran returned
        simpa only [KernelData.task?,growth.quiet.tasks] using found
      · obtain ⟨grown,timer,growth,rows⟩ := (privconst% ProvableZdr.Gate.Proof.Machine.Extra.SleepReply ProvableZdr.Gate.Proof.Extra.KernelStop.sleep_handler_rows) call ran blocked
        rw [(privconst% ProvableZdr.Gate.Proof.Machine.Extra.SleepReply ProvableZdr.Gate.Proof.Extra.KernelStop.SleepRows.peers) rows tid other]
        simpa only [KernelData.task?,growth.quiet.tasks] using found
  have now := peer.trans row
  have spaces : u.external.spaces = r.kernel.spaces := (show (KernelFrame.storage u.external).spaces = (KernelFrame.storage r.kernel).spaces from congrArg KernelData.spaces stored.fields)
  refine ⟨?_,?_,by rw [now,found]⟩
  · intro f pipe slot _
    simpa only [descriptorFile?,now,found,KernelData.fileTable?,tables,files] using slot
  · have same : u.external.space? t.space = s.external.space? t.space :=
      (congrArg (fun ss => Std.TreeMap.get? ss t.space) spaces).trans (mem.space _ (pk.peer_space_ne_zero other found))
    simp only [childExecutable,now,found,Option.bind_some,same]

open LinuxUser.Syscalls Sub.CatalogFrames in
theorem parentWaitSleep {h s w tid t work answers r es u}
    (inv : Invariant installed h s w) (src : SourceFacts h s) (other : tid ≠ pid1)
    (found : s.external.task? tid = some t) (phase : t.phase = .exiting work)
    (call : KernelData.PendingSyscall s.external pid1) (pending : s.external.pendingSyscall? pid1 = some call)
    (kind : Engine.syscallNumber call.entry.context = 61 ∨ Engine.syscallNumber call.entry.context = 230)
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r)
    (done_ : Engine.completeSyscall P s pid1 r = .next u es) (stored : KernelFrame.Stored r.kernel u.external) :
    ExitingDescriptorFrame s u tid :=
  parentWaitSleepOfNotBlocked inv src other found (fun _ _ bad => by rw [phase] at bad; cases bad)
    call pending kind ran done_ stored

theorem parentReply {h s w tid t work answers es u i q} (inv : Invariant installed h s w)
    (src : SourceFacts h s) (other : tid ≠ pid1) (found : s.external.task? tid = some t)
    (phase : t.phase = .exiting work) (sel : s.external.current = some pid1)
    (out : outstandingChild h = some tid) (active : (monAt installed h).active = some i)
    (row : (monAt installed h).attempts[i]? = some q) (child : q.child = some tid)
    (step : Engine.step P s (.reply answers) = .next u es) : ExitingDescriptorFrame s u tid := by
  cases KernelFrame.reply src.machine step with
  | @syscall owner call r pending ran done_ _ _ _ _ _ _ _ _ _ _ _ _ stored _ _ _ _ =>
    obtain rfl := Option.some.inj (call.selected.symm.trans sel)
    have list := (privconst% ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.SinkReplies ProvableZdr.Gate.Proof.Extra.EngineReplay.Src.liveParentNumber)
      inv src out found call
    simp only [List.mem_cons,List.not_mem_nil,or_false] at list
    rcases list with close | wait | kill | sleep
    · exact parentClose src other found call ((show Engine.syscallNumber call.entry.context = 3 from BitVec.eq_of_toNat_eq close) ▸ ran) done_
    · exact parentWaitSleep inv src other found phase call pending (.inl (BitVec.eq_of_toNat_eq wait)) ran done_ stored
    · have obs : ∃ c, (Edge.mk s (.reply answers) u es).call = some c ∧ c.tid = pid1 ∧ c.nr = 62 := by
        simp [Edge.call,sel,pending,kill]
      obtain ⟨c,seen,who,nr⟩ := obs
      exact parentKill inv src step seen who nr active row child found phase
    · exact parentWaitSleep inv src other found phase call pending (.inr (BitVec.eq_of_toNat_eq sleep)) ran done_ stored
  | exit _ cur hit ph | start cur hit ph =>
    obtain rfl := Option.some.inj (cur.symm.trans sel)
    have good := (src.machine.pid1.settled _ hit).phase
    rw [ph] at good; exact good.elim

theorem parentSchedule {h s w u tid t wk es} (inv : Invariant installed h s w)
    (src : SourceFacts h s) (other : tid ≠ pid1) (row : s.external.task? tid = some t)
    (ph : t.phase = .exiting wk) (step : Engine.step P s (.schedule pid1) = .next u es) :
    ExitingDescriptorFrame s u tid := by
  have mi := src.machine
  obtain ⟨_,facts⟩ := mi.procs
  obtain ⟨pt,found,proc,_,_⟩ := mi.pid1.pid1Process.task
  obtain ⟨g,gfound,alive,_,_⟩ := mi.pid1.pid1Process.group
  have group : (s.external.process? pt.process).bind (·.groupExit) = none := by
    rw [proc,gfound]; simp [alive]
  have settled := mi.pid1.settled pt found
  by_cases current : s.external.current = some pid1
  · obtain ⟨rfl,_⟩ := Procs.schedule_current_identity current step
    exact ofTables rfl rfl rfl rfl
  cases sel : s.external.current with
  | some x =>
    cases current_engine facts other row current sel
    exact scheduleAway mi sel row ph other step
  | none =>
    obtain ⟨ref,registered,same⟩ := taskAt?_of_task? found
    subst same
    have scheduled : Engine.schedule P s pid1 = .next u es := by
      simpa only [Engine.step,facts.noNotification,Option.isSome_none,Bool.and_false,Bool.false_eq_true,ite_false] using step
    have good := settled.phase
    cases phase : ref.task.phase with
    | parked ctx =>
      obtain ⟨_,rfl⟩ := TwoProcessFrame.schedule_idle_parked sel found phase
        (mi.pid1.pid1Quiet.not_pending found) settled.notify group step
      have kept : (KernelData.setTask {s.external with current := some pid1} pid1 {ref.task with phase := .user}).task? tid =
          s.external.task? tid := by rw [task?_setTask,ite_eq_right other.symm]; rfl
      apply ofTables
      · exact kept
      rotate_left
      · rfl
      · rfl
      unfold childExecutable
      rw [show _ = s.external.task? tid from kept]; rfl
    | blocked _ _ | user | syscall _ | trapped _ => simp [Engine.schedule,Id.run,registered,sel,phase,group] at scheduled
    | starting _ _ | interrupted _ _ | exiting _ | exec => rw [phase] at good; exact good.elim

theorem peerStep {h w} {e : Edge} {tid t wk} (inv : Invariant installed h e.before w)
    (src : SourceFacts h e.before) (other : tid ≠ pid1) (found : e.before.external.task? tid = some t)
    (ph : t.phase = .exiting wk) (skip : e.actor ≠ some tid)
    (step : Engine.step P e.before e.decision = .next e.after e.events) :
    ExitingDescriptorFrame e.before e.after tid := by
  have out := ((inv.endpoint.refined.lifetime.domain.task tid
    (Std.TreeMap.mem_iff_isSome_getElem?.mpr (Option.isSome_of_eq_some found))).resolve_left other).symm
  cases act : e.actor with
  | none =>
    obtain ⟨s,d,u,es⟩ := e
    cases d with
    | schedule _ | resume _ _ => contradiction
    | network _ _ => exact network step
    | externalPipeEnd _ | reapExternal _ | trigger _ _ => exact (KernelFrame.accepted src.machine step).elim
    | run _ | reply _ =>
      obtain ⟨_,facts⟩ := src.machine.procs
      have idle : s.external.current = none := act
      have clear : s.external.notifyingChild = none := facts.noNotification
      simp [Engine.step,idle,clear] at step
  | some owner =>
    have parent := (ProvableZdr.Gate.Proof.Frame.actor_of_lifetime inv out step act).resolve_right
      (fun eq => skip (eq ▸ act))
    subst owner
    obtain ⟨s,d,u,es⟩ := e
    cases d with
    | run _ => exact parentRun inv src other act step
    | reply _ =>
      obtain ⟨_,_,active,attempt,child,_⟩ := Sub.ChildAssembly.AliveCleanupProof.active_of_outstanding inv.endpoint.monitor out
      exact parentReply inv src other found ph act out active attempt child step
    | schedule _ | resume _ _ =>
      cases Option.some.inj act
      first | exact parentSchedule inv src other found ph step | exact parentResume inv src other found step
    | network _ _ | trigger _ _ | externalPipeEnd _ | reapExternal _ => contradiction

end ExitingDescriptorFrame
end ProvableZdr.Gate.Proof.Extra.EngineReplay.Src
