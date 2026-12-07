import ProvableZdr.Gate.Proof.Machine.Extra.ReplySafeExecChoice
import ProvableZdr.Gate.Proof.Machine.Extra.ExitReleaseProgress
import ProvableZdr.Gate.Proof.Machine.Extra.ReplySafeExecDeath

namespace ProvableZdr.Gate.Proof.Extra.KernelStop.ReplyCases.ExecStop
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs Syscalls
open Procs Walk Execs Sub.ExecIsolation Sub.ExecIsolation.CompleteNoGrowthProof

private abbrev fatalAction := privconst% LinuxUser.Syscalls.Execve LinuxUser.Syscalls.Execve.fatal

private theorem fatalTotal {c : Context} {task proc init} (file : FileId)
    (current : c.kernel.currentTask? = some task) (group : c.kernel.process? task.process = some proc)
    (parent : c.kernel.task? pid1 = some init) (root : init.process = .namespaceInit)
    (other : task.process ≠ .namespaceInit) : ∃ last, (fatalAction file).run c = .ok (.exits,last) := by
  let logged := {c with events := c.events ++ [Event.execLoaderDeath task.process file]}
  have get : getCurrentTask.run c = .ok (task,c) := by simp [getCurrentTask,StateT.run_bind,current]; rfl
  have clear : c.kernel.clearUnkillable task.process = c.kernel := by simp [KernelData.clearUnkillable,other]
  have allow : task.process.requireNotGlobalInit c.kernel.hostFacts.nestedPidNamespace = .ok () := by
    simp [ProcessId.requireNotGlobalInit,other]
  have run := @fatal_run_with_peer logged task.process proc (.killed Signal.SIGSEGV true) group
    (fatal_has_peer parent root other) allow
  unfold fatalAction
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Execve `LinuxUser.Syscalls.Execve.fatal))))
  refine ⟨{logged with kernel := VM.startGroupExitMembers logged.kernel task.process proc (.killed Signal.SIGSEGV true) (logged.kernel.threadsInOrder task.process)},?_⟩
  rw [StateT.run_bind,get]
  change (Exit.fatal task.process (.killed Signal.SIGSEGV true)).run
    {logged with kernel := c.kernel.clearUnkillable task.process} = _
  rw [clear]
  exact run

private def prepared (k : KernelData) (tid : Tid) (t : Task) : KernelData :=
  let times := k.time.observations.erase (.threadCpu tid)
  let observation := k.time.observations.get? (.threadCpu tid)
  { k.modifyProcess t.process (fun p => {p with exitedLeader := none,signalTarget := none}) with
    current := some tid
    pendingExecs := k.pendingExecs.erase tid
    namespaceReaper := if t.process == .namespaceInit then tid else k.namespaceReaper
    tasks := (k.tasks.erase tid).insert tid {t with threadOrder := 0}
    time.observations := observation.elim times (times.insert (.threadCpu tid)) }

private theorem oneThread {k : KernelData} {tid t} (leaders : TaskLeaders k) (row : k.task? tid = some t) :
    k.onlyThread tid t.process = true := by
  apply List.all_eq_true.mpr
  rintro ⟨q,v⟩ member
  have found : k.task? q = some v := Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp member
  by_cases eq : v.process = t.process
  · have same : q = tid := congrArg ProcessId.leaderTid ((leaders q v found).symm.trans (eq.trans (leaders tid t row)))
    simp [same]
  · simp [eq]

-- lean-x86: exec lifts `releaseDeparted` (now `Except String KernelData`) and then
-- runs `setReleased`; the lifted release cannot fail and `setReleased` never stops.
private theorem released {k : KernelData} {t : Task} (tables : ReleaseTables k) (c : Context) {why : Stop}
    (failure : (liftM ((k.releaseDeparted [t]).mapError Stop.gap) : SysM KernelData).run c = .error why) :
    False := by
  obtain ⟨u,events,ran⟩ := departed_progress (task := t) tables
  rw [(KernelData.releaseDepartedE_ok ran).1] at failure
  cases failure

private theorem setReleased_ok (u : KernelData) (c : Context) :
    ∃ last, (setReleased u).run c = .ok ((),last) := ⟨_,rfl⟩

-- lean-x86: the allocation answer past the point of no return is `readIfNext`.
private theorem allocation_run (err : Errno) (c : Context) : ∃ failed last,
    (readIfNext (.error err)).run c = .ok (failed,last) ∧ last.kernel = c.kernel := by
  unfold readIfNext peekAnswer?
  cases left : c.answers with
  | nil => exact ⟨false,c,by simp [StateT.run_bind,StateT.run_get,left] <;> rfl,rfl⟩
  | cons head tail =>
    by_cases same : head = .error err
    · subst head
      have read : readAnswer.run c = .ok (.error err,{c with answers := tail}) := by
        simp [readAnswer,StateT.run_get,StateT.run_bind,left,StateT.run_set] <;> rfl
      have skip : (discard readAnswer : SysM PUnit).run c = .ok (PUnit.unit,{c with answers := tail}) := by
        change (do let (_,next) ← readAnswer.run c; pure (PUnit.unit,next)) = _
        rw [read]; rfl
      exact ⟨true,{c with answers := tail},by
        simp only [StateT.run_bind,StateT.run_get,StateT.run_pure,pure_bind,left,List.head?_cons,
          bne_self_eq_false,Bool.false_eq_true,ite_false,↓reduceIte]
        first | (rw [skip]; rfl) | (simp only [StateT.run_bind,skip]; rfl),rfl⟩
    · exact ⟨false,c,by simp [StateT.run_bind,StateT.run_get,left,same] <;> rfl,rfl⟩

/-- The complete step from a kernel whose caller row is `T`: the facts it reads. -/
private theorem commitCore {tid : Tid} {T init : Task} {proc : Process} {ft : FileTable}
    (work : PendingExec) (c : Context) (why : Stop)
    (on : c.kernel.current = some tid) (row : c.kernel.task? tid = some T)
    (leaders : TaskLeaders c.kernel) (leader : T.process.leaderTid = tid) (off : tid ≠ pid1)
    (initRow : c.kernel.task? pid1 = some init) (root : init.process = .namespaceInit)
    (child : T.process ≠ .namespaceInit) (robust : T.robustHead = 0)
    (group : c.kernel.process? T.process = some proc) (tab : c.kernel.fileTable? T.fileTable = some ft)
    (alone : ∀ q t, c.kernel.task? q = some t → q ≠ tid → t.space ≠ T.space)
    (tablesC : ReleaseTables c.kernel) :
    (Execve.complete work).run c ≠ .error why := by
  intro bad
  have getTid : getCurrent.run c = .ok (tid,c) := by simp [getCurrent,StateT.run_bind,on]; rfl
  have getT : getCurrentTask.run c = .ok (T,c) := by
    simp [getCurrentTask,StateT.run_bind,KernelData.currentTask?,on,row]; rfl
  unfold Execve.complete at bad
  have bad := skipOk getTid bad
  have bad := skipOk getT bad
  have bad := skipOk (c := c) (u := c) (v := c) (op := (get : SysM Context)) rfl bad
  have only : c.kernel.onlyThread tid T.process = true := oneThread leaders row
  simp only [only,Bool.not_true,Bool.false_eq_true,↓reduceIte,leader,beq_self_eq_true] at bad
  let k := prepared c.kernel tid T
  let first := {c with kernel := k}
  have bad := skipOk (c := c) (u := first) (v := ()) (op := setKernel k) rfl bad
  have changed (q) : k.task? q = if tid = q then some {T with threadOrder := 0} else c.kernel.task? q :=
    task_replaced (k := c.kernel) rfl q
  have sep {q t} (r : k.task? q = some t) (ne : q ≠ tid) : t.space ≠ T.space := by
    rw [changed,ite_eq_right (Ne.symm ne)] at r
    exact alone q t r ne
  have clean := cleanup_noop (k := k) first robust (fun _ _ r ne => sep r ne)
  have bad := skipOk clean bad
  let t := Rseq.clear {{T with threadOrder := 0} with robustHead := 0,clearChildTid := 0}
  let v := k.setTask tid t
  let second := {first with kernel := v}
  have selected : first.kernel.current = some tid := rfl
  have present : first.kernel.task? tid = some {T with threadOrder := 0} := by
    change k.task? tid = _; rw [changed,ite_eq_left rfl]
  have adjust : (modifyCurrentTask fun a => Rseq.clear {a with robustHead := 0,clearChildTid := 0}).run first = .ok ((),second) := by
    simp [modifyCurrentTask,StateT.run_bind,getCurrent,getCurrentTask,KernelData.currentTask?,selected,present,
      StateT.run_get,modifyKernel,setKernel]; rfl
  have bad := skipOk adjust bad
  have rt : v.task? tid = some t := by simp [v,task?_setTask]
  have rp : v.task? pid1 = some init := by
    rw [show v.task? pid1 = k.task? pid1 from setTask_other off,changed,ite_eq_right off,initRow]
  have tCurrent : v.currentTask? = some t := by
    change (some tid).bind v.task? = _
    simpa only [Option.bind_some] using rt
  let proc' := {proc with exitedLeader := none,signalTarget := none}
  have grp : v.process? t.process = some proc' := by
    change (c.kernel.modifyProcess T.process _).process? T.process = _
    rw [Procs.process?_modifyProcess,ite_eq_left rfl,group]; rfl
  have table : v.currentFileTable? = some ft := by
    simp only [KernelData.currentFileTable?,tCurrent,Option.bind_some]
    change c.kernel.fileTable? T.fileTable = _
    rw [tab]
  have grpCurrent : v.currentProcess? = some proc' := by simp only [KernelData.currentProcess?,tCurrent,Option.bind_some,grp]
  have tables : ReleaseTables v := tablesC.frame rfl rfl rfl rfl
  have died (file) (ctx : Context) (base : ctx.kernel = v) : ∃ last, (fatalAction file).run ctx = .ok (.exits,last) :=
    fatalTotal (task := t) file (base ▸ tCurrent) (base ▸ grp) (base ▸ rp) root child
  cases work with
  | killed file =>
    obtain ⟨_,done_⟩ := died file second rfl
    cases done_.symm.trans bad
  | install file executable input choice layout stack =>
    obtain ⟨failed,last,asked,eq⟩ := allocation_run .ENOMEM second
    change last.kernel = v at eq
    have bad := skipOk asked bad
    cases failed with
    | true =>
      obtain ⟨_,done_⟩ := died file last eq
      cases done_.symm.trans bad
    | false =>
      try dsimp only [Bool.false_eq_true,ite_false] at bad
      have bad := skipOk (c := last) (u := last) (v := last) (op := (get : SysM Context)) rfl bad
      have getF : getFileTable.run last = .ok (ft,last) := by
        simp [getFileTable,StateT.run_bind,eq,table]; rfl
      have getP : getProcess.run last = .ok (proc',last) := by
        simp [getProcess,StateT.run_bind,eq,grpCurrent]; rfl
      have getT' : getCurrentTask.run last = .ok (t,last) := by
        simp [getCurrentTask,StateT.run_bind,eq,tCurrent]; rfl
      have bad := skipOk getF bad
      have bad := skipOk getP bad
      have bad := skipOk getT' bad
      have reject {k : KernelData}
          (failure : (liftM ((k.releaseDeparted [T]).mapError Stop.gap) : SysM KernelData).run last = .error why)
          (files : k.openFiles = last.kernel.openFiles)
          (pipes : k.pipes = last.kernel.pipes) (socks : k.sockets = last.kernel.sockets)
          (vm : k.drivers.kvm = last.kernel.drivers.kvm) : False := by
        have base : ReleaseTables last.kernel := by rw [eq]; exact tables
        exact released (t := T) (base.frame files pipes socks vm) last failure
      rcases KWalk.run_bind_error bad with stop | ⟨_,_,_,rest⟩
      · exact reject stop rfl rfl rfl rfl
      · rcases KWalk.run_bind_error rest with stop | ⟨_,_,_,stop⟩
        · obtain ⟨_,ok⟩ := setReleased_ok _ _
          cases ok.symm.trans stop
        · cases stop

/-- Once the loader selects a pending image or a fatal outcome, neither cleanup
nor close-on-exec can refuse the packet. PID 1 survives a fatal child load. The step runs from the
pending call's kernel, or from that kernel with the caller's RLIMIT_NPROC flag cleared, as
lean-x86's `execve` leaves it after copying the pathname. -/
theorem commitTotal {h s w tid} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (call : KernelData.PendingSyscall s.external tid) (nr : Engine.syscallNumber call.entry.context = 59)
    (work : PendingExec) (c : Context)
    (same : c.kernel = s.external ∨ c.kernel = s.external.setTask tid (LinuxLemmas.Execve.limitCleared call.task))
    (why : Stop) :
    (Execve.complete work).run c ≠ .error why := by
  obtain ⟨on,row,phase⟩ := pendingSyscall_lookup call
  obtain ⟨off,leader,_,init,initRow,_,_,_⟩ := ExecReplyPathProof.child_start src.machine call nr
  have leaders := src.machine.procs.choose_spec.leaders
  have child : call.task.process ≠ .namespaceInit := fun eq => off (congrArg ProcessId.leaderTid
    ((leaders tid _ row).symm.trans eq))
  have root := leaders pid1 init initRow
  have robust := (src.extra.stop.exitWork tid _ row).1
  obtain ⟨⟨proc,group⟩,_,⟨ft,tab⟩,_⟩ := KernelFrame.task_resources src.machine.procs.choose_spec.tasks row
    (by simp [Task.holdsResources,Task.exitWork,phase])
  have original : ReleaseTables s.external := ⟨src.extra.stop.files,src.extra.stop.ownership.1,
    src.extra.stop.ownership.2,src.machine.sockets,src.machine.pid1.noKvm⟩
  rcases same with same | same
  · exact commitCore work c why (by rw [same]; exact on) (by rw [same]; exact row) (by rw [same]; exact leaders)
      leader off (by rw [same]; exact initRow) root child robust (by rw [same]; exact group)
      (by rw [same]; exact tab)
      (fun q t r ne => separate_spaces inv src.machine ne (by rw [← same]; exact r) row)
      (by rw [same]; exact original)
  · -- The caller's RLIMIT_NPROC flag is cleared; no other field of the kernel changes.
    have row' : c.kernel.task? tid = some (LinuxLemmas.Execve.limitCleared call.task) := by
      rw [same,task?_setTask,if_pos rfl]
    have other (q) (ne : q ≠ tid) : c.kernel.task? q = s.external.task? q := by
      rw [same,task?_setTask,if_neg (Ne.symm ne)]
    have leaders' : TaskLeaders c.kernel := by
      intro q v r
      by_cases eq : q = tid
      · subst eq; rw [row'] at r; cases r; exact leaders _ call.task row
      · exact leaders q v ((other q eq).symm.trans r)
    exact commitCore (T := LinuxLemmas.Execve.limitCleared call.task) work c why (by rw [same]; exact on) row'
      leaders' leader off ((other pid1 (Ne.symm off)).trans initRow) root child robust
      (by rw [same]; exact group) (by rw [same]; exact tab)
      (fun q t r ne => by
        have apart := separate_spaces inv src.machine ne ((other q ne).symm.trans r) row
        exact apart)
      (by rw [same]; exact original.frame rfl rfl rfl rfl)

end ProvableZdr.Gate.Proof.Extra.KernelStop.ReplyCases.ExecStop
