import ProvableZdr.Gate.Proof.Pid1Prov.PrepCloseReturn
import ProvableZdr.Gate.Contracts.Launch.CloseReply
import ProvableZdr.Gate.Contracts.Cleanup.Close
import ProvableZdr.Gate.Proof.Files.CloseHistory

namespace ProvableZdr.Gate.Proof.Pid1Prov
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls LinuxUser.Syscalls.Files Launch

/-- An accepted close on a live pipe descriptor passed the release check. -/
private theorem releaseReady {ctx last : Context} {raw : RawArguments} {v task table entry opened id}
    (current : ctx.kernel.currentTask? = some task) (files : ctx.kernel.currentFileTable? = some table)
    (slot : table.descriptors.get? (raw.arg1.setWidth 32).toNat = some entry)
    (file : ctx.kernel.openFiles.openFiles.get? entry.openFileId = some opened) (pipe : opened.target = .pipe id)
    (run : (Close.execute (Close.Arguments.decode raw)).run ctx = .ok (v,last)) :
    VM.QuietCloseFile (ctx.kernel.modifyFileTable task.fileTable (·.erase (raw.arg1.setWidth 32).toNat)) entry.openFileId := by
  let fd := (raw.arg1.setWidth 32).toNat
  let closed := ctx.kernel.modifyFileTable task.fileTable (·.erase fd)
  have present : closed.openFiles.openFiles.get? entry.openFileId = some opened := file
  have gap : closed.watchedReleaseGap? entry.openFileId = none := by
    cases atGap : closed.watchedReleaseGap? entry.openFileId with
    | none => rfl
    | some reason =>
      have hit : (descriptorContext? ctx.kernel table (raw.arg1.setWidth 32).toNat).run ctx =
          .ok (some ⟨_,entry,opened,slot,file⟩,ctx) := VM.descriptorContext_run ctx.kernel table _ entry opened ctx slot file
      simp only [Close.execute_eq,Close.executeE,Close.Arguments.decode,StateT.run_bind,StateT.run_get,StateT.run_pure,
        getFileTable,files,pure_bind,hit,getCurrentTask,current,
        (privconst% ProvableZdr.Gate.Contracts.Launch.DeadlinesPrepSyscall ProvableZdr.Gate.Proof.Launch.except_bind_ok)] at run
      have refused : (ctx.kernel.modifyFileTable task.fileTable (·.erase fd)).pipeReleaseGap? entry.openFileId = some reason := atGap
      dsimp only [fd] at refused
      simp only [refused,StateT.run_bind] at run
      cases run
  constructor
  · intro f found p target path
    obtain rfl := Option.some.inj (present.symm.trans found)
    by_cases held : closed.openFileHeld entry.openFileId = true
    · exact .inl ((VM.openFileHeld_pipe present target).symm.trans held)
    · right
      cases scan : closed.openFileWatchedByScanningEpoll entry.openFileId with
      | false => rfl
      | true =>
        have present' := present
        rw [Std.TreeMap.get?_eq_getElem?] at present'
        simp [KernelData.watchedReleaseGap?,KernelData.pipeReleaseGap?,OpenTarget.testPipe,
          Bool.eq_false_iff.mpr held,present',path,scan,target] at gap <;> cases gap
  · intro f found sid target
    obtain rfl := Option.some.inj (present.symm.trans found)
    rw [pipe] at target; cases target

/-- The live input writer completes with zero. The accepted reply emits no
events and leaves the NSM log unchanged. -/
theorem inputClose_observed_of_table {h s w answers u es input fd} (inv : Invariant installed h s w)
    (mi : MachineInv s) (pend : PendingPipeClose input fd s)
    (step : Engine.step P s (.reply answers) = .next u es) :
    ∃ c : KernelData.PendingSyscall s.external pid1,
      s.external.pendingSyscall? pid1 = some c ∧ Engine.syscallNumber c.entry.context = 3 ∧
      (Engine.syscallArguments c.entry.context).arg1 = BitVec.ofNat 64 fd ∧
      (Edge.mk s (.reply answers) u es).call = some ⟨pid1,3,Engine.syscallArguments c.entry.context,some 0⟩ ∧
      es = [] ∧ u.external.drivers.nsmRequests = s.external.drivers.nsmRequests := by
  obtain ⟨c,pending,nr,arg,_⟩ := pend.call
  obtain ⟨opened,found,pipe,_⟩ := pend.wrExist
  have task : s.external.task? pid1 = some c.task := Option.get_mem c.present
  have cur : s.external.currentTask? = some c.task := by simp [KernelData.currentTask?,c.selected,task]
  simp only [descriptorFile?,task,Option.bind_eq_bind,Option.bind_some,Option.bind_eq_some_iff] at found
  obtain ⟨table,tab,entry,slot,file⟩ := found
  have fdEq : ((Engine.syscallArguments c.entry.context).arg1.setWidth 32).toNat = fd := by
    rw [arg]; have := pend.fd0Lt; simp [BitVec.toNat_ofNat]; omega
  have slot' : table.descriptors.get? ((Engine.syscallArguments c.entry.context).arg1.setWidth 32).toNat = some entry := fdEq ▸ slot
  have files : s.external.currentFileTable? = some table := by simp [KernelData.currentFileTable?,cur,tab]
  obtain ⟨r,dispatch,_⟩ := launch_reply_dispatch inv pending step
  have which : catalog.lookup 3 = some (Handler.returning fun raw => Close.execute (Close.Arguments.decode raw)) := rfl
  obtain ⟨v,last,_,_,body,_⟩ := Files.dispatch_return which (nr ▸ dispatch)
  have safe := releaseReady (ctx := ⟨s.external,answers,[],none,Engine.cpuInfo P⟩) cur files
    (fdEq ▸ slot : table.descriptors.get? ((Engine.syscallArguments c.entry.context).arg1.setWidth 32).toNat = some entry) file pipe body
  have ready : VM.CloseReady s.external (Engine.syscallArguments c.entry.context) := by
    refine ⟨⟨c.task,table,cur,files,?_⟩,inv.endpoint.noKvm⟩
    dsimp only
    intro other atFd
    obtain rfl := Option.some.inj (slot'.symm.trans atFd)
    exact ⟨by rw [file]; rfl,safe⟩
  obtain ⟨v,k,closed,tasks,_,_,done_⟩ := launch_close_reply inv pending nr ready step
  cases closed with
  | badf tab' absent =>
    obtain rfl := Option.some.inj (files.symm.trans tab')
    have missing := absent entry (fdEq ▸ slot)
    rw [file] at missing; cases missing
  | closed taskAt tableAt desc _ _ =>
    obtain rfl := Option.some.inj (cur.symm.trans taskAt)
    obtain rfl := Option.some.inj (files.symm.trans tableAt)
    obtain rfl := Option.some.inj (slot'.symm.trans desc)
    have kept := VM.closeKernel_releaseKept inv.endpoint.noKvm c.task ((Engine.syscallArguments c.entry.context).arg1.setWidth 32).toNat entry.openFileId
    obtain ⟨returned,empty⟩ := (privconst% ProvableZdr.Gate.Contracts.Launch.DeadlinesPrepSyscall
      ProvableZdr.Gate.Proof.Launch.completeSyscall_return_prep) inv mi (kept.current.trans c.selected)
      (by simpa only [KernelData.task?,tasks] using task) done_
    refine ⟨c,pending,nr,arg,(privconst% ProvableZdr.Gate.Contracts.Launch.DeadlinesPrepSyscall
      ProvableZdr.Gate.Proof.Launch.edge_call_returned) pending nr returned,empty,?_⟩
    rw [returned]
    exact (privconst% ProvableZdr.Gate.Contracts.Cleanup.Close ProvableZdr.Gate.Proof.Cleanup.close_log) inv.endpoint.noKvm _ _ _

/-- The observer accepts the matched input close only if this precise reply
removes the last writer. The input was still marked open immediately before it. -/
theorem inputClose_lastWriter_of_table {h s w answers u es input fd keys i q}
    (inv : Invariant installed h s w) (mi : MachineInv s) (pend : PendingPipeClose input fd s)
    (phase : (monAt installed h).session.phase = .starting keys i)
    (record : (monAt installed h).attempts[i]? = some q) (first : q.pipes[0]? = some input)
    (step : Engine.step P s (.reply answers) = .next u es)
    (valid : (monAt installed (h ++ [⟨s,.reply answers,u,es⟩])).valid = true) :
    q.inputClosed = false ∧ s.external.pipeHasWriter input = true ∧ u.external.pipeHasWriter input = false := by
  obtain ⟨c,_,_,arg,seen,rfl,log⟩ := inputClose_observed_of_table inv mi pend step
  let e : Edge := ⟨s,.reply answers,u,[]⟩
  let a := monAt installed h
  have ns := nsm_silent (e := e) log
  obtain ⟨f,held,target,write⟩ := pend.wrExist
  have eq : ((Engine.syscallArguments c.entry.context).arg1.setWidth 32).toNat = fd := by
    rw [arg]; have := pend.fd0Lt; simp [BitVec.toNat_ofNat]; omega
  have file : e.callFile ⟨pid1,3,Engine.syscallArguments c.entry.context,some 0⟩ = some f := by
    change descriptorFile? s pid1 _ = some f
    rw [eq]; exact held
  have peer : installed.vsock.peer e.before f = none := by simp [installed,vsockAPI,KernelData.socketForTarget?,target]
  obtain ⟨_,active,q',atQ,_,_,time,_⟩ := monAt_starting_invariants inv.endpoint.monitor phase
  cases Option.some.inj (atQ.symm.trans record)
  unfold monAt monitor at valid
  rw [List.foldl_append] at valid
  change (observe installed a e).valid = true at valid
  unfold observe at valid
  have observer : e.call = _ := seen
  change a.active = some i at active
  change a.attempts[i]? = some _ at record
  change a.session.phase = _ at phase
  simp only [Id.run,pure,bind,show e.events = [] from rfl,List.filterMap_nil,List.forIn_nil,ns,List.isEmpty_nil,
    Bool.not_true,Bool.false_eq_true,ite_false,observer,bne_self_eq_false,active,record,Option.bind_some,
    Option.isNone_some,Bool.and_false,file,target,peer,phase,
    show ((none : Option (Nat × Nat)) == some (3,5000)) = false by decide,
    show (3 == 62) = false by decide,show (3 == 1) = false by decide,show (3 == 34) = false by decide,
    show (3 == 2) = false by decide,show (3 == 318) = false by decide,Bool.false_and] at valid
  revert valid
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `ProvableZdr.Spec.Gate.Observation `ProvableZdr.Spec.Gate.requestStep))))
  intro valid
  simp only [Id.run,pure,show ((0 : Int) < 0) = false by decide,
    show (3 == 3) = true by decide,show (3 == 1) = false by decide,
    Bool.false_and,Bool.or_false,Bool.false_eq_true,time,Option.isNone_none,↓reduceIte,
    file,target,first,beq_self_eq_true,decide_eq_true write,Bool.and_self] at valid
  by_cases bad : (q.inputClosed || !s.external.pipeHasWriter input || u.external.pipeHasWriter input) = true
  · rw [ite_eq_left bad] at valid; cases valid
  · cases cl : q.inputClosed <;> cases before : s.external.pipeHasWriter input <;>
      cases after : u.external.pipeHasWriter input <;> simp_all only [Bool.or_false,Bool.not_false,Bool.or_true,
        Bool.not_true,Bool.false_eq_true,not_false_eq_true,not_true_eq_false, and_self]

end ProvableZdr.Gate.Proof.Pid1Prov
