import ProvableZdr.Gate.Contracts.Launch.ForkCreated
import ProvableZdr.Gate.Contracts.Launch.ForkUserFresh
import ProvableZdr.Gate.Proof.Machine.Extra.ChildTrack
import ProvableZdr.Gate.Proof.Machine.Pid1ForkDescriptors
import ProvableZdr.Gate.Proof.ProcFrames

namespace ProvableZdr.Gate.Proof.Extra.ChildTrack
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs Syscalls

/-- The actual child's parked return, private descriptor table and filesystem
context at the end of a positive fork reply. Open descriptions and pipes are
shared across the fork. -/
structure ForkCopies (s u : KernelState) (tid : Tid)
    (call : KernelData.PendingSyscall s.external pid1) : Prop where
  bounds : 1 < tid.val ∧ tid.val < pidMaxLimit
  tables : ∃ child files fs, u.external.task? tid = some child ∧
    child.phase = .parked (call.entry.complete 0) ∧
    s.external.fileTable? call.task.fileTable = some files ∧
    u.external.fileTable? child.fileTable = some files.copy ∧
    s.external.fsContext? call.task.fsContext = some fs ∧
    u.external.fsContext? child.fsContext = some fs
  openFiles : u.external.openFiles = s.external.openFiles
  pipes : u.external.pipes = s.external.pipes
  nsmRequests : u.external.drivers.nsmRequests = s.external.drivers.nsmRequests

/-- The signed value of the recorded fork is the raw handler's return. Quiet
completion updates only the parent row in that handler's task table. -/
theorem fork_return_state {h s w u es answers} (inv : Invariant installed h s w)
    (mi : MachineInv s) {call : KernelData.PendingSyscall s.external pid1}
    (pending : s.external.pendingSyscall? pid1 = some call) (nr : Engine.syscallNumber call.entry.context = 57)
    (step : Engine.step P s (.reply answers) = .next u es) :
    ∃ v last returned, Fork.execute.run {kernel := s.external,answers,cpu := Engine.cpuInfo P} = .ok (v,last) ∧
      (Edge.mk s (.reply answers) u es).call = some ⟨pid1,57,Engine.syscallArguments call.entry.context,some v.toInt⟩ ∧
      (v.toInt < 0 ∨ (1 < v.toInt ∧ v.toInt < pidMaxLimit)) ∧ u.external = last.kernel.setTask pid1 returned ∧
      Control.selected u ∧ Machine.ThreadContext.capture u = call.entry.complete v := by
  obtain ⟨r,v,dispatch,out,bounds,done⟩ := fork_reply_dispatch inv pending nr step
  obtain ⟨word,ret,last,raw⟩ := fork_syscall_execution dispatch
  cases Outcome.returns.inj (out.symm.trans ret)
  obtain ⟨parent,current,files,kvm⟩ := fork_parent_frame call.selected raw
  change (last.kernel.task? pid1).map forkSettled = (s.external.task? pid1).map forkSettled at parent
  have clean : VM.NoKvm last.kernel := ⟨fun i f hit => inv.endpoint.noKvm.files i f (files ▸ hit),
    kvm ▸ inv.endpoint.noKvm.vms⟩
  have present : last.kernel.currentTask?.isSome = true := by
    simp only [KernelData.currentTask?,current,call.selected,Option.bind_some]
    have kept := congrArg Option.isSome parent
    simp only [Option.isSome_map] at kept
    rw [kept]
    exact call.present
  obtain ⟨_,kernel⟩ := fork_dispatch_kernel raw clean.allKvmReferenced present dispatch
  have same : (r.kernel.task? pid1).map forkSettled = (s.external.task? pid1).map forkSettled := kernel ▸ parent
  obtain ⟨caller,resumed⟩ := Contracts.Attempt.complete_returns out (fun t hit => by
    obtain ⟨t0, found, eq0⟩ := forkSettled_found same hit
    have quiet0 := inv.endpoint.pid1Quiet.not_pending found
    have settled0 := (mi.pid1.settled _ found).notify
    rw [eq0]
    exact ⟨quiet0, settled0⟩) done
  have live : u.external.task? pid1 = some {caller.task with phase := .user} := by
    simp [resumed,Engine.resumeSyscall,task?_setTask]
  have rax : (Machine.ThreadContext.capture u).get .rax = v := by
    rw [resumed]
    exact Contracts.Attempt.complete_rax _ _
  have seen : (Edge.mk s (.reply answers) u es).call =
      some ⟨pid1,57,Engine.syscallArguments call.entry.context,some v.toInt⟩ := by
    simp [Edge.call,call.selected,pending,nr,live,rax]
  let returned : Task := {caller.task with phase := .user}
  have post : u.external = r.kernel.setTask pid1 returned := resumed ▸ rfl
  have atRaw := pendingSyscall_lookup caller
  have orig := pendingSyscall_lookup call
  obtain ⟨t0, found0, eq0⟩ := forkSettled_found same atRaw.2.1
  have taskEq : t0 = call.task := Option.some.inj (found0.symm.trans orig.2.1)
  have phaseEq : caller.task.phase = call.task.phase :=
    (congrArg Task.phase eq0).trans (show t0.phase = call.task.phase from congrArg Task.phase taskEq)
  have entryEq : caller.entry = call.entry := Task.Phase.syscall.inj (atRaw.2.2.symm.trans (phaseEq.trans orig.2.2))
  refine ⟨v,last,returned,raw,seen,bounds,post.trans (congrArg (fun k : KernelData => k.setTask pid1 returned) kernel),?_,?_⟩
  · refine ⟨?_,by simp only [live,Option.any_some,Task.Phase.isUser]⟩
    change (u.external).current = some pid1
    rw [post]
    exact caller.selected
  · rw [resumed]
    exact congrArg (fun entry : SyscallEntry => entry.complete v) entryEq

theorem fork_return_rows {h s w u es answers} (inv : Invariant installed h s w)
    (mi : MachineInv s) {call : KernelData.PendingSyscall s.external pid1}
    (pending : s.external.pendingSyscall? pid1 = some call) (nr : Engine.syscallNumber call.entry.context = 57)
    (step : Engine.step P s (.reply answers) = .next u es) :
    ∃ v last returned, Fork.execute.run {kernel := s.external,answers,cpu := Engine.cpuInfo P} = .ok (v,last) ∧
      (Edge.mk s (.reply answers) u es).call = some ⟨pid1,57,Engine.syscallArguments call.entry.context,some v.toInt⟩ ∧
      (v.toInt < 0 ∨ (1 < v.toInt ∧ v.toInt < pidMaxLimit)) ∧ u.external = last.kernel.setTask pid1 returned := by
  obtain ⟨v,last,returned,raw,seen,bounds,post,_⟩ := fork_return_state inv mi pending nr step
  exact ⟨v,last,returned,raw,seen,bounds,post⟩

theorem forkCopies_quiet_of_reply {h s w u es answers tid args} (inv : Invariant installed h s w)
    (mi : MachineInv s) {call : KernelData.PendingSyscall s.external pid1}
    (pending : s.external.pendingSyscall? pid1 = some call) (nr : Engine.syscallNumber call.entry.context = 57)
    (step : Engine.step P s (.reply answers) = .next u es)
    (observed : (Edge.mk s (.reply answers) u es).call = some ⟨pid1,57,args,some (Int.ofNat tid.val)⟩) :
    ForkCopies s u tid call ∧
      ∀ t, u.external.task? tid = some t → t.signalPending = false ∧
        (u.external.process? tid.toProcessId).bind Process.groupExit = none := by
  obtain ⟨v,last,returned,raw,seen,bounds,finalKernel⟩ := fork_return_rows inv mi pending nr step
  have signed : v.toInt = Int.ofNat tid.val :=
    Option.some.inj (congrArg Call.result (Option.some.inj (seen.symm.trans observed)))
  rw [signed] at bounds
  rcases bounds with negative | ⟨pos,small⟩
  · exact (Int.not_lt.mpr (Int.natCast_nonneg _) negative).elim
  have lo : 1 < tid.val := Int.ofNat_lt.mp pos
  have hi : tid.val < pidMaxLimit := Int.ofNat_lt.mp small
  have other : tid ≠ pid1 := fun equal => by have := congrArg Tid.val equal; change tid.val = 1 at this; omega
  obtain ⟨rest,answer,fresh⟩ := fork_answer_of_positive call.selected (by rw [signed]; exact Int.ofNat_lt.mpr (Nat.zero_lt_of_lt lo)) raw
  rw [signed] at answer fresh
  have value : v = BitVec.ofNat 64 tid.val := by simpa using congrArg (BitVec.ofInt 64) signed
  rw [answer,value] at raw
  obtain ⟨p,entry,group,space,table,fs,task,phase,proc,vm,ft,cwd,spec⟩ := fork_success_lookups raw
  obtain ⟨sel,found,issued⟩ := pendingSyscall_lookup call
  have taskAt : s.external.currentTask? = some call.task := by simp [KernelData.currentTask?,sel,found]
  cases Option.some.inj (task.symm.trans taskAt)
  cases Task.Phase.syscall.inj (phase.symm.trans issued)
  obtain ⟨child,created,parked,_,_,ftCopy,fsCopy,openFiles,pipes,nsmRequests,_⟩ :=
    fork_created_resources sel taskAt issued proc vm ft cwd spec tid.val lo hi fresh rest (Engine.cpuInfo P) raw
  have createdAt : u.external.task? tid = some child := by
    simpa [finalKernel,task?_setTask,other,Ne.symm other] using created
  constructor
  · refine ⟨⟨lo,hi⟩,⟨child,table,fs,?_,parked,?_,?_,?_,?_⟩,?_,?_,?_⟩
    · exact createdAt
    · simpa only [KernelData.currentFileTable?,taskAt,Option.bind_some] using ft
    · simpa only [finalKernel,KernelData.setTask,KernelData.fileTable?] using ftCopy
    · simpa only [KernelData.currentFsContext?,taskAt,Option.bind_some] using cwd
    · simpa only [finalKernel,KernelData.setTask,KernelData.fsContext?] using fsCopy
    · simpa only [finalKernel,KernelData.setTask] using openFiles
    · simpa only [finalKernel,KernelData.setTask] using pipes
    · simpa only [finalKernel,KernelData.setTask] using nsmRequests
  · intro t foundChild
    cases Option.some.inj (createdAt.symm.trans foundChild)
    have signals := fork_handler_signal_state sel taskAt issued proc vm ft cwd spec tid.val lo hi fresh rest (Engine.cpuInfo P) raw
    have clear := signals.1.1
    change (last.kernel.task? tid).any _ = true at clear
    rw [created] at clear
    simp only [Option.any_some,Bool.and_eq_true,Bool.not_eq_true'] at clear
    obtain ⟨⟨⟨empty,wake⟩,_⟩,_⟩ := clear
    have queued : child.pendingSignals = [] := List.isEmpty_iff.mp empty
    refine ⟨by simp [Task.signalPending,Task.unblockedSignals,queued,wake],?_⟩
    have unmarked := signals.2.2.2.1
    change (last.kernel.process? tid.toProcessId).any _ = false at unmarked
    rw [finalKernel]
    change (last.kernel.process? tid.toProcessId).bind Process.groupExit = none
    cases group : last.kernel.process? tid.toProcessId with
    | none => rfl
    | some g =>
      rw [group] at unmarked
      simp only [Option.any_some,Bool.or_eq_false_iff] at unmarked
      exact Option.isNone_iff_eq_none.mp (Option.isSome_eq_false_iff.mp unmarked.1)

theorem forkCopies_of_reply {h s w u es answers tid args} (inv : Invariant installed h s w)
    (mi : MachineInv s) {call : KernelData.PendingSyscall s.external pid1}
    (pending : s.external.pendingSyscall? pid1 = some call) (nr : Engine.syscallNumber call.entry.context = 57)
    (step : Engine.step P s (.reply answers) = .next u es)
    (observed : (Edge.mk s (.reply answers) u es).call = some ⟨pid1,57,args,some (Int.ofNat tid.val)⟩) :
    ForkCopies s u tid call :=
  (forkCopies_quiet_of_reply inv mi pending nr step observed).1

theorem ForkCopies.descriptors {s u tid call} (copy : ForkCopies s u tid call) (fd : Nat) :
    descriptorFile? u tid fd = descriptorFile? s pid1 fd ∧
      descriptorCloexec u tid fd = descriptorCloexec s pid1 fd := by
  obtain ⟨child,files,fs,found,_,old,table,_,_⟩ := copy.tables
  simp [descriptorFile?,descriptorCloexec,found,(pendingSyscall_lookup call).2.1,old,table,
    FileTable.copy,copy.openFiles]

theorem ForkCopies.rootCwd {s u tid call} (copy : ForkCopies s u tid call) (root : RootCwd s pid1) :
    RootCwd u tid := by
  obtain ⟨child,files,fs,found,_,_,_,old,cwd⟩ := copy.tables
  obtain ⟨parent,parentFs,parentAt,fsAt,root⟩ := root
  cases Option.some.inj (parentAt.symm.trans (pendingSyscall_lookup call).2.1)
  cases Option.some.inj (fsAt.symm.trans old)
  exact ⟨child,fs,found,cwd,root⟩

theorem ForkCopies.pipeState {s u tid call} (copy : ForkCopies s u tid call) (p : PipeId) :
    u.external.pipeHasWriter p = s.external.pipeHasWriter p ∧
    u.external.pipeHasReader p = s.external.pipeHasReader p ∧
    Llama2c.pipeBytes u p = Llama2c.pipeBytes s p := by
  simp [KernelData.pipeHasWriter,KernelData.pipeHasReader,Llama2c.pipeBytes,KernelData.pipe?,
    copy.openFiles,copy.pipes]

/-- The three descriptors and their pipe contents immediately before fork.
The preparation proof supplies each observation in PID 1's own state. -/
structure PreparedPipes (s : KernelState) (p : AttemptChannels) : Prop where
  input : descriptorFile? s pid1 2 = some (Llama2c.pipeFile p.input 0)
  output : descriptorFile? s pid1 5 = some (Llama2c.pipeFile p.output 1)
  status : descriptorFile? s pid1 p.statusFd = some (Llama2c.pipeFile p.status 1)
  word : taskBytes s pid1 0x451094 (leBytes 4 p.statusFd)
  distinct : p.input ≠ p.output ∧ p.status ≠ p.input ∧ p.status ≠ p.output
  closed : s.external.pipeHasWriter p.input = false
  reader : s.external.pipeHasReader p.output = true
  linesReady : Llama2c.pipeBytes s p.input = (lines p.request).toList
  outputEmpty : Llama2c.pipeBytes s p.output = []
  statusEmpty : Llama2c.pipeBytes s p.status = []
  /-- The request sits in at most one buffer of the input queue. -/
  chunk : ∃ row, s.external.pipe? p.input = some row ∧ row.buffers.length ≤ 1

/-- The authenticated request at the fork stays a prefix of the read stream
after appending the reply, with the same key witness. -/
theorem forkRequest_snoc {h i req weights} (old : ChildFds.ForkRequest h i req weights) (e : Edge) :
    ChildFds.ForkRequest (h ++ [e]) i req weights := by
  obtain ⟨ghost,keys,cs,kw,afterLoad,afterWeights,consumed,wit,loaded,chunk,path⟩ := old
  refine ⟨ghost,keys,cs,kw,afterLoad,afterWeights,?_,fun sk eq => (wit sk eq).snoc e,loaded,chunk,path⟩
  intro X
  rw [Contracts.Reply.readsOf_snoc,ByteArray.append_assoc]
  exact consumed _

/-- Stage zero from the actual two descriptors and the close-on-exec flags.
The table argument works for arbitrary tasks, in particular the parked
child at the reply. -/
private theorem tableZero {s : KernelState} {tid : Tid} {fi fo : OpenFile} {a b : PipeId}
    (input : descriptorFile? s tid 2 = some fi) (output : descriptorFile? s tid 5 = some fo)
    (targetI : fi.target = .pipe a) (statusI : fi.status = 0)
    (targetO : fo.target = .pipe b) (statusO : fo.status = 1) (distinct : a ≠ b)
    (flags : ∀ fd flag, descriptorCloexec s tid fd = some flag → flag = true) :
    SetupTable s tid 0 := by
  obtain ⟨task,table,ei,ht,hd,slotI,fileI⟩ :=
    (privconst% ProvableZdr.Gate.Proof.Machine.ExtraDefs ProvableZdr.Gate.Proof.Extra.descriptorFile_entry) input
  obtain ⟨task',table',eo,ht',hd',slotO,fileO⟩ :=
    (privconst% ProvableZdr.Gate.Proof.Machine.ExtraDefs ProvableZdr.Gate.Proof.Extra.descriptorFile_entry) output
  cases Option.some.inj (ht.symm.trans ht')
  cases Option.some.inj (hd.symm.trans hd')
  have closed fd (entry : DescriptorEntry) (slot : table.descriptors.get? fd = some entry) :
      entry.closeOnExec = true := by
    apply flags fd
    rw [Std.TreeMap.get?_eq_getElem?] at slot
    simp [descriptorCloexec,ht,hd,slot]
  have ci := closed 2 ei slotI
  have co := closed 5 eo slotO
  obtain ⟨i,flagI⟩ := ei
  obtain ⟨o,flagO⟩ := eo
  cases ci
  cases co
  refine ⟨task,table,i,o,a,b,fi,fo,ht,hd,fileI,targetI,statusI,fileO,targetO,statusO,
    distinct,by decide,?_,by simp,by simp,by simp,fun _ => slotI,slotO⟩
  intro fd entry slot
  simp [closed fd entry slot]

private theorem copiedWord {s u : KernelState} {tid : Tid} {a n v : Nat}
    (fork_child_bytes : ∀ a n, (a,n) ∈ ([(0x4479c8,8),(0x451080,4),(0x45108c,4),(0x451094,4)] : List (Nat × Nat)) →
      ∀ j < n, taskByte u tid (a+j) = taskByte s pid1 (a+j))
    (range : (a,n) ∈ ([(0x4479c8,8),(0x451080,4),(0x45108c,4),(0x451094,4)] : List (Nat × Nat)))
    (old : taskBytes s pid1 a (leBytes n v)) : taskBytes u tid a (leBytes n v) :=
  fun j bound => (fork_child_bytes a n range j (by simpa [leBytes] using bound)).trans (old j bound)

/-- The setup component starts directly at the child's parked zero return.
The two open-file descriptions come from the pending fork's issue history. -/
theorem ForkCopies.setupZero {s u : KernelState} {tid : Tid} {call : KernelData.PendingSyscall s.external pid1}
    (copy : ForkCopies s u tid call) (source : PendingForkAt s)
    (nr : Engine.syscallNumber call.entry.context = 57) (sp : (call.entry.context.get .rsp).toNat = 0x4479c8)
    (files : Pid1Cases.ForkDescriptors s)
    (fork_child_bytes : ∀ a n, (a,n) ∈ ([(0x4479c8,8),(0x451080,4),(0x45108c,4),(0x451094,4)] : List (Nat × Nat)) →
      ∀ j < n, taskByte u tid (a+j) = taskByte s pid1 (a+j)) :
    SetupTable u tid 0 ∧ ∀ r, taskResume? u tid = some r → r.pending = false ∧
      ∃ row ∈ armRows, row.1 = r.pc ∧ row.2.2.holds u tid r.ctx row.2.1 0 := by
  obtain ⟨_,ht,issued⟩ := pendingSyscall_lookup call
  obtain ⟨base,ip,ret,wordI,wordO,flags,distinct⟩ := source _ _ ht issued nr
  obtain ⟨child,_,_,found,parked,_⟩ := copy.tables
  obtain ⟨fi,fo,a,b,hi,ho,ti,si,to_,so⟩ := files
  have table := tableZero ((copy.descriptors 2).1.trans hi) ((copy.descriptors 5).1.trans ho)
    ti si to_ so (distinct _ _ _ _ hi ho ti to_) (fun fd flag hit => flags fd flag ((copy.descriptors fd).2.symm.trans hit))
  have inWord := copiedWord fork_child_bytes (by decide : (0x451080,4) ∈ _) wordI
  have outWord := copiedWord fork_child_bytes (by decide : (0x45108c,4) ∈ _) wordO
  rw [sp] at ret
  have retWord := copiedWord fork_child_bytes (by decide : (0x4479c8,8) ∈ _) ret
  let ctx := call.entry.complete 0
  have ip' : ctx.RIP.toNat = 0x400216 := ip
  have sp' : (ctx.get .rsp).toNat = 0x4479c8 := by
    exact (congrArg BitVec.toNat (Vector.getElem_set_ne (by decide) (by decide) (by decide) :
      (ctx.get .rsp) = call.entry.context.get .rsp)).trans sp
  have bx : (ctx.get .rbx).toNat = 0x44e040 := by
    exact (congrArg BitVec.toNat (Vector.getElem_set_ne (by decide) (by decide) (by decide) :
      (ctx.get .rbx) = call.entry.context.get .rbx)).trans base
  have zero : (ctx.get .rax).toNat = 0 := by simp [ctx,Contracts.Attempt.complete_rax]
  have row : ∃ row ∈ armRows, row.1 = 0x400216 ∧ row.2.2.holds u tid ctx row.2.1 0 := by
    refine ⟨(0x400216,0,{rax0 := true,base := true,ret := some 0x4037aa}),List.mem_cons_self,rfl,?_⟩
    simpa [ArmRegs.holds,zero,bx,inWord,outWord,sp'] using retWord
  refine ⟨table,?_⟩
  intro r saved
  have parkedResume : taskResume? u tid = some ⟨false,ctx.RIP.toNat,ctx⟩ := by
    simp [taskResume?,found,parked,ctx]
  cases Option.some.inj (parkedResume.symm.trans saved)
  exact ⟨rfl,ip' ▸ row⟩

/-- Seed the child at the fork's zero return. The byte hypothesis covers
only the actual stack word and the three session words. -/
theorem birth_of_fork {h : List Edge} {e : Edge} {tid : Tid} {p : AttemptChannels}
    {call : KernelData.PendingSyscall e.before.external pid1}
    (free : outstandingChild h = none)
    (observed : ∃ args, e.call = some ⟨pid1,57,args,some (Int.ofNat tid.val)⟩)
    (ref : e.before.external.pendingSyscall? pid1 = some call)
    (nr : Engine.syscallNumber call.entry.context = 57)
    (copy : ForkCopies e.before e.after tid call) (source : PendingForkAt e.before)
    (sp : (call.entry.context.get .rsp).toNat = 0x4479c8)
    (fork_child_bytes : ∀ a n, (a,n) ∈ ([(0x4479c8,8),(0x451080,4),(0x45108c,4),(0x451094,4)] : List (Nat × Nat)) →
      ∀ j < n, taskByte e.after tid (a+j) = taskByte e.before pid1 (a+j))
    (registered : ∃ q, (monAt installed (h ++ [e])).active = some p.attempt ∧
      (monAt installed (h ++ [e])).attempts[p.attempt]? = some q ∧ q.child = some tid ∧
      q.pipes[0]? = some p.input ∧ q.pipes[1]? = some p.output ∧ q.pipes[2]? = some p.status)
    (request : ChildFds.ForkRequest h p.attempt p.request p.weights)
    (root : RootCwd e.before pid1) (prep : PreparedPipes e.before p) :
    Birth h e tid p ∧ Holds rules tid p (.setup 0) e.after := by
  obtain ⟨_,ht,issued⟩ := pendingSyscall_lookup call
  obtain ⟨_,_,_,_,_,flags,_⟩ := source _ _ ht issued nr
  obtain ⟨child,_,_,found,parked,_⟩ := copy.tables
  have statusWord := copiedWord fork_child_bytes (by decide : (0x451094,4) ∈ _) prep.word
  obtain ⟨table,ready⟩ := copy.setupZero source nr sp
    ⟨_,_,p.input,p.output,prep.input,prep.output,rfl,rfl,rfl,rfl⟩ fork_child_bytes
  have input := (copy.descriptors 2).1.trans prep.input
  have output := (copy.descriptors 5).1.trans prep.output
  have status := (copy.descriptors p.statusFd).1.trans prep.status
  have cwd := copy.rootCwd root
  refine ⟨⟨free,copy.bounds.1,observed,⟨call,ref,nr,child,found,parked⟩,registered,forkRequest_snoc request e,
    prep.distinct.1,prep.distinct.2.1,prep.distinct.2.2,cwd,input,output,status,statusWord,
    (copy.pipeState _).1.trans prep.closed,(copy.pipeState _).2.1.trans prep.reader,
    (copy.pipeState _).2.2.trans prep.linesReady,(copy.pipeState _).2.2.trans prep.outputEmpty,
    (copy.pipeState _).2.2.trans prep.statusEmpty,
    by obtain ⟨row,at_,small⟩ := prep.chunk
       exact ⟨row,by simpa only [KernelData.pipe?,copy.pipes] using at_,small⟩⟩,?_⟩
  have allFlags fd flag (hflag : descriptorCloexec e.after tid fd = some flag) : flag = true :=
    flags fd flag ((copy.descriptors fd).2.symm.trans hflag)
  obtain ⟨t,tab,entry,taskAt,fileAt,desc,_⟩ :=
    (privconst% ProvableZdr.Gate.Proof.Machine.ExtraDefs ProvableZdr.Gate.Proof.Extra.descriptorFile_entry) status
  have flag : descriptorCloexec e.after tid p.statusFd = some entry.closeOnExec := by
    rw [Std.TreeMap.get?_eq_getElem?] at desc
    simp [descriptorCloexec,taskAt,fileAt,desc]
  have close : descriptorCloexec e.after tid p.statusFd = some true := (allFlags _ _ flag) ▸ flag
  have pos : Position e.after tid p (.setup 0) := fun r saved => .inl (ready r saved)
  refine ⟨⟨pos,?_⟩,?_⟩
  · intro _ task en w lookup blocked
    cases Option.some.inj (found.symm.trans lookup)
    cases parked.symm.trans blocked
  · intro r saved
    exact ⟨table,.inl (ready r saved),cwd,input,output,status,close⟩

end ProvableZdr.Gate.Proof.Extra.ChildTrack
