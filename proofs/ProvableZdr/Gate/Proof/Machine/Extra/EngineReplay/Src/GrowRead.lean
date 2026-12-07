import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.GrowCopy
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.ReadDataReply
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.LiveSiteExtra
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.StdinRead
import LinuxUserProofs.Process.PipeVectorTransfer

/-! # `read` and `readv` of the input pipe, through every stack growth

The pipe read copies a prefix of the queue to user memory and removes what it copied. Both
machines hold queues with the same chunks (`StdinReadLayout`), no writer and room, so both copy
the same bytes (`scatter_step`) and remove the same length. `readIter_step` pairs the read after
its descriptor; `pipeVector_step` adds the import of the iovec array (`WriteCopy.import_step`).
`stdinReplyGrowing` is the reply of both calls, through `growRetryReply`.

No access fact of either machine is an input. -/

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay.Src
open Spec Spec.Gate ProvableZdr.Gate.FrameProofs LinuxUser LinuxUserPrelude LinuxUser.Syscalls LinuxUser.Syscalls.Files
open LinuxUserProofs LinuxUserProofs.EngineProjection LinuxUserProofs.VM
open WriteCopy (Step failures)

private theorem okBind {α β : Type} (x : α) (f : α → Except Stop β) :
    (Except.ok x >>= f) = f x := rfl

/-- Copy (`LinuxUser.Syscalls.Pipe.pipeOf`, private). -/
private def getQueue (id : PipeId) : SysM LinuxUser.Pipe := do
  let some q := (← get).kernel.pipe? id | throw (.gap "pipe target is absent")
  return q

private theorem queueFound (ctx : Context) {id q} (found : ctx.kernel.pipe? id = some q) :
    (getQueue id).run ctx = .ok (q, ctx) := by
  simp only [getQueue, StateT.run_bind, StateT.run_get, pure_bind, found]
  rfl

/-- Copy (`LinuxUser.Syscalls.Pipe.readPass`, private). -/
private def readPass (file : OpenFileId) (opened : OpenFile) (id : PipeId) (buffers : List UserBuffer)
    (count : Nat) (first : Bool) : SysM Outcome := do
  let pipe ← getQueue id
  if pipe.isEmpty then
    if !(← get).kernel.pipeHasWriter id then return .returns 0
    if opened.hasFlag OpenFlags.O_NONBLOCK then
      throw (.gap "a blocked pipe read or write whose description has become non-blocking")
    return ← block (match buffers with
      | [b] => .pipeRead file (BitVec.ofNat 64 b.address) count
      | _ => .pipeReadv file buffers count)
  let bytes := pipe.peek count
  let copied ← readCount
  discard <| scatterWithCount buffers bytes copied
  let { copied, .. } ← Pipe.ReadChoice.ofCount bytes.length copied
  let consumed := pipe.consumedLength count copied
  let after := pipe.consume consumed
  modifyKernel fun kernel => { kernel with pipes := kernel.pipes.insert id after }
  if pipe.isFull && after.buffers.length < pipe.buffers.length then
    modifyKernel (·.notifyPipeWriters id (Poll.writableMask.setWidth 32))
  if !first && !after.isEmpty then modifyKernel (·.notifyPipeReaders id (Poll.readableMask.setWidth 32))
  return .returns (if consumed == 0 then Errno.EFAULT.result else BitVec.ofNat 64 consumed)

/-- Copy (`LinuxUser.Syscalls.Pipe.readIterator`, private). -/
private def readIter (file : OpenFileId) (opened : OpenFile) (id : PipeId)
    (buffers : List UserBuffer) (count : Nat) : SysM Outcome := do
  if count == 0 then return .returns 0
  let pipe ← getQueue id
  if pipe.isEmpty && (← get).kernel.pipeHasWriter id && opened.hasFlag OpenFlags.O_NONBLOCK then
    return .returns Errno.EAGAIN.result
  readPass file opened id buffers count true

private theorem read_eq (file : OpenFileId) (opened : OpenFile) (id : PipeId) (buffer count : BitVec 64) :
    Syscalls.Pipe.read file opened id buffer count =
      readIter file opened id [⟨buffer.toNat,min count.toNat maxRwCount⟩] (min count.toNat maxRwCount) := rfl

private theorem vector_eq (file : OpenFileId) (opened : OpenFile) (id : PipeId) (address : BitVec 64)
    (count : BitVec 32) :
    Syscalls.Pipe.vector file opened id address count false =
      (importUserIovecs address count.toNat >>= fun result => match result with
        | .failed error => pure (.returns error.result)
        | .empty => pure (.returns 0)
        | .imported iter => readIter file opened id iter.buffers iter.request) := rfl

/-- The end of a read that copied `copied` bytes out of the queue `p`. -/
private def finishRead (id : PipeId) (p : LinuxUser.Pipe) (count copied : Nat) : SysM Outcome := do
  modifyKernel fun kernel => { kernel with pipes := kernel.pipes.insert id (p.consume (p.consumedLength count copied)) }
  return .returns (if p.consumedLength count copied == 0 then Errno.EFAULT.result
    else BitVec.ofNat 64 (p.consumedLength count copied))

private theorem finishRead_run (id : PipeId) (p : LinuxUser.Pipe) (count copied : Nat) (k : KernelData)
    (answers : List Answer) (g) (cpu : CpuInfo) :
    (finishRead id p count copied).run ⟨k,answers,[],g,cpu⟩ =
      .ok (.returns (if p.consumedLength count copied == 0 then Errno.EFAULT.result
          else BitVec.ofNat 64 (p.consumedLength count copied)),
        ⟨{k with pipes := k.pipes.insert id (p.consume (p.consumedLength count copied))},answers,[],g,cpu⟩) := rfl

/-- A read of nothing, or of a drained queue without a writer, returns 0 and keeps the kernel. -/
private theorem readIter_idle (k : KernelData) (file : OpenFileId) (opened : OpenFile) (id : PipeId)
    (buffers : List UserBuffer) (count : Nat) (answers : List Answer) (g) (cpu : CpuInfo) {q : LinuxUser.Pipe}
    (found : k.pipe? id = some q) (closed : k.pipeHasWriter id = false)
    (idle : count = 0 ∨ q.isEmpty = true) :
    (readIter file opened id buffers count).run ⟨k,answers,[],g,cpu⟩ = .ok (.returns 0,⟨k,answers,[],g,cpu⟩) := by
  have lookup := queueFound (⟨k,answers,[],g,cpu⟩ : Context) found
  by_cases zero : count = 0
  · subst zero; rfl
  have drained : q.isEmpty = true := idle.resolve_left zero
  simp only [readIter,readPass,beq_iff_eq,zero,ite_false,StateT.run_bind,lookup,okBind,StateT.run_get,pure_bind,
    drained,closed,Bool.and_false,Bool.false_and,Bool.false_eq_true,Bool.not_false,ite_true]
  rfl

/-- lean-x86: a read of a nonempty queue reads the copied count first, scatters that
prefix, then checks the count against the bytes. -/
private def readData (id : PipeId) (q : LinuxUser.Pipe) (buffers : List UserBuffer) (count : Nat) :
    SysM Outcome := do
  let copied ← readCount
  discard <| scatterWithCount buffers (q.peek count) copied
  let choice ← Pipe.ReadChoice.ofCount (q.peek count).length copied
  finishRead id q count choice.copied

/-- A read out of a nonempty queue with room is the count, one scatter of its prefix, then the
removal. -/
private theorem readIter_data (k : KernelData) (file : OpenFileId) (opened : OpenFile) (id : PipeId)
    (buffers : List UserBuffer) (count : Nat) (answers : List Answer) (g) (cpu : CpuInfo) {q : LinuxUser.Pipe}
    (found : k.pipe? id = some q) (positive : count ≠ 0) (nonempty : q.isEmpty = false)
    (room : q.isFull = false) :
    (readIter file opened id buffers count).run ⟨k,answers,[],g,cpu⟩ =
      (readData id q buffers count).run ⟨k,answers,[],g,cpu⟩ := by
  have lookup := queueFound (⟨k,answers,[],g,cpu⟩ : Context) found
  simp only [readIter,readPass,readData,beq_iff_eq,positive,ite_false,StateT.run_bind,lookup,okBind,StateT.run_get,
    pure_bind,nonempty,Bool.false_and,Bool.false_eq_true,room,Bool.not_true,finishRead]
  all_goals rfl

/-- Both machines read the same count answer. -/
private theorem readCount_step {ji si : AddressSpaceId} {cpu : CpuInfo} {kj ks : KernelData}
    (answers : List Answer) («ends» : List Nat) :
    Step ji si cpu (fun x y kj' ks' => x = y ∧ kj' = kj ∧ ks' = ks)
      (readCount.run ⟨kj,answers,[],failures ji «ends»,cpu⟩)
      (readCount.run ⟨ks,answers,[],failures si «ends»,cpu⟩) := by
  cases answers with
  | nil => exact .refused _ _ (fun _ _ _ _ => nofun)
  | cons head tail =>
    cases head with
    | value n => exact .both n n kj ks «ends» tail ⟨rfl,rfl,rfl⟩
    | _ => exact .refused _ _ (fun _ _ _ _ => nofun)

private theorem discard_run {γ : Type} (m : SysM γ) (c : Context) :
    (discard m).run c = (m >>= fun _ => pure PUnit.unit).run c := rfl

/-- A paired action whose value is dropped. -/
private theorem discard_step {α β : Type} {ji si : AddressSpaceId} {cpu : CpuInfo} {mj : SysM α} {ms : SysM β}
    {cj cs : Context} {Q : α → β → KernelData → KernelData → Prop}
    (h : Step ji si cpu Q (mj.run cj) (ms.run cs)) :
    Step ji si cpu (fun _ _ kj ks => ∃ x y, Q x y kj ks) ((discard mj).run cj) ((discard ms).run cs) := by
  rw [discard_run,discard_run]
  exact Step.bind h (fun x y kj ks «ends» rest q => .both _ _ _ _ «ends» rest ⟨x,y,q⟩)

/-- Both machines check the same count against the same number of bytes. -/
private theorem ofCount_step {ji si : AddressSpaceId} {cpu : CpuInfo} {kj ks : KernelData}
    (available count : Nat) (answers : List Answer) («ends» : List Nat) :
    Step ji si cpu (fun x y kj' ks' => x = y ∧ kj' = kj ∧ ks' = ks)
      ((Pipe.ReadChoice.ofCount available count).run ⟨kj,answers,[],failures ji «ends»,cpu⟩)
      ((Pipe.ReadChoice.ofCount available count).run ⟨ks,answers,[],failures si «ends»,cpu⟩) := by
  by_cases within : count ≤ available
  · simp only [Pipe.ReadChoice.ofCount,within,↓reduceDIte]
    exact .both _ _ kj ks «ends» answers ⟨rfl,rfl,rfl⟩
  · simp only [Pipe.ReadChoice.ofCount,within,↓reduceDIte]
    exact .refused _ _ (fun _ _ _ _ => nofun)

/-- Queues with the same chunks are empty, full and read alike. -/
private theorem payloadSame {left right : LinuxUser.Pipe}
    (buffers : left.buffers.map LinuxUser.Pipe.Buffer.bytes = right.buffers.map LinuxUser.Pipe.Buffer.bytes) :
    left.isEmpty = right.isEmpty ∧ left.isFull = right.isFull ∧ ∀ n, left.peek n = right.peek n := by
  have length := congrArg List.length buffers
  simp only [List.length_map] at length
  refine ⟨?_, by simp [LinuxUser.Pipe.isFull, LinuxUser.Pipe.freeSlots, length], ?_⟩
  · simpa [LinuxUser.Pipe.isEmpty, List.isEmpty_iff] using congrArg List.isEmpty buffers
  · intro n
    simp only [LinuxUser.Pipe.peek,List.flatMap_def,buffers]

/-- The kernels after a paired pipe read: unchanged, or renamed backing stores at the same cursors
and the same length removed from both queues. -/
inductive ReadAfter (rho : PageRenaming) (a b : AddressSpace) (j s : KernelData) (jid sid : PipeId)
    (p q : LinuxUser.Pipe) : Outcome → KernelData → KernelData → Prop where
  | kept (v : BitVec 64) : ReadAfter rho a b j s jid sid p q (.returns v) j s
  | consumed (v : BitVec 64) (jb sb : BackingStore) (used : Nat) (pages : ChildSpace rho a b jb sb)
      (jc : jb.nextPage = j.backing.nextPage) (sc : sb.nextPage = s.backing.nextPage)
      (same : (p.consume used).buffers.map LinuxUser.Pipe.Buffer.bytes =
        (q.consume used).buffers.map LinuxUser.Pipe.Buffer.bytes) :
      ReadAfter rho a b j s jid sid p q (.returns v)
        {j with backing := jb,pipes := j.pipes.insert jid (p.consume used)}
        {s with backing := sb,pipes := s.pipes.insert sid (q.consume used)}

/-- **The pipe read after its descriptor, paired.** -/
private theorem readIter_step {rho a b} {j s : KernelData} {jt st : Task} {cpu : CpuInfo}
    (frame : CopyFrame rho a b j s jt st) (pages : ChildSpace rho a b j.backing s.backing)
    {jid sid : PipeId} {p q : LinuxUser.Pipe} (jq : j.pipe? jid = some p) (sq : s.pipe? sid = some q)
    (layout : p.buffers.map LinuxUser.Pipe.Buffer.bytes = q.buffers.map LinuxUser.Pipe.Buffer.bytes)
    (room : p.isFull = false) (jclosed : j.pipeHasWriter jid = false) (sclosed : s.pipeHasWriter sid = false)
    (jfile sfile : OpenFileId) (jopened sopened : OpenFile) (buffers : List UserBuffer) (count : Nat)
    (answers : List Answer) («ends» : List Nat) :
    Step jt.space st.space cpu (fun x y kj ks => x = y ∧ ReadAfter rho a b j s jid sid p q x kj ks)
      ((readIter jfile jopened jid buffers count).run ⟨j,answers,[],failures jt.space «ends»,cpu⟩)
      ((readIter sfile sopened sid buffers count).run ⟨s,answers,[],failures st.space «ends»,cpu⟩) := by
  obtain ⟨emptyEq,fullEq,peek⟩ := payloadSame layout
  by_cases idle : count = 0 ∨ p.isEmpty = true
  · rw [readIter_idle j _ _ _ _ _ _ _ _ jq jclosed idle,
      readIter_idle s _ _ _ _ _ _ _ _ sq sclosed (idle.imp id fun e => emptyEq.symm.trans e)]
    exact .both _ _ _ _ «ends» _ ⟨rfl,.kept 0⟩
  have positive : count ≠ 0 := fun zero => idle (.inl zero)
  have nonempty : p.isEmpty = false := by
    cases e : p.isEmpty with
    | true => exact (idle (.inr e)).elim
    | false => rfl
  rw [readIter_data j _ _ _ _ _ _ _ _ jq positive nonempty room,
    readIter_data s _ _ _ _ _ _ _ _ sq positive (emptyEq.symm.trans nonempty) (fullEq.symm.trans room)]
  unfold readData
  rw [← peek count]
  -- lean-x86: the count is an answer read before the scatter, and checked after it.
  apply Step.bind (readCount_step answers «ends»)
  rintro n _ _ _ now rest ⟨rfl,rfl,rfl⟩
  apply Step.bind (discard_step (scatter_step frame (CopyPair.start pages) buffers (p.peek count) n rest now))
  rintro _ _ kj ks now rest ⟨_,_,_,jb,sb,rfl,rfl,kept,jc,sc⟩
  apply Step.bind (ofCount_step (p.peek count).length n rest now)
  rintro choice _ _ _ now rest ⟨rfl,rfl,rfl⟩
  obtain ⟨usedEq,remaining⟩ := pipe_read_consumption layout count choice.copied
  rw [← usedEq] at remaining
  rw [finishRead_run,finishRead_run,← usedEq]
  exact .both _ _ _ _ now _ ⟨rfl,.consumed _ jb sb _ kept jc sc remaining⟩

/-- **The pipe `read`, paired.** -/
theorem pipeRead_step {rho a b} {j s : KernelData} {jt st : Task} {cpu : CpuInfo}
    (frame : CopyFrame rho a b j s jt st) (pages : ChildSpace rho a b j.backing s.backing)
    {jid sid : PipeId} {p q : LinuxUser.Pipe} (jq : j.pipe? jid = some p) (sq : s.pipe? sid = some q)
    (layout : p.buffers.map LinuxUser.Pipe.Buffer.bytes = q.buffers.map LinuxUser.Pipe.Buffer.bytes)
    (room : p.isFull = false) (jclosed : j.pipeHasWriter jid = false) (sclosed : s.pipeHasWriter sid = false)
    (jfile sfile : OpenFileId) (jopened sopened : OpenFile) (buffer count : BitVec 64)
    (answers : List Answer) («ends» : List Nat) :
    Step jt.space st.space cpu (fun x y kj ks => x = y ∧ ReadAfter rho a b j s jid sid p q x kj ks)
      ((Syscalls.Pipe.read jfile jopened jid buffer count).run ⟨j,answers,[],failures jt.space «ends»,cpu⟩)
      ((Syscalls.Pipe.read sfile sopened sid buffer count).run ⟨s,answers,[],failures st.space «ends»,cpu⟩) := by
  rw [read_eq,read_eq]
  exact readIter_step frame pages jq sq layout room jclosed sclosed _ _ _ _ _ _ answers «ends»

/-- **The pipe `readv`, paired**, from the import of its array on. -/
theorem pipeVector_step {rho a b} {j s : KernelData} {jt st : Task} {cpu : CpuInfo}
    (frame : CopyFrame rho a b j s jt st) (pages : ChildSpace rho a b j.backing s.backing)
    (src : PipePass.SourcePair j s) (check : WriteCopy.Checks j s jt.space st.space cpu)
    {jid sid : PipeId} {p q : LinuxUser.Pipe} (jq : j.pipe? jid = some p) (sq : s.pipe? sid = some q)
    (layout : p.buffers.map LinuxUser.Pipe.Buffer.bytes = q.buffers.map LinuxUser.Pipe.Buffer.bytes)
    (room : p.isFull = false) (jclosed : j.pipeHasWriter jid = false) (sclosed : s.pipeHasWriter sid = false)
    (jfile sfile : OpenFileId) (jopened sopened : OpenFile) (address : BitVec 64) (count : BitVec 32)
    (small : count.toNat ≤ fastIovCount) (answers : List Answer) («ends» : List Nat) :
    Step jt.space st.space cpu (fun x y kj ks => x = y ∧ ReadAfter rho a b j s jid sid p q x kj ks)
      ((Syscalls.Pipe.vector jfile jopened jid address count false).run ⟨j,answers,[],failures jt.space «ends»,cpu⟩)
      ((Syscalls.Pipe.vector sfile sopened sid address count false).run ⟨s,answers,[],failures st.space «ends»,cpu⟩) := by
  rw [vector_eq,vector_eq]
  apply Step.bind (WriteCopy.import_step src check address count.toNat small answers «ends»)
  rintro result _ kj ks now rest ⟨rfl,rfl,rfl⟩
  cases result with
  | failed error => exact .both _ _ _ _ now _ ⟨rfl,.kept _⟩
  | empty => exact .both _ _ _ _ now _ ⟨rfl,.kept _⟩
  | imported iter => exact readIter_step frame pages jq sq layout room jclosed sclosed _ _ _ _ _ _ rest now

/-! ## The replies -/

private theorem mappedOfPtes {sp : AddressSpace} {store : BackingStore} (h : PtesAllocated sp store) :
    MappedPagesAllocated sp store := by
  intro v m id hit page
  simp only [AddressSpace.mapping?,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
    Option.some.injEq] at hit
  obtain ⟨pte,row,⟨⟨off,region⟩,_,rfl⟩⟩ := hit
  exact decide_eq_true (h v pte id row page)

/-- The input descriptor on a kernel that differs in its address spaces and backing store. -/
private def pipeFdAfter {k : KernelData} {raw : RawArguments} {id : PipeId} (fd : ReadPipeFd k raw id)
    (spaces backing) (sp : AddressSpace)
    (atSpace : ({k with spaces,backing} : KernelData).currentSpace? = some sp) :
    ReadPipeFd {k with spaces,backing} raw id where
  table := fd.table
  space := sp
  d := ⟨fd.d.descriptor,fd.d.entry,fd.d.openFile,fd.d.descriptorPresent,fd.d.openFilePresent⟩
  fd := fd.fd
  files := fd.files
  mapped := atSpace
  pipe := fd.pipe
  readable := fd.readable

/-- The two calls that read the input pipe. -/
inductive StdinCall where
  | scalar
  | vector

def StdinCall.number : StdinCall → BitVec 64
  | .scalar => Read.number
  | .vector => Readv.number

def StdinCall.body (raw : RawArguments) : StdinCall → SysM Outcome
  | .scalar => Read.execute (Read.Arguments.decode raw)
  | .vector => Readv.execute (Readv.Arguments.decode raw)

/-- **The reply of a `read` or `readv` of the input pipe**, through every growth and restart, with
the layout of the input pipes after it. For `read` the destination is a user range; for `readv`
the array is short. -/
theorem stdinReplyLayoutGrowing {b0 req weights} {run : ChildRun} {loaded past j s jt st e answers finish events}
    (call : StdinCall)
    (launch : runqLaunch gateElf b0 req weights run loaded) (ready : Sub.GenModel.EngineUserReady)
    (safe : Llama2c.PrefixSafe loaded run.tid soloPorts) (hist : AdmittedEdges loaded past s)
    (live : ∀ edge ∈ past, Ladder.exitStatus? edge.events = none)
    (site : ChildSyscallSiteSrc run loaded j s jt st e) (extra : LiveSiteExtra run loaded j s)
    (number : e.context.get .rax &&& 0xffffffff = call.number)
    (jl : ReadPipeFd j.external (Engine.syscallArguments e.context) run.source)
    (sl : ReadPipeFd s.external (Engine.syscallArguments e.context) soloPorts.source)
    (separate : run.source ≠ run.sink)
    (range : call = .scalar → AddressSpace.isUserRange (Engine.syscallArguments e.context).arg2.toNat
      (Engine.syscallArguments e.context).arg3.toNat = true)
    (small : call = .vector → ((Engine.syscallArguments e.context).arg3.setWidth 32).toNat ≤ fastIovCount)
    (actual : Engine.step P j (.reply answers) = .next finish events) :
    ∃ next, Engine.step P s (.reply answers) = .next next events ∧
      SameChildStep run.tid run.sink soloPorts.sink ⟨j,.reply answers,finish,events⟩
        ⟨s,.reply answers,next,events⟩ ∧
      runSem run (engineSocketView finish) next ∧ StdinReadLayout run finish next := by
  have bare := site.toChildSyscallSite
  let Q : KernelData → KernelData → Prop := fun kj ks =>
    ∃ p q, kj.pipe? run.source = some p ∧ ks.pipe? soloPorts.source = some q ∧
      p.buffers.map LinuxUser.Pipe.Buffer.bytes = q.buffers.map LinuxUser.Pipe.Buffer.bytes ∧ p.buffers.length ≤ 1
  suffices one : ∀ kj ks ans, RoundSite run j.external s.external kj ks →
      Step jt.space st.space (Engine.cpuInfo P)
        (fun x y kj' ks' => x = y ∧ RoundPost run e j.external s.external x kj' ks' ∧
          ∀ v, x = .returns v → Q kj' ks')
        ((call.body (Engine.syscallArguments e.context)).run ⟨kj,ans,[],failures jt.space [],Engine.cpuInfo P⟩)
        ((call.body (Engine.syscallArguments e.context)).run ⟨ks,ans,[],failures st.space [],Engine.cpuInfo P⟩) by
    obtain ⟨next,step,same,sem,kj,ks,⟨jtasks,jeq⟩,⟨stasks,seq⟩,p,q,jp,sq,bytes,single⟩ :=
      growRetryReplyWith Q launch ready safe hist live bare (call.body (Engine.syscallArguments e.context))
        (fun k ans => by rw [number]; cases call <;> rfl) one actual
    exact ⟨next,step,same,sem,p,q,by rw [jeq]; exact jp,by rw [seq]; exact sq,bytes,single⟩
  intro kj ks ans mem
  obtain ⟨ext,files,⟨jsp,jbk,rfl⟩,⟨ssp,sbk,rfl⟩⟩ := mem
  obtain ⟨p,q,jp,sq,layout,single⟩ := extra.stdinLayout
  have room := extra.stdinRoom jp
  let kj : KernelData := {j.external with spaces := jsp,backing := jbk}
  let ks : KernelData := {s.external with spaces := ssp,backing := sbk}
  obtain ⟨x,y,rho,js,ss,rel⟩ := ext.pages
  have jtask : kj.currentTask? = some jt := by
    change j.external.currentTask? = _; simp [KernelData.currentTask?,bare.joint.current,bare.joint.found]
  have stask : ks.currentTask? = some st := by
    change s.external.currentTask? = _; simp [KernelData.currentTask?,bare.solo.current,bare.solo.found]
  have js : kj.currentSpace? = some x := js
  have ss : ks.currentSpace? = some y := ss
  have jspace : kj.space? jt.space = some x := by
    simpa only [KernelData.currentSpace?,jtask,Option.bind_some] using js
  have sspace : ks.space? st.space = some y := by
    simpa only [KernelData.currentSpace?,stask,Option.bind_some] using ss
  obtain ⟨readOnly,jalloc,salloc,limits⟩ := ext.extra.repair.selected jt st x y bare.joint.found bare.solo.found
    jspace sspace
  have lj : NoKvm kj := ⟨bare.joint.kvm.files,bare.joint.kvm.vms⟩
  have ls : NoKvm ks := ⟨bare.solo.kvm.files,bare.solo.kvm.vms⟩
  have frame : CopyFrame rho x y kj ks jt st := ⟨mappedOfPtes jalloc,mappedOfPtes salloc,jtask,stask,jspace,sspace,
    readOnly,limits,ext.extra.repair.minimum,ext.extra.repair.guardGap⟩
  have pages : ChildSpace rho x y kj.backing ks.backing := rel
  have jq : kj.pipe? run.source = some p := jp
  have sqAt : ks.pipe? soloPorts.source = some q := sq
  have jclosed : kj.pipeHasWriter run.source = false := extra.stdinClosed.1
  have sclosed : ks.pipeHasWriter soloPorts.source = false := extra.stdinClosed.2
  let jd := pipeFdAfter jl jsp jbk x js
  let sd := pipeFdAfter sl ssp sbk y ss
  have rawStep : Step jt.space st.space (Engine.cpuInfo P)
      (fun u v kj' ks' => u = v ∧ ReadAfter rho x y kj ks run.source soloPorts.source p q u kj' ks')
      ((call.body (Engine.syscallArguments e.context)).run ⟨kj,ans,[],failures jt.space [],Engine.cpuInfo P⟩)
      ((call.body (Engine.syscallArguments e.context)).run ⟨ks,ans,[],failures st.space [],Engine.cpuInfo P⟩) := by
    cases call with
    | scalar =>
      have inside := range rfl
      change Step _ _ _ _ ((Read.execute (Read.Arguments.decode _)).run _) ((Read.execute (Read.Arguments.decode _)).run _)
      rw [scalar_read_pipe ⟨kj,ans,[],failures jt.space [],Engine.cpuInfo P⟩ jd.d (Read.Arguments.decode _) jd.fd
          jd.files jd.mapped jd.pipe jd.readable inside,
        scalar_read_pipe ⟨ks,ans,[],failures st.space [],Engine.cpuInfo P⟩ sd.d (Read.Arguments.decode _) sd.fd
          sd.files sd.mapped sd.pipe sd.readable inside]
      exact pipeRead_step frame pages jq sqAt layout room jclosed sclosed _ _ _ _ _ _ ans []
    | vector =>
      let src := PipePass.SourcePair.ofChildSpace rel (mappedOfPtes jalloc) (mappedOfPtes salloc) js ss
      have check : WriteCopy.Checks kj ks jt.space st.space (Engine.cpuInfo P) := fun address length answers «ends» =>
        WriteCopy.checkUserAccess_at rel jspace sspace jtask stask (mappedOfPtes jalloc) (mappedOfPtes salloc)
          limits ext.extra.repair.minimum ext.extra.repair.guardGap .read address length answers «ends» _
      change Step _ _ _ _ ((Readv.execute (Readv.Arguments.decode _)).run _)
        ((Readv.execute (Readv.Arguments.decode _)).run _)
      rw [PipeVector.readv_pipe ⟨kj,ans,[],failures jt.space [],Engine.cpuInfo P⟩ jd.d (Readv.Arguments.decode _)
          jd.fd jd.files jd.mapped jd.pipe jd.readable,
        PipeVector.readv_pipe ⟨ks,ans,[],failures st.space [],Engine.cpuInfo P⟩ sd.d (Readv.Arguments.decode _)
          sd.fd sd.files sd.mapped sd.pipe sd.readable]
      exact pipeVector_step frame pages src check jq sqAt layout room jclosed sclosed _ _ _ _ _ _ (small rfl) ans []
  apply WriteCopy.Step.mapPost rawStep
  rintro out _ left right ⟨rfl,h⟩
  refine ⟨rfl,?_⟩
  cases h with
  | kept v => exact ⟨.returned v kj ks ext files rfl rfl rfl rfl lj ls,fun _ _ => ⟨p,q,jq,sqAt,layout,single⟩⟩
  | consumed v jb sb used kept jc sc remaining =>
    refine ⟨.returned v _ _
      (liveExternal_source_read ext js ss (Nat.le_of_eq jc.symm) (Nat.le_of_eq sc.symm) kept
        separate (by decide : soloPorts.source ≠ soloPorts.sink) _ _)
      (OpenAgree.source_read files jb sb _ _ _ _) rfl rfl rfl rfl ⟨lj.files,lj.vms⟩ ⟨ls.files,ls.vms⟩,
      fun _ _ => ⟨p.consume used,q.consume used,?_,?_,remaining,
        Nat.le_trans (consume_length_le p used) single⟩⟩
    · simp [KernelData.pipe?,Std.TreeMap.get?_eq_getElem?,Std.TreeMap.getElem?_insert_self]
    · simp [KernelData.pipe?,Std.TreeMap.get?_eq_getElem?,Std.TreeMap.getElem?_insert_self]

/-- The reply of a `read` or `readv` of the input pipe. -/
theorem stdinReplyGrowing {b0 req weights} {run : ChildRun} {loaded past j s jt st e answers finish events}
    (call : StdinCall)
    (launch : runqLaunch gateElf b0 req weights run loaded) (ready : Sub.GenModel.EngineUserReady)
    (safe : Llama2c.PrefixSafe loaded run.tid soloPorts) (hist : AdmittedEdges loaded past s)
    (live : ∀ edge ∈ past, Ladder.exitStatus? edge.events = none)
    (site : ChildSyscallSiteSrc run loaded j s jt st e) (extra : LiveSiteExtra run loaded j s)
    (number : e.context.get .rax &&& 0xffffffff = call.number)
    (jl : ReadPipeFd j.external (Engine.syscallArguments e.context) run.source)
    (sl : ReadPipeFd s.external (Engine.syscallArguments e.context) soloPorts.source)
    (separate : run.source ≠ run.sink)
    (range : call = .scalar → AddressSpace.isUserRange (Engine.syscallArguments e.context).arg2.toNat
      (Engine.syscallArguments e.context).arg3.toNat = true)
    (small : call = .vector → ((Engine.syscallArguments e.context).arg3.setWidth 32).toNat ≤ fastIovCount)
    (actual : Engine.step P j (.reply answers) = .next finish events) :
    ReplyPair run j s finish answers events := by
  obtain ⟨next,step,same,sem,_⟩ := stdinReplyLayoutGrowing call launch ready safe hist live site extra number jl sl
    separate range small actual
  exact ⟨next,step,same,sem⟩

/-- The input pipes after a paired `read` or `readv` of the input pipe hold the same chunks, at
most one: both machines removed the same length. -/
theorem stdinLayoutGrowing {b0 req weights} {run : ChildRun} {loaded past j s jt st e answers finish events next}
    (call : StdinCall)
    (launch : runqLaunch gateElf b0 req weights run loaded) (ready : Sub.GenModel.EngineUserReady)
    (safe : Llama2c.PrefixSafe loaded run.tid soloPorts) (hist : AdmittedEdges loaded past s)
    (live : ∀ edge ∈ past, Ladder.exitStatus? edge.events = none)
    (site : ChildSyscallSiteSrc run loaded j s jt st e) (extra : LiveSiteExtra run loaded j s)
    (number : e.context.get .rax &&& 0xffffffff = call.number)
    (jl : ReadPipeFd j.external (Engine.syscallArguments e.context) run.source)
    (sl : ReadPipeFd s.external (Engine.syscallArguments e.context) soloPorts.source)
    (separate : run.source ≠ run.sink)
    (range : call = .scalar → AddressSpace.isUserRange (Engine.syscallArguments e.context).arg2.toNat
      (Engine.syscallArguments e.context).arg3.toNat = true)
    (small : call = .vector → ((Engine.syscallArguments e.context).arg3.setWidth 32).toNat ≤ fastIovCount)
    (actual : Engine.step P j (.reply answers) = .next finish events)
    (solo : Engine.step P s (.reply answers) = .next next events) :
    StdinReadLayout run finish next := by
  obtain ⟨other,step,_,_,layout⟩ := stdinReplyLayoutGrowing call launch ready safe hist live site extra number
    jl sl separate range small actual
  obtain ⟨rfl,_⟩ := Step.Result.next.inj (step.symm.trans solo)
  exact layout

end ProvableZdr.Gate.Proof.Extra.EngineReplay.Src
