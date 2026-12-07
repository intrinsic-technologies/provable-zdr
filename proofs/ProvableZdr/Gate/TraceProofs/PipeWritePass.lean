import ProvableZdr.Gate.TraceProofs.ReplyDispatch
import ProvableZdr.Gate.TraceProofs.RegularReadvImport
import LinuxUserProofs.Process.PipeVectorTransfer
import LinuxUserProofs.VM.Close

/-! The model's first pipe write pass, restated publicly so both kernels can follow it. -/
namespace ProvableZdr.Gate.FrameProofs.PipePass
open ProvableZdr.Spec ProvableZdr.Spec.Gate

open LinuxUser LinuxUser.Syscalls LinuxUser.Syscalls.Files
open LinuxUserProofs LinuxUserProofs.VM LinuxUserProofs.EngineProjection

def pipeOf (id : PipeId) : SysM LinuxUser.Pipe := do
  let some pipe := (← get).kernel.pipe? id | throw (.gap "pipe target is absent")
  return pipe

def setPipe (id : PipeId) (pipe : LinuxUser.Pipe) : SysM Unit :=
  modifyKernel fun kernel => { kernel with pipes := kernel.pipes.insert id pipe }

def nonBlockingWaitGap : Stop :=
  .gap "a blocked pipe read or write whose description has become non-blocking"

/-- A write that queues a new buffer for an outside reader through an `O_DIRECT` description
(lean-x86). -/
def directGap : Stop :=
  .gap "a pipe write that queues a packet buffer (O_DIRECT)"

def notifyReaders (id : PipeId) : SysM Unit :=
  modifyKernel (·.notifyPipeReaders id (Poll.readableMask.setWidth 32))

def notifyWriters (id : PipeId) : SysM Unit :=
  modifyKernel (·.notifyPipeWriters id (Poll.writableMask.setWidth 32))

def writeResult (written : Nat) (error : Errno) : BitVec 64 :=
  if written == 0 then error.result else BitVec.ofNat 64 written

def notifyAfterWrite (id : PipeId) (first : Bool) : SysM Unit := do
  notifyReaders id
  if !first && ((← get).kernel.pipe? id).any (!·.isFull) then notifyWriters id

/-- The pass once its injected failure, if any, has been read: the chunk loop, the queue update
and the return, block or `EAGAIN` that follows. -/
def passTail (file : OpenFileId) (opened : OpenFile) (id : PipeId) (buffers : List UserBuffer)
    (count written : Nat) (first : Bool) (pipe : LinuxUser.Pipe) (failure : Option (Nat × Errno × Nat)) :
    SysM Outcome := do
  let wasEmpty := pipe.isEmpty
  let chunks := pipe.writeChunks count first
  let merges := first && pipe.mergeLength count != 0
  let mut remaining := buffers
  let mut pipe := pipe
  let mut placed := 0
  let mut stopped : Option Errno := none
  for (size, index) in chunks.zipIdx do
    let merge := merges && index == 0
    let chosen := (failure.filter fun (atIndex, _) => atIndex == index).map Prod.snd
    let error := chosen.map Prod.fst
    if error == some Errno.ENOMEM then
      if merge || pipe.cachedPages != 0 then throw (.input .invalid)
      stopped := error
      break
    unless merge do pipe := { pipe with cachedPages := pipe.cachedPages - 1 }
    let some bytes ← readBuffers remaining size (chosen.map Prod.snd) | do
      if failure.isSome && error.isNone then throw (.input .invalid)
      unless merge do pipe := pipe.recyclePages 1
      stopped := some Errno.EFAULT
      break
    if !merge && pipe.externalReaders != 0 && opened.hasFlag OpenFlags.O_DIRECT then
      throw directGap
    pipe := if merge then pipe.merge bytes else pipe.push bytes
    remaining := advanceBuffers remaining size
    placed := placed + size
  setPipe id pipe
  let written := written + placed
  if let some error := stopped then
    notifyAfterWrite id first
    return .returns (writeResult written error)
  if placed == count then
    notifyAfterWrite id first
    return .returns (BitVec.ofNat 64 written)
  if opened.hasFlag OpenFlags.O_NONBLOCK then
    if first then
      notifyAfterWrite id true
      return .returns (writeResult written Errno.EAGAIN)
    throw nonBlockingWaitGap
  if placed != 0 && (← getCurrentTask).signalPending then
    notifyAfterWrite id first
    return .returns (BitVec.ofNat 64 written)
  if wasEmpty then notifyReaders id
  block (match remaining with
    | [b] => .pipeWrite file (BitVec.ofNat 64 b.address) (count - placed) written
    | _ => .pipeWritev file remaining (count - placed) written)

/-- The failure a pass's `WriteChoice` injects, as the copy loop reads it: the copy index, the
errno, and for `EFAULT` the faulting segment. -/
def failureOf {n : Nat} : Syscalls.Pipe.WriteChoice n → Option (Nat × Errno × Nat)
  | .copied => none
  | .faulted index segment => some (index.val, Errno.EFAULT, segment)
  | .outOfMemory index => some (index.val, Errno.ENOMEM, 0)

/-- The pass reads its injected failure (`WriteChoice.read`, lean-x86), then runs the copy loop
over it (`passTail`). -/
def writePass (file : OpenFileId) (opened : OpenFile) (id : PipeId) (buffers : List UserBuffer)
    (count written : Nat) (first : Bool) : SysM Outcome := do
  let pipe ← pipeOf id
  let kernel := (← get).kernel
  if !kernel.pipeHasReader id then
    let sent ← Tkill.send (← getCurrent) (← getCurrentTask) Signal.SIGPIPE Signal.SI_USER
    notifyAfterWrite id first
    if sent matches .exits then return .exits
    return .returns (writeResult written Errno.EPIPE)
  let choice ← Syscalls.Pipe.WriteChoice.read (pipe.writeChunks count first).length
  passTail file opened id buffers count written first pipe (failureOf choice)

/-- The model's private `writePass`, word for word. `writePassChoice_eq` puts it in the shape above. -/
def writePassChoice (file : OpenFileId) (opened : OpenFile) (id : PipeId) (buffers : List UserBuffer)
    (count written : Nat) (first : Bool) : SysM Outcome := do
  let pipe ← pipeOf id
  let kernel := (← get).kernel
  if !kernel.pipeHasReader id then
    let sent ← Tkill.send (← getCurrent) (← getCurrentTask) Signal.SIGPIPE Signal.SI_USER
    notifyAfterWrite id first
    if sent matches .exits then return .exits
    return .returns (writeResult written Errno.EPIPE)
  let wasEmpty := pipe.isEmpty
  let chunks := pipe.writeChunks count first
  let merges := first && pipe.mergeLength count != 0
  let choice ← Syscalls.Pipe.WriteChoice.read chunks.length
  let mut remaining := buffers
  let mut pipe := pipe
  let mut placed := 0
  let mut stopped : Option Errno := none
  for (size, index) in chunks.zipIdx do
    let merge := merges && index == 0
    if let .outOfMemory failing := choice then
      if failing.val == index then
        if merge || pipe.cachedPages != 0 then throw (.input .invalid)
        stopped := some Errno.ENOMEM
        break
    let faultSegment := match choice with
      | .faulted failing segment => if failing.val == index then some segment else none
      | .copied | .outOfMemory _ => none
    unless merge do pipe := { pipe with cachedPages := pipe.cachedPages - 1 }
    let some bytes ← readBuffers remaining size faultSegment | do
      if choice != .copied && faultSegment.isNone then throw (.input .invalid)
      unless merge do pipe := pipe.recyclePages 1
      stopped := some Errno.EFAULT
      break
    -- Linux tests the description's `O_DIRECT` only as it queues a new buffer (`is_packetized`).
    if !merge && pipe.externalReaders != 0 && opened.hasFlag OpenFlags.O_DIRECT then
      throw (.gap "a pipe write that queues a packet buffer (O_DIRECT)")
    pipe := if merge then pipe.merge bytes else pipe.push bytes
    remaining := advanceBuffers remaining size
    placed := placed + size
  setPipe id pipe
  let written := written + placed
  if let some error := stopped then
    notifyAfterWrite id first
    return .returns (writeResult written error)
  if placed == count then
    notifyAfterWrite id first
    return .returns (BitVec.ofNat 64 written)
  if opened.hasFlag OpenFlags.O_NONBLOCK then
    if first then
      notifyAfterWrite id true
      return .returns (writeResult written Errno.EAGAIN)
    throw nonBlockingWaitGap
  if placed != 0 && (← getCurrentTask).signalPending then
    notifyAfterWrite id first
    return .returns (BitVec.ofNat 64 written)
  -- Before sleeping on `wr_wait`, Linux `fs/pipe.c` (`anon_pipe_write`) wakes `rd_wait` only when
  -- `was_empty` (unlike `out:` in `notifyAfterWrite`, which also checks `pipe->poll_usage`).
  if wasEmpty then notifyReaders id
  block (match remaining with
    | [b] => .pipeWrite file (BitVec.ofNat 64 b.address) (count - placed) written
    | _ => .pipeWritev file remaining (count - placed) written)

theorem writePassChoice_eq (file : OpenFileId) (opened : OpenFile) (id : PipeId) (buffers : List UserBuffer)
    (count written : Nat) (first : Bool) :
    writePassChoice file opened id buffers count written first =
      writePass file opened id buffers count written first := by
  unfold writePassChoice writePass passTail
  refine bind_congr fun pipe => ?_
  refine bind_congr fun st => ?_
  dsimp only
  split
  · rfl
  · refine bind_congr fun choice => ?_
    congr 1
    · congr 1
      funext ⟨size, index⟩ ⟨remaining, q, placed, stopped⟩
      cases choice with
      | copied => simp [failureOf, directGap]
      | faulted i seg =>
        have fault : Errno.EFAULT.val ≠ Errno.ENOMEM.val := by decide
        by_cases here : i.val = index
        · subst here
          simp [failureOf, Option.filter, directGap, fault]
        · simp [failureOf, Option.filter, here, directGap]
      | outOfMemory i =>
        by_cases here : i.val = index
        · subst here
          simp [failureOf, Option.filter]
        · simp [failureOf, Option.filter, here, directGap]

/-- The scalar pipe write is the first pass over its single capped buffer. -/
theorem write_eq (file : OpenFileId) (opened : OpenFile) (id : PipeId) (buffer count : BitVec 64) :
    Syscalls.Pipe.write file opened id buffer count =
      (if (min count.toNat Files.maxRwCount == 0) = true then pure (.returns 0) else
        writePass file opened id [⟨buffer.toNat, min count.toNat Files.maxRwCount⟩]
          (min count.toNat Files.maxRwCount) 0 true) := by
  rw [← writePassChoice_eq]
  rfl

/-- The vector pipe write is the first pass over the imported buffers. -/
theorem vector_eq (file : OpenFileId) (opened : OpenFile) (id : PipeId) (address : BitVec 64)
    (count : BitVec 32) :
    Syscalls.Pipe.vector file opened id address count true =
      (do match ← importUserIovecs address count.toNat with
          | .failed error => return .returns error.result
          | .empty => return .returns 0
          | .imported iter => writePass file opened id iter.buffers iter.request 0 true) := by
  simp only [← writePassChoice_eq]
  rfl

/-- One handler program followed in the joint and the solo context. Either the joint run stops
without asking for a stack growth, or both return the same value and answer suffix. -/
inductive Sim (g : Option (List (AddressSpaceId × Nat))) (cpu : CpuInfo) {α : Type}
    (Q : α → KernelData → KernelData → Prop) :
    Except Stop (α × Context) → Except Stop (α × Context) → Prop where
  | refused (stop : Stop) (other : Except Stop (α × Context))
      (quiet : ∀ a b c d, stop ≠ .input (.grewStack a b c d)) : Sim g cpu Q (.error stop) other
  | both (x : α) (kj ks : KernelData) (rest : List Answer) (post : Q x kj ks) :
      Sim g cpu Q (.ok (x,⟨kj,rest,[],g,cpu⟩)) (.ok (x,⟨ks,rest,[],g,cpu⟩))

theorem Sim.bind {g cpu} {α β : Type} {Q : α → KernelData → KernelData → Prop}
    {R : β → KernelData → KernelData → Prop} {mj ms : SysM α} {fj fs : α → SysM β} {cj cs : Context}
    (first : Sim g cpu Q (mj.run cj) (ms.run cs))
    (next : ∀ x kj ks rest, Q x kj ks →
      Sim g cpu R ((fj x).run ⟨kj,rest,[],g,cpu⟩) ((fs x).run ⟨ks,rest,[],g,cpu⟩)) :
    Sim g cpu R ((mj >>= fj).run cj) ((ms >>= fs).run cs) := by
  simp only [StateT.run_bind]
  generalize mj.run cj = l at first ⊢
  generalize ms.run cs = r at first ⊢
  cases first with
  | refused stop other quiet => exact .refused stop _ quiet
  | both x kj ks rest post => exact next x kj ks rest post

theorem Sim.weaken {g cpu} {α : Type} {Q R : α → KernelData → KernelData → Prop} {l r}
    (h : Sim g cpu Q l r) (imp : ∀ x kj ks, Q x kj ks → R x kj ks) : Sim g cpu R l r := by
  cases h with
  | refused stop other quiet => exact .refused stop _ quiet
  | both x kj ks rest post => exact .both x kj ks rest (imp _ _ _ post)

/-- Follow one loop in both contexts while neither kernel changes. `Inv` describes the state
before each remaining element and `Fin` a state the loop left early. -/
theorem Sim.forIn {g cpu} {j s : KernelData} {α β : Type} (f : α → β → SysM (ForInStep β))
    (Inv : List α → β → Prop) (Fin : β → Prop)
    (step : ∀ x xs b answers, Inv (x :: xs) b →
      Sim g cpu (fun r kj ks => kj = j ∧ ks = s ∧
          match r with | .yield b' => Inv xs b' | .done b' => Fin b')
        ((f x b).run ⟨j,answers,[],g,cpu⟩) ((f x b).run ⟨s,answers,[],g,cpu⟩))
    (xs : List α) (b : β) (answers : List Answer) (start : Inv xs b) :
    Sim g cpu (fun b' kj ks => kj = j ∧ ks = s ∧ (Inv [] b' ∨ Fin b'))
      ((forIn xs b f).run ⟨j,answers,[],g,cpu⟩) ((forIn xs b f).run ⟨s,answers,[],g,cpu⟩) := by
  induction xs generalizing b answers with
  | nil => exact .both b j s answers ⟨rfl,rfl,.inl start⟩
  | cons x xs ih =>
    rw [List.forIn_cons]
    apply Sim.bind (step x xs b answers start)
    rintro r kj ks rest ⟨rfl,rfl,post⟩
    cases r with
    | done b' => exact .both b' kj ks rest ⟨rfl,rfl,.inr post⟩
    | yield b' => exact ih b' rest post

/-- The caller's source bytes as each kernel's own current address space reads them. -/
structure SourcePair (j s : KernelData) where
  jointSpace : AddressSpace
  soloSpace : AddressSpace
  jointSelected : j.currentSpace? = some jointSpace
  soloSelected : s.currentSpace? = some soloSpace
  same : ∀ addr len, jointSpace.readBytes j.backing addr len = soloSpace.readBytes s.backing addr len

theorem ok_bind {α β : Type} (a : α) (f : α → Except Stop β) : (Except.ok a >>= f) = f a := rfl

theorem getAddressSpace_run {k : KernelData} {space : AddressSpace} (selected : k.currentSpace? = some space)
    (answers : List Answer) (g : Option (List (AddressSpaceId × Nat))) (cpu : CpuInfo) :
    getAddressSpace.run ⟨k,answers,[],g,cpu⟩ = .ok (space,⟨k,answers,[],g,cpu⟩) := by
  simp [getAddressSpace, StateT.run_bind, selected]
  rfl

/-- Every piece of the buffers passes the model's user-access check without an answer. -/
def Readable (k : KernelData) (buffers : List UserBuffer) : Prop :=
  ∀ b ∈ buffers, ∀ off n, off + n ≤ b.length → AccessOk k .read (b.address + off) n

theorem readBuffers_sim {g cpu} {j s : KernelData} (src : SourcePair j s) (bufs : List UserBuffer)
    (n : Nat) (seg : Option Nat) (answers : List Answer) (rj : Readable j bufs) (rs : Readable s bufs) :
    Sim g cpu (fun _ kj ks => kj = j ∧ ks = s)
      ((readBuffers bufs n seg).run ⟨j,answers,[],g,cpu⟩)
      ((readBuffers bufs n seg).run ⟨s,answers,[],g,cpu⟩) := by
  unfold readBuffers
  apply Sim.bind (Q := fun _ kj ks => kj = j ∧ ks = s)
  · refine (Sim.forIn _ (fun xs _ => ∀ b ∈ xs, b ∈ bufs) (fun _ => True) ?_ bufs _ answers
      (fun _ h => h)).weaken (fun _ _ _ h => ⟨h.1,h.2.1⟩)
    intro x xs b answers mem
    obtain ⟨r, segment, remaining, parts⟩ := b
    dsimp only
    cases zero : remaining == 0 with
    | true => exact .both _ _ _ _ ⟨rfl,rfl,trivial⟩
    | false =>
    cases short : min remaining x.length == 0 with
    | true => exact .both _ _ _ _ ⟨rfl,rfl,fun b h => mem b (List.mem_cons_of_mem _ h)⟩
    | false =>
    have inside := mem x List.mem_cons_self
    have aj := checkUserAccess_run_of_ok (growths := g) (cpu := cpu) j .read x.address
      (min remaining x.length) answers (by simpa using rj x inside 0 _ (by omega))
    have as := checkUserAccess_run_of_ok (growths := g) (cpu := cpu) s .read x.address
      (min remaining x.length) answers (by simpa using rs x inside 0 _ (by omega))
    simp only [Bool.false_eq_true, ↓reduceIte]
    apply Sim.bind (Q := fun _ kj ks => kj = j ∧ ks = s)
    · rw [aj, as]; exact .both _ _ _ _ ⟨rfl,rfl⟩
    rintro ⟨⟩ kj ks rest ⟨rfl,rfl⟩
    cases fault : seg == some segment with
    | true => exact .both _ _ _ _ ⟨rfl,rfl,trivial⟩
    | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, StateT.run_bind, getAddressSpace_run src.jointSelected,
      getAddressSpace_run src.soloSelected, ok_bind, StateT.run_get, pure_bind, src.same]
    generalize (if AddressSpace.isUserRange x.address (min remaining x.length) = true then
      src.soloSpace.readBytes ks.backing x.address (min remaining x.length) else none) = found
    cases found with
    | none => exact .both _ _ _ _ ⟨rfl,rfl,trivial⟩
    | some bytes => exact .both _ _ _ _ ⟨rfl,rfl,fun b h => mem b (List.mem_cons_of_mem _ h)⟩
  · rintro x kj ks rest ⟨rfl,rfl⟩
    obtain ⟨r, segment, remaining, parts⟩ := x
    dsimp only
    cases r with
    | some v => exact .both _ _ _ _ ⟨rfl,rfl⟩
    | none =>
      cases some : seg.isSome with
      | true => exact .refused _ _ (fun _ _ _ _ => nofun)
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        split <;> exact .both _ _ _ _ ⟨rfl,rfl⟩

theorem Readable.advance {k : KernelData} {bufs : List UserBuffer} (h : Readable k bufs) (n : Nat) :
    Readable k (advanceBuffers bufs n) := by
  induction bufs generalizing n with
  | nil => exact h
  | cons b rest ih =>
    unfold advanceBuffers
    split
    · intro c mem off m fit
      rcases List.mem_cons.mp mem with rfl | later
      · have := h b List.mem_cons_self (n + off) m (by dsimp only at fit; omega)
        simpa only [Nat.add_assoc] using this
      · exact h c (List.mem_cons_of_mem _ later) off m fit
    · exact ih (fun c mem => h c (List.mem_cons_of_mem _ mem)) _

theorem pipeOf_run {k : KernelData} {id : PipeId} {q : LinuxUser.Pipe} (found : k.pipe? id = some q)
    (answers : List Answer) (g : Option (List (AddressSpaceId × Nat))) (cpu : CpuInfo) :
    (pipeOf id).run ⟨k,answers,[],g,cpu⟩ = .ok (q,⟨k,answers,[],g,cpu⟩) := by
  simp only [pipeOf, StateT.run_bind, StateT.run_get, pure_bind, found]
  rfl

/-- What a returning first pass did. Both kernels receive the same queue and return value. -/
inductive Choice where
  /-- Every requested byte was placed. -/
  | written (pipe : LinuxUser.Pipe) (count : Nat)
  /-- An injected or actual `EFAULT`, or an `ENOMEM`, stopped the pass after `count` bytes. -/
  | stopped (pipe : LinuxUser.Pipe) (count : Nat) (error : Errno)
  /-- A nonblocking description filled the pipe after `count` bytes: the count, or `EAGAIN`. -/
  | again (pipe : LinuxUser.Pipe) (count : Nat)
  /-- No reader: the discarded `SIGPIPE` and `EPIPE`. -/
  | broken

/-- The complete kernel change of a returning first pass on pipe `id`. -/
def Choice.kernel (k : KernelData) (id : PipeId) : Choice → KernelData
  | .written pipe _ | .stopped pipe _ _ | .again pipe _ =>
    ({k with pipes := k.pipes.insert id pipe} : KernelData).notifyPipeReaders id (Poll.readableMask.setWidth 32)
  | .broken => k.notifyPipeReaders id (Poll.readableMask.setWidth 32)

theorem getCurrent_run {k : KernelData} {tid : Tid} (current : k.current = some tid)
    (answers : List Answer) (g : Option (List (AddressSpaceId × Nat))) (cpu : CpuInfo) :
    getCurrent.run ⟨k,answers,[],g,cpu⟩ = .ok (tid,⟨k,answers,[],g,cpu⟩) := by
  simp [getCurrent, StateT.run_bind, current]
  rfl

theorem getCurrentTask_run {k : KernelData} {tid : Tid} {task : Task} (current : k.current = some tid)
    (found : k.task? tid = some task)
    (answers : List Answer) (g : Option (List (AddressSpaceId × Nat))) (cpu : CpuInfo) :
    getCurrentTask.run ⟨k,answers,[],g,cpu⟩ = .ok (task,⟨k,answers,[],g,cpu⟩) := by
  simp [getCurrentTask, StateT.run_bind, KernelData.currentTask?, current, found]
  rfl

theorem readAnswer_run (k : KernelData) (a : Answer) (rest : List Answer)
    (g : Option (List (AddressSpaceId × Nat))) (cpu : CpuInfo) :
    readAnswer.run ⟨k,a :: rest,[],g,cpu⟩ = .ok (a,⟨k,rest,[],g,cpu⟩) := rfl

theorem discard_readAnswer_run (k : KernelData) (a : Answer) (rest : List Answer)
    (g : Option (List (AddressSpaceId × Nat))) (cpu : CpuInfo) :
    (discard readAnswer : SysM Unit).run ⟨k,a :: rest,[],g,cpu⟩ = .ok ((),⟨k,rest,[],g,cpu⟩) := rfl

theorem setPipe_run (k : KernelData) (id : PipeId) (q : LinuxUser.Pipe) (answers : List Answer)
    (g : Option (List (AddressSpaceId × Nat))) (cpu : CpuInfo) :
    (setPipe id q).run ⟨k,answers,[],g,cpu⟩ =
      .ok ((),⟨{k with pipes := k.pipes.insert id q},answers,[],g,cpu⟩) := rfl

theorem notifyAfterWrite_run (k : KernelData) (id : PipeId) (answers : List Answer)
    (g : Option (List (AddressSpaceId × Nat))) (cpu : CpuInfo) :
    (notifyAfterWrite id true).run ⟨k,answers,[],g,cpu⟩ =
      .ok ((),⟨k.notifyPipeReaders id (Poll.readableMask.setWidth 32),answers,[],g,cpu⟩) := rfl


theorem peekAnswers_run (k : KernelData) (answers : List Answer) (m : Nat)
    (g : Option (List (AddressSpaceId × Nat))) (cpu : CpuInfo) :
    (peekAnswers m).run ⟨k,answers,[],g,cpu⟩ = .ok (answers.take m,⟨k,answers,[],g,cpu⟩) := rfl

theorem throw_run {α : Type} (e : Stop) (ctx : Context) : (throw e : SysM α).run ctx = .error e := rfl

theorem pure_run {α : Type} (a : α) (ctx : Context) : (pure a : SysM α).run ctx = .ok (a, ctx) := rfl

/-- `WriteChoice.read` reads answers only: on every kernel it stops at the same error, which is no
stack growth, or gives the same choice and answer suffix. -/
theorem writeChoice_read_run (n : Nat) (answers : List Answer) :
    (∃ stop, (∀ a b c d, stop ≠ .input (.grewStack a b c d)) ∧
      ∀ (k : KernelData) g cpu, (Syscalls.Pipe.WriteChoice.read n).run ⟨k,answers,[],g,cpu⟩ = .error stop) ∨
    (∃ c rest, ∀ (k : KernelData) g cpu,
      (Syscalls.Pipe.WriteChoice.read n).run ⟨k,answers,[],g,cpu⟩ = .ok (c,⟨k,rest,[],g,cpu⟩)) := by
  have invalid : ∀ a b c d, Stop.input .invalid ≠ .input (.grewStack a b c d) :=
    fun _ _ _ _ h => nomatch h
  rcases answers with _ | ⟨a, _ | ⟨b, rest⟩⟩
  · exact .inr ⟨.copied, [], fun _ _ _ => rfl⟩
  · exact .inr ⟨.copied, [a], fun _ _ _ => by cases a <;> rfl⟩
  · cases a <;> cases b
    all_goals try exact .inr ⟨.copied, _, fun _ _ _ => rfl⟩
    rename_i index error
    by_cases within : index < n
    · by_cases nomem : error = Errno.ENOMEM
      · subst nomem
        refine .inr ⟨.outOfMemory ⟨index, within⟩, rest, fun k g cpu => ?_⟩
        (simp [Syscalls.Pipe.WriteChoice.read, peekAnswers_run, ok_bind, discard_readAnswer_run, within,
          pure_run] <;> rfl)
      · have nomem' : ¬ error.val = Errno.ENOMEM.val := fun h => nomem (Subtype.ext h)
        by_cases fault : error = Errno.EFAULT
        · subst fault
          have ne : ¬ Errno.EFAULT.val = Errno.ENOMEM.val := by decide
          rcases rest with _ | ⟨c, rest'⟩
          · refine .inr ⟨.faulted ⟨index, within⟩ 0, [], fun k g cpu => ?_⟩
            (simp [Syscalls.Pipe.WriteChoice.read, peekAnswers_run, ok_bind, discard_readAnswer_run, within,
              pure_run, ne] <;> rfl)
          · by_cases isval : ∃ segment, c = .value segment
            · obtain ⟨segment, rfl⟩ := isval
              refine .inr ⟨.faulted ⟨index, within⟩ segment, rest', fun k g cpu => ?_⟩
              (simp [Syscalls.Pipe.WriteChoice.read, peekAnswers_run, ok_bind, discard_readAnswer_run, within,
                pure_run, ne] <;> rfl)
            · refine .inr ⟨.faulted ⟨index, within⟩ 0, c :: rest', fun k g cpu => ?_⟩
              cases c
              all_goals first
                | exact absurd ⟨_, rfl⟩ isval
                | (simp [Syscalls.Pipe.WriteChoice.read, peekAnswers_run, ok_bind, discard_readAnswer_run,
                    within, pure_run, ne] <;> rfl)
        · have fault' : ¬ error.val = Errno.EFAULT.val := fun h => fault (Subtype.ext h)
          refine .inl ⟨.input .invalid, invalid, fun k g cpu => ?_⟩
          (simp [Syscalls.Pipe.WriteChoice.read, peekAnswers_run, ok_bind, discard_readAnswer_run, within,
            throw_run, nomem', fault'] <;> rfl)
    · refine .inl ⟨.input .invalid, invalid, fun k g cpu => ?_⟩
      (simp [Syscalls.Pipe.WriteChoice.read, peekAnswers_run, ok_bind, discard_readAnswer_run, within, throw_run] <;> rfl)

/-- Two address spaces related by the child-page renaming read the same source bytes. -/
def SourcePair.ofChildSpace {j s : KernelData} {rho : PageRenaming} {a b : AddressSpace}
    (related : ChildSpace rho a b j.backing s.backing) (ja : MappedPagesAllocated a j.backing)
    (sa : MappedPagesAllocated b s.backing) (js : j.currentSpace? = some a) (ss : s.currentSpace? = some b) :
    SourcePair j s :=
  ⟨a, b, js, ss, related.readBytes ja sa⟩

/-- What every returning pass leaves outside the queue and the epoll wake-ups. -/
theorem Choice.kept {k : KernelData} (no : NoKvm k) (id : PipeId) (c : Choice) :
    (c.kernel k id).current = k.current ∧ (c.kernel k id).tasks = k.tasks ∧
      (c.kernel k id).spaces = k.spaces ∧ (c.kernel k id).backing = k.backing ∧ NoKvm (c.kernel k id) := by
  cases c with
  | broken => exact ⟨rfl, rfl, rfl, rfl, noKvm_mapEpolls no _⟩
  | written pipe count | stopped pipe count error | again pipe count =>
    exact ⟨rfl, rfl, rfl, rfl, noKvm_mapEpolls (k := {k with pipes := k.pipes.insert id pipe}) ⟨no.files, no.vms⟩ _⟩

end ProvableZdr.Gate.FrameProofs.PipePass
