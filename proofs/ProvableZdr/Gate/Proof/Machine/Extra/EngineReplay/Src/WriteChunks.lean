import ProvableZdr.Gate.TraceProofs.PipeWritePass

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay.Src.WriteChunks
open ProvableZdr.Gate.FrameProofs LinuxUser LinuxUser.Syscalls LinuxUser.Syscalls.Files

/-- The copy loop leaves both kernels in place until it commits the resulting pipe.
Its two accumulator values may retain different pipe nodes. The solo loop alone may stop at the
`O_DIRECT` packet gap (`PipePass.directGap`), which prefix safety rules out later. -/
inductive Copies (j s : KernelData) (g : Option (List (AddressSpaceId × Nat))) (cpu : CpuInfo)
    {α : Type} (R : α → α → Prop) :
    Except Stop (α × Context) → Except Stop (α × Context) → Prop where
  | refused (stop other) (quiet : ∀ a b c d, stop ≠ .input (.grewStack a b c d)) :
      Copies j s g cpu R (.error stop) other
  | copied (x y rest) (related : R x y) :
      Copies j s g cpu R (.ok (x,⟨j,rest,[],g,cpu⟩)) (.ok (y,⟨s,rest,[],g,cpu⟩))
  | gapped (other) : Copies j s g cpu R other (.error PipePass.directGap)

private theorem Copies.bind {j s g cpu} {α β : Type} {R : α → α → Prop} {Q : β → β → Prop}
    {mj ms : SysM α} {fj fs : α → SysM β} {cj cs : Context}
    (first : Copies j s g cpu R (mj.run cj) (ms.run cs))
    (next : ∀ x y rest, R x y →
      Copies j s g cpu Q ((fj x).run ⟨j,rest,[],g,cpu⟩) ((fs y).run ⟨s,rest,[],g,cpu⟩)) :
    Copies j s g cpu Q ((mj >>= fj).run cj) ((ms >>= fs).run cs) := by
  simp only [StateT.run_bind]
  generalize mj.run cj = l at first ⊢
  generalize ms.run cs = r at first ⊢
  cases first with
  | refused stop other quiet => exact .refused _ _ quiet
  | copied x y rest related => exact next x y rest related
  | gapped other => exact .gapped _

private def Iter {α : Type} (Q : α → α → Prop) : ForInStep α → ForInStep α → Prop
  | .done x, .done y | .yield x, .yield y => Q x y
  | _, _ => False

private theorem forIn {α β : Type} {j s g cpu} (fj fs : α → β → SysM (ForInStep β)) (Q : β → β → Prop)
    (step : ∀ x xj xs answers, Q xj xs → Copies j s g cpu (Iter Q)
      ((fj x xj).run ⟨j,answers,[],g,cpu⟩) ((fs x xs).run ⟨s,answers,[],g,cpu⟩))
    (xs : List α) (a b : β) (answers : List Answer) (start : Q a b) :
    Copies j s g cpu Q ((ForIn.forIn xs a fj).run ⟨j,answers,[],g,cpu⟩)
      ((ForIn.forIn xs b fs).run ⟨s,answers,[],g,cpu⟩) := by
  induction xs generalizing a b answers with
  | nil => exact .copied _ _ _ start
  | cons x xs ih =>
    rw [List.forIn_cons, List.forIn_cons]
    apply Copies.bind (step x a b answers start)
    intro l r rest paired
    cases l <;> cases r
    · exact .copied _ _ _ paired
    · exact False.elim paired
    · exact False.elim paired
    · exact ih _ _ _ paired

private theorem fromSim {j s g cpu} {α : Type} {l r : Except Stop (α × Context)}
    (sim : PipePass.Sim g cpu (fun _ kj ks => kj = j ∧ ks = s) l r) : Copies j s g cpu Eq l r := by
  cases sim with
  | refused _ _ quiet => exact .refused _ _ quiet
  | both _ _ _ _ post => obtain ⟨rfl,rfl⟩ := post; exact .copied _ _ _ rfl

abbrev Cursor := List UserBuffer × LinuxUser.Pipe × Nat × Option Errno

/-- The second pass's cursor: the first one's, with the second queue's node and outside readers
(`Pipe.externalReaders`, lean-x86). -/
def withNode (x : Cursor) (node : Recorded LinuxUser.Pipe.Node) (outside : Nat) : Cursor :=
  (x.1, {x.2.1 with node, externalReaders := outside}, x.2.2)

/-- The cursors agree up to the second queue's node and outside readers; the first queue keeps its
own outside readers. -/
private def Related (j s : KernelData) (node : Recorded LinuxUser.Pipe.Node) (outsideJ outsideS : Nat)
    (x y : Cursor) : Prop :=
  y = withNode x node outsideS ∧ x.2.1.externalReaders = outsideJ ∧
    PipePass.Readable j x.1 ∧ PipePass.Readable s x.1

theorem mergeNode (q : LinuxUser.Pipe) (bytes) (node) (outside) :
    ({q with node, externalReaders := outside} : LinuxUser.Pipe).merge bytes =
      {q.merge bytes with node, externalReaders := outside} := by
  cases last : q.buffers.getLast? <;> simp [LinuxUser.Pipe.merge,last]

theorem merge_outside (q : LinuxUser.Pipe) (bytes) : (q.merge bytes).externalReaders = q.externalReaders := by
  unfold LinuxUser.Pipe.merge
  split <;> rfl

def copyChunk (merges direct : Bool) (failure : Option (Nat × Errno × Nat))
    (chunk : Nat × Nat) (acc : Cursor) : SysM (ForInStep Cursor) := do
  let (size,index) := chunk
  let (remaining,queue,placed,stopped) := acc
  let merge := merges && index == 0
  let chosen := (failure.filter fun (atIndex, _) => atIndex == index).map Prod.snd
  let error := chosen.map Prod.fst
  if error == some Errno.ENOMEM then
    if merge || queue.cachedPages != 0 then throw (.input .invalid)
    return .done (remaining,queue,placed,error)
  let q := if !merge then {queue with cachedPages := queue.cachedPages - 1} else queue
  let some bytes ← readBuffers remaining size (chosen.map Prod.snd) | do
    if failure.isSome && error.isNone then throw (.input .invalid)
    return .done (remaining,if !merge then q.recyclePages 1 else q,placed,some Errno.EFAULT)
  if !merge && q.externalReaders != 0 && direct then throw PipePass.directGap
  return .yield (advanceBuffers remaining size,if merge then q.merge bytes else q.push bytes,placed+size,stopped)

private theorem copyChunk_pair {j s g cpu} (src : PipePass.SourcePair j s) (merges dJ dS : Bool) (failure)
    (node : Recorded LinuxUser.Pipe.Node) (outsideJ outsideS : Nat)
    (chunk) (x y : Cursor) (answers : List Answer)
    (rel : Related j s node outsideJ outsideS x y) : Copies j s g cpu (Iter (Related j s node outsideJ outsideS))
      ((copyChunk merges dJ failure chunk x).run ⟨j,answers,[],g,cpu⟩)
      ((copyChunk merges dS failure chunk y).run ⟨s,answers,[],g,cpu⟩) := by
  obtain ⟨rfl,outside,rj,rs⟩ := rel
  obtain ⟨size,index⟩ := chunk
  obtain ⟨remaining,queue,placed,stopped⟩ := x
  dsimp only at rj rs outside
  subst outside
  dsimp only [copyChunk,withNode]
  generalize (merges && index == 0) = merge
  generalize Option.map Prod.snd (Option.filter (fun x => x.fst == index) failure) = chosen
  cases nomem : (Option.map Prod.fst chosen == some Errno.ENOMEM) with
  | true =>
    cases bad : (merge || queue.cachedPages != 0) with
    | true => exact .refused _ _ (fun _ _ _ _ => nofun)
    | false => exact .copied _ _ _ ⟨rfl,rfl,rj,rs⟩
  | false =>
    simp only [Bool.false_eq_true,ite_false]
    have gather := fromSim (PipePass.readBuffers_sim (g := g) (cpu := cpu) src remaining size
      (Option.map Prod.snd chosen) answers rj rs)
    apply Copies.bind gather
    rintro bytes _ rest rfl
    cases bytes with
    | none =>
      cases bad : (failure.isSome && (Option.map Prod.fst chosen).isNone) with
      | true => exact .refused _ _ (fun _ _ _ _ => nofun)
      | false => cases merge <;> exact .copied _ _ _ ⟨rfl,rfl,rj,rs⟩
    | some bytes =>
      cases merge
      · cases joint : (queue.externalReaders != 0 && dJ) with
        | true =>
          simp only [Bool.not_false, Bool.true_and, ↓reduceIte, joint]
          exact .refused _ _ (fun _ _ _ _ => nofun)
        | false =>
          cases solo : (outsideS != 0 && dS) with
          | true =>
            simp only [Bool.not_false, Bool.true_and, ↓reduceIte, joint, solo, Bool.false_eq_true]
            exact .gapped _
          | false =>
            simp only [Bool.not_false, Bool.true_and, ↓reduceIte, joint, solo, Bool.false_eq_true]
            exact .copied _ _ _ ⟨rfl,rfl,rj.advance _,rs.advance _⟩
      · exact .copied _ _ _ ⟨by simp [withNode,mergeNode],merge_outside _ _,rj.advance _,rs.advance _⟩

/-- Run any number of chunks, including the zero chunks of a full pipe. On acceptance the
accumulators agree up to the preserved pipe node, with the same bytes placed or errno. -/
private theorem copyChunks {j s g cpu} (src : PipePass.SourcePair j s) (buffers : List UserBuffer)
    (p q : LinuxUser.Pipe) (bufs : p.buffers = q.buffers) (cache : p.cachedPages = q.cachedPages)
    (dJ dS : Bool)
    (count : Nat) (failure : Option (Nat × Errno × Nat)) (answers : List Answer)
    (rj : PipePass.Readable j buffers) (rs : PipePass.Readable s buffers) :
    Copies j s g cpu (Related j s q.node p.externalReaders q.externalReaders)
      ((ForIn.forIn (p.writeChunks count true).zipIdx (buffers,p,0,none)
        (copyChunk (true && p.mergeLength count != 0) dJ failure)).run ⟨j,answers,[],g,cpu⟩)
      ((ForIn.forIn (q.writeChunks count true).zipIdx (buffers,q,0,none)
        (copyChunk (true && q.mergeLength count != 0) dS failure)).run ⟨s,answers,[],g,cpu⟩) := by
  have chunks : q.writeChunks count true = p.writeChunks count true := by
    simp only [LinuxUser.Pipe.writeChunks,LinuxUser.Pipe.mergeLength,LinuxUser.Pipe.freeSlots,bufs]
  have merge : q.mergeLength count = p.mergeLength count := by simp only [LinuxUser.Pipe.mergeLength,bufs]
  rw [chunks,merge]
  apply forIn _ _ (Related j s q.node p.externalReaders q.externalReaders)
    (copyChunk_pair src (true && p.mergeLength count != 0) dJ dS failure q.node _ _) _ _ _ answers
  exact ⟨by cases p; cases q; simp_all [withNode],rfl,rj,rs⟩


def finishPass (file : OpenFileId) (opened : OpenFile) (id : PipeId)
    (count : Nat) (wasEmpty : Bool) (acc : Cursor) : SysM Outcome := do
  let (remaining,pipe,placed,stopped) := acc
  PipePass.setPipe id pipe
  let written := 0 + placed
  if let some error := stopped then
    PipePass.notifyAfterWrite id true
    return .returns (PipePass.writeResult written error)
  if placed == count then
    PipePass.notifyAfterWrite id true
    return .returns (BitVec.ofNat 64 written)
  if opened.hasFlag OpenFlags.O_NONBLOCK then
    PipePass.notifyAfterWrite id true
    return .returns (PipePass.writeResult written Errno.EAGAIN)
  if placed != 0 && (← getCurrentTask).signalPending then
    PipePass.notifyAfterWrite id true
    return .returns (BitVec.ofNat 64 written)
  if wasEmpty then PipePass.notifyReaders id
  block (match remaining with
    | [b] => .pipeWrite file (BitVec.ofNat 64 b.address) (count - placed) written
    | _ => .pipeWritev file remaining (count - placed) written)

theorem passTail_eq (file opened id buffers count pipe failure) :
    PipePass.passTail file opened id buffers count 0 true pipe failure =
      (ForIn.forIn (pipe.writeChunks count true).zipIdx (buffers,pipe,0,none)
        (copyChunk (true && pipe.mergeLength count != 0) (opened.hasFlag OpenFlags.O_DIRECT) failure) >>=
        finishPass file opened id count pipe.isEmpty) := by
  unfold PipePass.passTail
  dsimp only
  congr 1
  · congr 1
    funext ⟨size,index⟩ ⟨remaining,q,placed,stopped⟩
    dsimp only [copyChunk]
    generalize (true && pipe.mergeLength count != 0 && index == 0) = merge
    cases merge <;> rfl

private theorem continueSim {j s g cpu} {α β : Type} {R : α → α → Prop}
    {post : β → KernelData → KernelData → Prop} {mj ms : SysM α}
    {fj fs : α → SysM β} {cj cs : Context} (first : Copies j s g cpu R (mj.run cj) (ms.run cs))
    (next : ∀ x y rest, R x y → PipePass.Sim g cpu post
      ((fj x).run ⟨j,rest,[],g,cpu⟩) ((fs y).run ⟨s,rest,[],g,cpu⟩)) :
    PipePass.Sim g cpu post ((mj >>= fj).run cj) ((ms >>= fs).run cs) ∨
      (ms >>= fs).run cs = .error PipePass.directGap := by
  simp only [StateT.run_bind]
  generalize mj.run cj = l at first ⊢
  generalize ms.run cs = r at first ⊢
  cases first with
  | refused stop other quiet => exact .inl (.refused _ _ quiet)
  | copied x y rest related => exact .inl (next x y rest related)
  | gapped other => exact .inr rfl

private def commitQueue (k : KernelData) (id : PipeId) (p : LinuxUser.Pipe) : KernelData :=
  {k with pipes := k.pipes.insert id p}

def notifyQueue (k : KernelData) (id : PipeId) (p : LinuxUser.Pipe) :=
  (commitQueue k id p).notifyPipeReaders id (Poll.readableMask.setWidth 32)

/-- The two queues agree on the write-visible data and each machine keeps its reader test. -/
def QueueAfter (j s : KernelData) (jid sid : PipeId) (kj ks : KernelData) : Prop :=
  ∃ p q, kj.pipe? jid = some p ∧ ks.pipe? sid = some q ∧ p.buffers = q.buffers ∧
    p.cachedPages = q.cachedPages ∧ kj.pipeHasReader jid = j.pipeHasReader jid ∧
    ks.pipeHasReader sid = s.pipeHasReader sid

/-- The queue `p` that replaces pipe `id` in `k` has outside readers exactly when the pipe had them:
a write pass keeps them, and they count as a reader (`pipeHasReader`, lean-x86). -/
def KeepsOutside (k : KernelData) (id : PipeId) (p : LinuxUser.Pipe) : Prop :=
  (k.pipe? id).any (·.externalReaders != 0) = (p.externalReaders != 0)

theorem KeepsOutside.of_found {k : KernelData} {id : PipeId} {p q : LinuxUser.Pipe} (found : k.pipe? id = some p)
    (same : q.externalReaders = p.externalReaders) : KeepsOutside k id q := by
  simp [KeepsOutside, found, same]

private theorem installed (k : KernelData) (id : PipeId) (p : LinuxUser.Pipe) :
    (commitQueue k id p).pipe? id = some p := by
  simp [commitQueue,KernelData.pipe?]

private theorem commitEnd (k : KernelData) (id : PipeId) (p : LinuxUser.Pipe) (keeps : KeepsOutside k id p) :
    (commitQueue k id p).pipeHasReader id = k.pipeHasReader id := by
  unfold KernelData.pipeHasReader
  rw [installed]
  simp only [Option.any_some]
  rw [← keeps]
  rfl

private theorem readEnd (k : KernelData) (id : PipeId) (p : LinuxUser.Pipe) (keeps : KeepsOutside k id p) :
    (notifyQueue k id p).pipeHasReader id = k.pipeHasReader id := by
  rw [← commitEnd k id p keeps]
  simp only [notifyQueue,commitQueue,KernelData.notifyPipeReaders,KernelData.pipeHasReader,
    OpenFileTable.mapEpolls,Std.TreeMap.toList_map,List.any_map]
  congr 2
  funext x
  obtain ⟨_,f⟩ := x
  simp only [Function.comp_apply]
  cases h : f.target <;> simp [h, OpenTarget.testEpoll, OpenTarget.testPipe] <;> rfl

private theorem installAfter (j s : KernelData) (jid sid : PipeId) {p q : LinuxUser.Pipe}
    (bufs : p.buffers = q.buffers) (cache : p.cachedPages = q.cachedPages)
    (keepJ : KeepsOutside j jid p) (keepS : KeepsOutside s sid q) :
    QueueAfter j s jid sid (commitQueue j jid p) (commitQueue s sid q) :=
  ⟨p,q,installed _ _ _,installed _ _ _,bufs,cache,commitEnd _ _ _ keepJ,commitEnd _ _ _ keepS⟩

private theorem notifyAfter (j s : KernelData) (jid sid : PipeId) {p q : LinuxUser.Pipe}
    (bufs : p.buffers = q.buffers) (cache : p.cachedPages = q.cachedPages)
    (keepJ : KeepsOutside j jid p) (keepS : KeepsOutside s sid q) :
    QueueAfter j s jid sid (notifyQueue j jid p) (notifyQueue s sid q) :=
  ⟨p,q,installed _ _ _,installed _ _ _,bufs,cache,readEnd _ _ _ keepJ,readEnd _ _ _ keepS⟩

/-- The actual first pass either committed the same bytes and returned the same value,
or saved the pending entry on both sides. Each returned queue retains its own node. -/
inductive PairedPass (j s : KernelData) (jid sid : PipeId) (tid : Tid) (e : SyscallEntry) :
    Outcome → KernelData → KernelData → Prop where
  | returned (value : BitVec 64) (p q : LinuxUser.Pipe) (bufs : p.buffers = q.buffers)
      (cache : p.cachedPages = q.cachedPages) (keepJ : KeepsOutside j jid p) (keepS : KeepsOutside s sid q) :
      PairedPass j s jid sid tid e (.returns value) (notifyQueue j jid p) (notifyQueue s sid q)
  | waited (kj ks : KernelData) (jt st : Task) (jw sw : Wait)
      (jc : kj.current = some tid) (sc : ks.current = some tid)
      (jf : kj.task? tid = some jt) (sf : ks.task? tid = some st)
      (jp : jt.phase = .blocked e jw) (sp : st.phase = .blocked e sw)
      (queues : QueueAfter j s jid sid kj ks) :
      PairedPass j s jid sid tid e .blocked kj ks

theorem PairedPass.queues {j s jid sid tid e out kj ks} (pass : PairedPass j s jid sid tid e out kj ks) :
    QueueAfter j s jid sid kj ks := by
  cases pass with
  | returned _ _ _ bufs cache keepJ keepS => exact notifyAfter _ _ _ _ bufs cache keepJ keepS
  | waited _ _ _ _ _ _ _ _ _ _ _ _ qs => exact qs

private theorem block_run {k : KernelData} {tid task entry} (active : k.current = some tid)
    (row : k.task? tid = some task) (phase : task.phase = .syscall entry)
    (w : Wait) (answers : List Answer) (g) (cpu) :
    (block w).run ⟨k,answers,[],g,cpu⟩ =
      .ok (.blocked,⟨k.setTask tid {task with phase := .blocked entry w},answers,[],g,cpu⟩) := by
  simp only [block,getSyscallEntry,modifyCurrentTask,StateT.run_bind,PipePass.getCurrentTask_run active row,
    PipePass.getCurrent_run active,PipePass.ok_bind,phase,StateT.run_pure,pure_bind]
  rfl

/-- A resolved write pass leaves the incoming answer suffix and both failed-growth lists intact. -/
inductive Resolved {α : Type} (gj gs : Option (List (AddressSpaceId × Nat))) (cpu : CpuInfo)
    (answers : List Answer) (Q : α → KernelData → KernelData → Prop) :
    Except Stop (α × Context) → Except Stop (α × Context) → Prop where
  | both (x kj ks) (ok : Q x kj ks) :
      Resolved gj gs cpu answers Q (.ok (x,⟨kj,answers,[],gj,cpu⟩)) (.ok (x,⟨ks,answers,[],gs,cpu⟩))

private theorem pairedBlock {j s kj ks : KernelData} {jid sid tid e jt st}
    (jc : kj.current = some tid) (sc : ks.current = some tid) (jf : kj.task? tid = some jt)
    (sf : ks.task? tid = some st) (jp : jt.phase = .syscall e) (sp : st.phase = .syscall e)
    (queues : QueueAfter j s jid sid kj ks) (jw sw : Wait) (answers : List Answer) (gj gs cpu) :
    Resolved gj gs cpu answers (PairedPass j s jid sid tid e)
      ((block jw).run ⟨kj,answers,[],gj,cpu⟩) ((block sw).run ⟨ks,answers,[],gs,cpu⟩) := by
  rw [block_run jc jf jp,block_run sc sf sp]
  refine .both _ _ _ (.waited _ _ {jt with phase := .blocked e jw} {st with phase := .blocked e sw}
    jw sw jc sc ?_ ?_ rfl rfl queues) <;>
    simp [KernelData.task?,KernelData.setTask]

theorem finishPass_pair {j s : KernelData} {gj gs cpu fileJ fileS openedJ openedS jid sid tid e jt st}
    (count : Nat) (p q : LinuxUser.Pipe) (bufs : p.buffers = q.buffers) (x : Cursor) (rest : List Answer)
    (keepJ : KeepsOutside j jid x.2.1) (keepS : KeepsOutside s sid q)
    (flags : openedJ.hasFlag OpenFlags.O_NONBLOCK = openedS.hasFlag OpenFlags.O_NONBLOCK)
    (jc : j.current = some tid) (sc : s.current = some tid) (jf : j.task? tid = some jt)
    (sf : s.task? tid = some st) (jp : jt.phase = .syscall e) (sp : st.phase = .syscall e)
    (quietJ : jt.signalPending = false) (quietS : st.signalPending = false) :
    Resolved gj gs cpu rest (PairedPass j s jid sid tid e)
      ((finishPass fileJ openedJ jid count p.isEmpty x).run ⟨j,rest,[],gj,cpu⟩)
      ((finishPass fileS openedS sid count q.isEmpty (withNode x q.node q.externalReaders)).run
        ⟨s,rest,[],gs,cpu⟩) := by
  obtain ⟨remaining,pipe,placed,stopped⟩ := x
  dsimp only [finishPass,withNode]
  simp only [StateT.run_bind, PipePass.setPipe_run, PipePass.ok_bind]
  cases stopped with
  | some error =>
    simp only [StateT.run_bind,PipePass.notifyAfterWrite_run,PipePass.ok_bind]
    exact .both _ _ _ (.returned _ _ _ rfl rfl keepJ keepS)
  | none =>
    cases full : placed == count with
    | true =>
      simp only [↓reduceIte,StateT.run_bind,PipePass.notifyAfterWrite_run,PipePass.ok_bind]
      exact .both _ _ _ (.returned _ _ _ rfl rfl keepJ keepS)
    | false =>
      rw [← flags]
      cases nb : openedJ.hasFlag OpenFlags.O_NONBLOCK with
      | true =>
        simp only [Bool.false_eq_true,↓reduceIte,StateT.run_bind,PipePass.notifyAfterWrite_run,PipePass.ok_bind]
        exact .both _ _ _ (.returned _ _ _ rfl rfl keepJ keepS)
      | false =>
        have jt' := PipePass.getCurrentTask_run (k := commitQueue j jid pipe) jc jf rest gj cpu
        have st' := PipePass.getCurrentTask_run (k := commitQueue s sid {pipe with node := q.node, externalReaders := q.externalReaders}) sc sf rest gs cpu
        simp only [Bool.false_eq_true,↓reduceIte,StateT.run_bind,commitQueue] at jt' st' ⊢
        simp only [jt',st',PipePass.ok_bind,quietJ,quietS,Bool.and_false,Bool.false_eq_true,↓reduceIte]
        have empty : p.isEmpty = q.isEmpty := by simp [LinuxUser.Pipe.isEmpty,bufs]
        rw [← empty]
        cases p.isEmpty with
        | false =>
          exact pairedBlock (kj := commitQueue j jid pipe) (ks := commitQueue s sid {pipe with node := q.node, externalReaders := q.externalReaders})
            jc sc jf sf jp sp (installAfter _ _ _ _ rfl rfl keepJ keepS) _ _ rest gj gs cpu
        | true =>
          exact pairedBlock (kj := notifyQueue j jid pipe) (ks := notifyQueue s sid {pipe with node := q.node, externalReaders := q.externalReaders})
            jc sc jf sf jp sp (notifyAfter _ _ _ _ rfl rfl keepJ keepS) _ _ rest gj gs cpu

private theorem Resolved.sim {g cpu answers} {α : Type} {Q : α → KernelData → KernelData → Prop} {l r}
    (done : Resolved g g cpu answers Q l r) : PipePass.Sim g cpu Q l r := by
  cases done with
  | both _ _ _ ok => exact .both _ _ _ _ ok

/-- The pinned pass after reading the optional failure packet, for arbitrary pipe capacity. The
solo pass alone may stop at the `O_DIRECT` packet gap toward its outside reader. -/
theorem passTail_pair {j s : KernelData} {g cpu fileJ fileS openedJ openedS jid sid tid e jt st}
    (src : PipePass.SourcePair j s) (buffers : List UserBuffer) (p q : LinuxUser.Pipe)
    (bufs : p.buffers = q.buffers) (cache : p.cachedPages = q.cachedPages)
    (count : Nat) (failure : Option (Nat × Errno × Nat)) (answers : List Answer)
    (rj : PipePass.Readable j buffers) (rs : PipePass.Readable s buffers)
    (keepJ : KeepsOutside j jid p) (keepS : KeepsOutside s sid q)
    (flags : openedJ.hasFlag OpenFlags.O_NONBLOCK = openedS.hasFlag OpenFlags.O_NONBLOCK)
    (jc : j.current = some tid) (sc : s.current = some tid) (jf : j.task? tid = some jt)
    (sf : s.task? tid = some st) (jp : jt.phase = .syscall e) (sp : st.phase = .syscall e)
    (quietJ : jt.signalPending = false) (quietS : st.signalPending = false) :
    PipePass.Sim g cpu (PairedPass j s jid sid tid e)
      ((PipePass.passTail fileJ openedJ jid buffers count 0 true p failure).run ⟨j,answers,[],g,cpu⟩)
      ((PipePass.passTail fileS openedS sid buffers count 0 true q failure).run ⟨s,answers,[],g,cpu⟩) ∨
    (PipePass.passTail fileS openedS sid buffers count 0 true q failure).run ⟨s,answers,[],g,cpu⟩ =
      .error PipePass.directGap := by
  rw [passTail_eq,passTail_eq]
  apply continueSim (copyChunks src buffers p q bufs cache _ _ count failure answers rj rs)
  rintro ⟨remaining,pipe,placed,stopped⟩ _ rest ⟨rfl,outside,_,_⟩
  have keepPipe : KeepsOutside j jid pipe := by
    unfold KeepsOutside at keepJ ⊢
    rw [keepJ, ← outside]
  exact (finishPass_pair (gj := g) (gs := g) (cpu := cpu) (fileJ := fileJ) (fileS := fileS)
    (jid := jid) (sid := sid) count p q bufs (remaining,pipe,placed,stopped) rest keepPipe keepS flags
    jc sc jf sf jp sp quietJ quietS).sim

/-- The first write pass consumes the same failure packet, returns the same value or saves the same pending entry on each side.
Otherwise the solo pass alone stopped at the `O_DIRECT` packet gap toward its outside reader. -/
theorem writePass_pair {j s : KernelData} {g cpu fileJ fileS openedJ openedS jid sid tid e jt st}
    (src : PipePass.SourcePair j s) (buffers : List UserBuffer) (p q : LinuxUser.Pipe)
    (bufs : p.buffers = q.buffers) (cache : p.cachedPages = q.cachedPages)
    (count : Nat) (answers : List Answer)
    (jq : j.pipe? jid = some p) (sq : s.pipe? sid = some q)
    (jr : j.pipeHasReader jid = true) (sr : s.pipeHasReader sid = true)
    (rj : PipePass.Readable j buffers) (rs : PipePass.Readable s buffers)
    (flags : openedJ.hasFlag OpenFlags.O_NONBLOCK = openedS.hasFlag OpenFlags.O_NONBLOCK)
    (jc : j.current = some tid) (sc : s.current = some tid) (jf : j.task? tid = some jt)
    (sf : s.task? tid = some st) (jp : jt.phase = .syscall e) (sp : st.phase = .syscall e)
    (quietJ : jt.signalPending = false) (quietS : st.signalPending = false) :
    PipePass.Sim g cpu (PairedPass j s jid sid tid e)
      ((PipePass.writePass fileJ openedJ jid buffers count 0 true).run ⟨j,answers,[],g,cpu⟩)
      ((PipePass.writePass fileS openedS sid buffers count 0 true).run ⟨s,answers,[],g,cpu⟩) ∨
    (PipePass.writePass fileS openedS sid buffers count 0 true).run ⟨s,answers,[],g,cpu⟩ =
      .error PipePass.directGap := by
  have tail (failure : Option (Nat × Errno × Nat)) (rest : List Answer) :=
    passTail_pair (g := g) (cpu := cpu) (fileJ := fileJ) (fileS := fileS) (jid := jid) (sid := sid)
      src buffers p q bufs cache count failure rest rj rs (.of_found jq rfl) (.of_found sq rfl) flags
      jc sc jf sf jp sp quietJ quietS
  have chunks : q.writeChunks count true = p.writeChunks count true := by
    simp only [LinuxUser.Pipe.writeChunks,LinuxUser.Pipe.mergeLength,LinuxUser.Pipe.freeSlots,bufs]
  unfold PipePass.writePass
  simp only [StateT.run_bind,PipePass.pipeOf_run jq,PipePass.pipeOf_run sq,PipePass.ok_bind,
    StateT.run_get,pure_bind,jr,sr,Bool.not_true,Bool.false_eq_true,↓reduceIte]
  generalize length : (q.writeChunks count true).length = n
  rw [chunks] at length
  subst length
  rcases PipePass.writeChoice_read_run (p.writeChunks count true).length answers with
    ⟨stop, quiet, err⟩ | ⟨c, rest, ok⟩
  · simp only [StateT.run_bind, err]
    exact .inl (.refused _ _ quiet)
  · simp only [StateT.run_bind, ok, PipePass.ok_bind]
    exact tail _ _

end ProvableZdr.Gate.Proof.Extra.EngineReplay.Src.WriteChunks
