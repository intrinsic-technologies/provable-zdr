import ProvableZdr.Llama2c.Pipe.Budget
import ProvableZdr.Llama2c.Pipe.Gather
import LinuxUserProofs.Process.PipeVectorTransfer

namespace ProvableZdr.Llama2c.Pipe

open LinuxUser LinuxUser.Syscalls LinuxUser.Syscalls.Files Spec.Llama2c

private theorem ok_bind {α β : Type} (x : α) (f : α → Except Stop β) :
    (Except.ok x >>= f) = f x := rfl

private def getQueue (id : PipeId) : SysM LinuxUser.Pipe := do
  let some q := (← get).kernel.pipe? id | throw (.gap "pipe target is absent")
  return q

private theorem getQueue_found (ctx : Context) {id q} (found : ctx.kernel.pipe? id = some q) :
    (getQueue id).run ctx = .ok (q, ctx) := by
  simp only [getQueue, StateT.run_bind, StateT.run_get, pure_bind, found]
  rfl

/-- A reply with no answers chooses a complete copy (`WriteChoice.read`). -/
private theorem choice_copied (ctx : Context) (ordinary : ctx.answers = []) (n : Nat) :
    (Syscalls.Pipe.WriteChoice.read n).run ctx = .ok (.copied, ctx) := by
  obtain ⟨k, as, ev, gr, cpu⟩ := ctx
  cases ordinary
  rfl

/-- `WriteChoice.read` reads only answers: it rejects the reply or leaves the rest of it. -/
private theorem choice_answers {n : Nat} {ctx : Context} {r}
    (h : (Syscalls.Pipe.WriteChoice.read n).run ctx = r) :
    (∃ input, r = .error (.input input)) ∨ ∃ c tail, r = .ok (c, {ctx with answers := tail}) := by
  subst h
  obtain ⟨k, as, ev, gr, cpu⟩ := ctx
  rcases as with _ | ⟨a, _ | ⟨b, rest⟩⟩
  · exact .inr ⟨_, _, rfl⟩
  · cases a <;> exact .inr ⟨_, _, rfl⟩
  · cases a <;> cases b <;> try exact .inr ⟨_, _, rfl⟩
    rename_i i e
    by_cases within : i < n
    · by_cases mem : e = Errno.ENOMEM
      · subst mem
        exact .inr ⟨_, _, by simp [Syscalls.Pipe.WriteChoice.read, peekAnswers, readAnswer, discard, StateT.run_bind, within]; rfl⟩
      · by_cases fault : e = Errno.EFAULT
        · subst fault
          rcases rest with _ | ⟨c, rest⟩
          · exact .inr ⟨_, _, by simp [Syscalls.Pipe.WriteChoice.read, peekAnswers, readAnswer, discard, StateT.run_bind, within]; rfl⟩
          · cases c <;> exact .inr ⟨_, _, by simp [Syscalls.Pipe.WriteChoice.read, peekAnswers, readAnswer, discard, StateT.run_bind, within]; rfl⟩
        · have nm : e.val ≠ Errno.ENOMEM.val := fun eq => mem (Subtype.ext eq)
          have nf : e.val ≠ Errno.EFAULT.val := fun eq => fault (Subtype.ext eq)
          exact .inl ⟨_, by simp [Syscalls.Pipe.WriteChoice.read, peekAnswers, readAnswer, discard, StateT.run_bind, within, nm, nf]; rfl⟩
    · exact .inl ⟨_, by simp [Syscalls.Pipe.WriteChoice.read, peekAnswers, readAnswer, discard, StateT.run_bind, within]; rfl⟩
/-- Publication of a complete first-pass copy. The cache is charged only for a new page. -/
def putBytes (q : LinuxUser.Pipe) (bytes : List UInt8) : LinuxUser.Pipe :=
  if q.mergeLength bytes.length = 0 then
    ({q with cachedPages := q.cachedPages - 1} : LinuxUser.Pipe).push bytes else q.merge bytes

/-- Every write completion wakes the sink's readers, even when the transfer faulted. -/
def published (ctx : Context) (id : PipeId) (q : LinuxUser.Pipe) : Context :=
  { ctx with kernel := ({ctx.kernel with pipes := ctx.kernel.pipes.insert id q} : KernelData)
    |>.notifyPipeReaders id (Poll.readableMask.setWidth 32) }

theorem published_lookup (ctx : Context) (id : PipeId) (q : LinuxUser.Pipe) :
    (published ctx id q).kernel.pipe? id = some q := by
  simp [published, KernelData.pipe?, KernelData.notifyPipeReaders]

/-- The transfer uses exactly one actual copy when the request fits PIPE_BUF.
The same reduction applies to readBuffers over a scalar buffer or an imported iterator. -/
local macro "write_success" q:ident n:term:arg found:ident reader:ident ordinary:ident
    direct:ident chunks:ident gather:ident size:ident : tactic => `(tactic|
  (change (getQueue _ >>= _).run _ = _
   rw [StateT.run_bind, getQueue_found _ $found, ok_bind]
   by_cases fresh : ($q).mergeLength $n = 0
   · simp [StateT.run_bind, choice_copied _ ($ordinary), ($direct), ($reader), ($chunks), fresh, ($gather), ok_bind,
       List.zipIdx, List.forIn_cons, putBytes, ($size)]
     <;> rfl
   · simp [StateT.run_bind, choice_copied _ ($ordinary), ($direct), ($reader), ($chunks), fresh, ($gather), ok_bind,
       List.zipIdx, List.forIn_cons, putBytes, ($size)]
     <;> rfl))

theorem sink_write (ctx : Context) (file : OpenFileId) (opened : OpenFile) {id : PipeId}
    {q : LinuxUser.Pipe} (found : ctx.kernel.pipe? id = some q)
    (reader : ctx.kernel.pipeHasReader id = true) (packed : Packed q)
    (direct : opened.hasFlag OpenFlags.O_DIRECT = false)
    (address count : BitVec 64) (bytes : List UInt8)
    (ordinary : ctx.answers = []) (size : bytes.length = min count.toNat maxRwCount)
    (pos : 0 < min count.toNat maxRwCount) (small : min count.toNat maxRwCount ≤ LinuxUser.Pipe.pageSize)
    (budget : queued q + min count.toNat maxRwCount ≤ outMax)
    (gather : (readBuffers [⟨address.toNat, min count.toNat maxRwCount⟩]
      (min count.toNat maxRwCount) none).run ctx = .ok (some bytes, ctx)) :
    (Syscalls.Pipe.write file opened id address count).run ctx =
      .ok (.returns (BitVec.ofNat 64 (min count.toNat maxRwCount)), published ctx id (putBytes q bytes)) := by
  have chunks := writeChunks_small packed pos small budget
  simp only [Syscalls.Pipe.write, beq_iff_eq, Nat.ne_of_gt pos, ite_false]
  write_success q (min count.toNat maxRwCount) found reader ordinary direct chunks gather size

theorem sink_writev (initial ctx : Context) (file : OpenFileId) (opened : OpenFile) {id : PipeId}
    {q : LinuxUser.Pipe} (found : ctx.kernel.pipe? id = some q)
    (reader : ctx.kernel.pipeHasReader id = true) (packed : Packed q)
    (direct : opened.hasFlag OpenFlags.O_DIRECT = false)
    (vector : BitVec 64) (n : BitVec 32) (iter : ImportedIovecs)
    (imported : (importUserIovecs vector n.toNat).run initial = .ok (.imported iter, ctx))
    (bytes : List UInt8) (ordinary : ctx.answers = []) (size : bytes.length = iter.request)
    (pos : 0 < iter.request) (small : iter.request ≤ LinuxUser.Pipe.pageSize)
    (budget : queued q + iter.request ≤ outMax)
    (gather : (readBuffers iter.buffers iter.request none).run ctx = .ok (some bytes, ctx)) :
    (Syscalls.Pipe.vector file opened id vector n true).run initial =
      .ok (.returns (BitVec.ofNat 64 iter.request), published ctx id (putBytes q bytes)) := by
  have chunks := writeChunks_small packed pos small budget
  unfold Syscalls.Pipe.vector
  rw [StateT.run_bind, imported, ok_bind]
  write_success q iter.request found reader ordinary direct chunks gather size

/-- The actual returned value and installed sink for every accepted short write. A failed
copy can recycle a page, so its queue comparison concerns the buffers. -/
inductive ShortWrite (id : PipeId) (q : LinuxUser.Pipe) (n : Nat) : Outcome → Context → Prop where
  | copied (ctx : Context) (bytes : List UInt8) (size : bytes.length = n) :
      ShortWrite id q n (.returns (BitVec.ofNat 64 n)) (published ctx id (putBytes q bytes))
  | failed (ctx : Context) (after : LinuxUser.Pipe) (err : Errno)
      (error : err = Errno.EFAULT ∨ err = Errno.ENOMEM) (same : after.buffers = q.buffers) :
      ShortWrite id q n (.returns err.result) (published ctx id after)

theorem ShortWrite.account {id q n o t} (h : ShortWrite id q n o t) (packed : Packed q)
    (pos : 0 < n) (small : n ≤ LinuxUser.Pipe.pageSize) :
    ∃ r next, o = .returns r ∧ t.kernel.pipe? id = some next ∧ Packed next ∧
      ((r = BitVec.ofNat 64 n ∧ queued next = queued q + n) ∨
       ((r = Errno.EFAULT.result ∨ r = Errno.ENOMEM.result) ∧ queued next = queued q)) := by
  cases h with
  | copied ctx bs size =>
    obtain ⟨pk, bytes⟩ := short_copy packed bs (size ▸ pos) (size ▸ small)
    exact ⟨_, _, rfl, published_lookup .., pk, .inl ⟨rfl, size ▸ bytes⟩⟩
  | failed ctx after err kind same =>
    obtain ⟨off, occ⟩ := packed
    have pk : Packed after := by cases q; cases after; cases same; exact ⟨off, occ⟩
    have unchanged : queued after = queued q := by simp [queued, same]
    exact ⟨_, _, rfl, published_lookup .., pk, .inr ⟨kind.imp (congrArg _) (congrArg _), unchanged⟩⟩

/-- The only non-input stop a charged, short pipe write can expose comes from reading
user memory. The fault selector changes the remaining packet and keeps the original
kernel, event log, failed-growth history and CPU. -/
def WriteResult (ctx : Context) (id : PipeId) (q : LinuxUser.Pipe) (buffers : List UserBuffer)
    (n : Nat) : Except Stop (Outcome × Context) → Prop
  | .ok (o,t) => ShortWrite id q n o t
  | .error err => (∃ input, err = .input input) ∨ ∃ tail segment,
      (readBuffers buffers n segment).run {ctx with answers := tail} = .error err

private theorem bind_cases {α β : Type} {x : Except Stop α} {f : α → Except Stop β} {r}
    (h : (x >>= f) = r) :
    (∃ err, x = .error err ∧ r = .error err) ∨ ∃ a, x = .ok a ∧ f a = r := by
  cases x with
  | error err => exact .inl ⟨_, rfl, h.symm⟩
  | ok a => exact .inr ⟨_, rfl, h⟩

theorem short_replies {file : OpenFileId} {opened : OpenFile} {id : PipeId}
    {q : LinuxUser.Pipe} {ctx : Context} (found : ctx.kernel.pipe? id = some q)
    (reader : ctx.kernel.pipeHasReader id = true) (packed : Packed q)
    (direct : opened.hasFlag OpenFlags.O_DIRECT = false) {n : Nat}
    (positive : 0 < n) (small : n ≤ LinuxUser.Pipe.pageSize) (budget : queued q + n ≤ outMax) :
    (∀ (address count : BitVec 64), min count.toNat maxRwCount = n →
      WriteResult ctx id q [⟨address.toNat, n⟩] n ((Syscalls.Pipe.write file opened id address count).run ctx)) ∧
    (∀ (initial : Context) (vector : BitVec 64) (count : BitVec 32) (iter : ImportedIovecs),
      (importUserIovecs vector count.toNat).run initial = .ok (.imported iter, ctx) →
      iter.request = n → WriteResult ctx id q iter.buffers n
        ((Syscalls.Pipe.vector file opened id vector count true).run initial)) := by
  have one := writeChunks_small packed positive small budget
  constructor
  case' left =>
    intro address count size
    generalize done : (Syscalls.Pipe.write file opened id address count).run ctx = result
    simp only [Syscalls.Pipe.write, size, beq_iff_eq, Nat.ne_of_gt positive, ite_false] at done
  case' right =>
    intro initial vector count iter imported size
    generalize done : (Syscalls.Pipe.vector file opened id vector count true).run initial = result
    unfold Syscalls.Pipe.vector at done
    rw [StateT.run_bind, imported, ok_bind] at done
    change (getQueue id >>= _).run ctx = _ at done
  all_goals
    change (getQueue id >>= _).run ctx = _ at done
    rw [StateT.run_bind, getQueue_found _ found, ok_bind] at done
    try rw [size] at done
    simp -zeta only [StateT.run_bind, StateT.run_get, pure_bind, one] at done
    extract_lets +lift kernel empty chunks merges remaining pipe placed stopped at done
    simp only [kernel, reader, Bool.not_true, Bool.false_eq_true, ite_false, StateT.run_bind] at done
    by_cases rejected : ∃ err, result = .error (.input err)
    · obtain ⟨err, rfl⟩ := rejected; exact .inl ⟨_, rfl⟩
    -- `WriteChoice.read` reads only answers, so the copies run on the original kernel.
    rcases bind_cases done with ⟨err, chose, rfl⟩ | ⟨⟨choice, chosen⟩, chose, step⟩
    · rcases choice_answers chose with ⟨input, h⟩ | ⟨_, _, h⟩ <;> cases h
      exact .inl ⟨_, rfl⟩
    obtain ⟨tail, rfl⟩ : ∃ tail, chosen = {ctx with answers := tail} := by
      rcases choice_answers chose with ⟨input, h⟩ | ⟨_, tail, h⟩ <;> cases h
      exact ⟨tail, rfl⟩
    clear done chose
    -- One chunk: a failure can only name copy 0.
    have zero (i : Fin chunks.length) : i = ⟨0, by simp [chunks]⟩ :=
      Fin.ext (by have h := i.isLt; change i.val < 1 at h; change i.val = 0; omega)
    cases choice
    case' faulted index seg => obtain rfl := zero index
    case' outOfMemory index => obtain rfl := zero index
    all_goals
      by_cases fresh : q.mergeLength n = 0 <;>
        simp +zetaDelta [fresh, List.zipIdx, List.forIn_cons, StateT.run_bind, direct] at step
    all_goals try (solve
      | by_cases cache : q.cachedPages = 0 <;> simp [cache] at step <;>
          cases step <;> first | exact ShortWrite.failed _ _ _ (.inr rfl) rfl | exact .inl ⟨_, rfl⟩
      | cases step <;> first | exact ShortWrite.failed _ _ _ (.inr rfl) rfl | exact .inl ⟨_, rfl⟩)
    all_goals
      rcases bind_cases step with ⟨err, gather, rfl⟩ | ⟨⟨data, after⟩, gather, copied⟩
      · exact .inr ⟨tail, _, gather⟩
      cases data with
      | none =>
        simp [StateT.run_pure] at copied
        cases copied
        exact ShortWrite.failed _ _ _ (.inl rfl) rfl
      | some bs =>
        have len := gather_length _ _ _ _ gather
        simp [StateT.run_pure] at copied
        cases copied
        have delivered := ShortWrite.copied (id := id) (q := q) after bs len
        simp only [putBytes, len, fresh, ite_true, ite_false] at delivered
        exact delivered

end ProvableZdr.Llama2c.Pipe
