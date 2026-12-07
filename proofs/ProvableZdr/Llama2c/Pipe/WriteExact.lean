import ProvableZdr.Llama2c.Pipe.Write
import ProvableZdr.Llama2c.Pipe.Mapped

namespace ProvableZdr.Llama2c.Pipe

open LinuxUser LinuxUser.Syscalls LinuxUser.Syscalls.Files Spec.Llama2c

inductive WriteChoice where
  | invalid
  | gather (fault : Option Nat) (tail : List Answer)
  | memory (tail : List Answer)

def writeChoice : List Answer → WriteChoice
  | .value i :: .error e :: tail =>
    if i ≠ 0 then .invalid else
    if e = Errno.ENOMEM then .memory tail else
    if e = Errno.EFAULT then
      match tail with
      | .value j :: rest => .gather (some j) rest
      | _ => .gather (some 0) tail
    else .invalid
  | as => .gather none as

def faultPipe (q : LinuxUser.Pipe) (n : Nat) : LinuxUser.Pipe :=
  if q.mergeLength n = 0 then ({q with cachedPages := q.cachedPages - 1} : LinuxUser.Pipe).recyclePages 1 else q

def writePacket (ctx : Context) (id : PipeId) (q : LinuxUser.Pipe) (n segments : Nat)
    (bytes : List UInt8) : Except Stop (Outcome × Context) :=
  match writeChoice ctx.answers with
  | .invalid => .error (.input .invalid)
  | .memory tail =>
    if q.mergeLength n = 0 ∧ q.cachedPages = 0 then
      .ok (.returns Errno.ENOMEM.result, published {ctx with answers := tail} id q)
    else .error (.input .invalid)
  | .gather none tail =>
    .ok (.returns (BitVec.ofNat 64 n), published {ctx with answers := tail} id (putBytes q bytes))
  | .gather (some i) tail =>
    if i < segments then
      .ok (.returns Errno.EFAULT.result, published {ctx with answers := tail} id (faultPipe q n))
    else .error (.input .invalid)

private def lookupQueue (id : PipeId) : SysM LinuxUser.Pipe := do
  let some q := (← get).kernel.pipe? id | throw (.gap "pipe target is absent")
  return q

private theorem lookup_found (ctx : Context) {id q} (found : ctx.kernel.pipe? id = some q) :
    (lookupQueue id).run ctx = .ok (q, ctx) := by
  simp only [lookupQueue, StateT.run_bind, StateT.run_get, pure_bind, found]
  rfl

private theorem ok_bind {α β : Type} (x : α) (f : α → Except Stop β) :
    (Except.ok x >>= f) = f x := rfl

/-- `WriteChoice.read` on a single chunk reads the reply as `writeChoice` does (lean-x86). -/
private theorem choice_read (ctx : Context) :
    (Syscalls.Pipe.WriteChoice.read 1).run ctx = match writeChoice ctx.answers with
      | .invalid => .error (.input .invalid)
      | .memory tail => .ok (.outOfMemory 0, {ctx with answers := tail})
      | .gather none tail => .ok (.copied, {ctx with answers := tail})
      | .gather (some j) tail => .ok (.faulted 0 j, {ctx with answers := tail}) := by
  obtain ⟨k, as, ev, gr, cpu⟩ := ctx
  rcases as with _ | ⟨a, _ | ⟨b, rest⟩⟩
  · rfl
  · cases a <;> rfl
  · cases a <;> cases b <;> try rfl
    rename_i i e
    by_cases zero : i = 0
    · subst zero
      by_cases mem : e = Errno.ENOMEM
      · subst mem
        simp [Syscalls.Pipe.WriteChoice.read, writeChoice, peekAnswers, readAnswer, discard, StateT.run_bind]; rfl
      · by_cases fault : e = Errno.EFAULT
        · subst fault
          have vals : Errno.EFAULT.val ≠ Errno.ENOMEM.val := by decide
          rcases rest with _ | ⟨c, rest⟩
          · simp [Syscalls.Pipe.WriteChoice.read, writeChoice, peekAnswers, readAnswer, discard, StateT.run_bind, vals]; rfl
          · cases c <;> simp [Syscalls.Pipe.WriteChoice.read, writeChoice, peekAnswers, readAnswer, discard, StateT.run_bind, vals] <;> rfl
        · have nm : e.val ≠ Errno.ENOMEM.val := fun eq => mem (Subtype.ext eq)
          have nf : e.val ≠ Errno.EFAULT.val := fun eq => fault (Subtype.ext eq)
          simp [Syscalls.Pipe.WriteChoice.read, writeChoice, peekAnswers, readAnswer, discard, StateT.run_bind, nm, nf, mem, fault]; rfl
    · simp [Syscalls.Pipe.WriteChoice.read, writeChoice, peekAnswers, readAnswer, discard, StateT.run_bind, zero]; rfl

/-- Exact first-pass classification for the scalar and vector handlers. The gather premise
identifies the physical byte sequence and every counted fault selector. A write that queues a
new buffer on a pipe with an outside reader stops at a gap when its description has `O_DIRECT`
(lean-x86), so the classification assumes the description lacks it. -/
theorem packet_write {file : OpenFileId} {opened : OpenFile} {id : PipeId}
    {ctx : Context} {q : LinuxUser.Pipe} (found : ctx.kernel.pipe? id = some q)
    (reader : ctx.kernel.pipeHasReader id = true) (packed : Packed q)
    (direct : opened.hasFlag OpenFlags.O_DIRECT = false) {n : Nat}
    (pos : 0 < n) (small : n ≤ LinuxUser.Pipe.pageSize) (budget : queued q + n ≤ outMax)
    {bytes : List UInt8} (size : bytes.length = n) {segments : Nat} :
    (∀ (address count : BitVec 64), min count.toNat maxRwCount = n →
      (∀ tail fault, let c := {ctx with answers := tail}
        (readBuffers [⟨address.toNat,n⟩] n fault).run c = gatherPacket bytes segments fault c) →
      (Syscalls.Pipe.write file opened id address count).run ctx = writePacket ctx id q n segments bytes) ∧
    (∀ (initial : Context) (vector : BitVec 64) (count : BitVec 32) (iter : ImportedIovecs),
      (importUserIovecs vector count.toNat).run initial = .ok (.imported iter,ctx) → iter.request = n →
      (∀ tail fault, let c := {ctx with answers := tail}
        (readBuffers iter.buffers n fault).run c = gatherPacket bytes segments fault c) →
      (Syscalls.Pipe.vector file opened id vector count true).run initial = writePacket ctx id q n segments bytes) := by
  have one := writeChunks_small packed pos small budget
  constructor
  case' left =>
    intro address count countEq gather
    simp only [Syscalls.Pipe.write,countEq,beq_iff_eq,Nat.ne_of_gt pos,ite_false]
  case' right =>
    intro initial vector count iter imported countEq gather
    unfold Syscalls.Pipe.vector
    rw [StateT.run_bind,imported,ok_bind]
  all_goals
    change (lookupQueue id >>= _).run ctx = _
    rw [StateT.run_bind,lookup_found _ found,ok_bind]
    try rw [countEq]
    simp -zeta only [StateT.run_bind,StateT.run_get,pure_bind,one]
    extract_lets +lift kernel empty chunks merges
    simp only [kernel,reader,Bool.not_true,Bool.false_eq_true,ite_false,StateT.run_bind,
      chunks,List.length_singleton,choice_read]
    cases choice : writeChoice ctx.answers with
    | invalid => simp only [writePacket,choice]; rfl
    | memory tail =>
      by_cases fresh : q.mergeLength n = 0 <;> by_cases cache : q.cachedPages = 0 <;>
        simp +zetaDelta [writePacket,choice,List.zipIdx,List.forIn_cons,StateT.run_bind,fresh,cache,
          ok_bind] <;> rfl
    | gather fault tail =>
      cases fault with
      | none =>
        by_cases fresh : q.mergeLength n = 0 <;>
          simp +zetaDelta [writePacket,choice,List.zipIdx,List.forIn_cons,StateT.run_bind,fresh,gather,
            gatherPacket,ok_bind,putBytes,size,direct] <;> rfl
      | some i =>
        by_cases fresh : q.mergeLength n = 0 <;> by_cases inside : i < segments <;>
          simp +zetaDelta [writePacket,choice,List.zipIdx,List.forIn_cons,StateT.run_bind,fresh,inside,
            gather,gatherPacket,ok_bind,faultPipe] <;> rfl
