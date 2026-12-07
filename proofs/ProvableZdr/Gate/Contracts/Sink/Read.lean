import ProvableZdr.Gate.Contracts.Sink.Queue
import LinuxUserProofs.Process.PipePrefix

namespace ProvableZdr.Gate.Contracts.Sink
open LinuxUser LinuxUser.Syscalls

private theorem ok_bind {α β : Type} (x : α) (f : α → Except Stop β) :
    (Except.ok x >>= f) = f x := rfl

private def lookupPipe (id : PipeId) : SysM LinuxUser.Pipe := do
  let some q := (← get).kernel.pipe? id | throw (.gap "pipe target is absent")
  return q

private theorem lookupPipe_found (ctx : Context) {id q} (found : ctx.kernel.pipe? id = some q) :
    (lookupPipe id).run ctx = .ok (q, ctx) := by
  simp only [lookupPipe, StateT.run_bind, StateT.run_get, pure_bind, found]
  rfl

/-- The copy step of a pipe read on a nonempty pipe. On the gate's old lean-x86,
`Files.scatterWithCount buffers bytes` read the copied count from the reply, bounded it by `bytes`,
scattered that prefix and returned the count. On lean-x86 the pipe read takes these steps itself,
in this order: `readCount`, then `Files.scatterWithCount buffers bytes copied`, then the bound
(`Pipe.ReadChoice.ofCount`). This is that composite. -/
def scatterRead (buffers : List UserBuffer) (bytes : List UInt8) : SysM Nat := do
  let copied ← readCount
  discard <| Files.scatterWithCount buffers bytes copied
  let { copied, .. } ← Syscalls.Pipe.ReadChoice.ofCount bytes.length copied
  return copied

theorem ofCount_run {available copied : Nat} (bounded : copied ≤ available) (s : Context) :
    (Syscalls.Pipe.ReadChoice.ofCount available copied).run s = .ok (⟨copied, bounded⟩, s) := by
  simp only [Syscalls.Pipe.ReadChoice.ofCount, dite_eq_left bounded]
  rfl

theorem ofCount_run_over {available copied : Nat} (over : ¬copied ≤ available) (s : Context) :
    (Syscalls.Pipe.ReadChoice.ofCount available copied).run s = .error (.input .invalid) := by
  simp only [Syscalls.Pipe.ReadChoice.ofCount, dite_eq_right over]
  rfl

theorem discard_run {α : Type} {x : SysM α} {s after : Context} {a : α}
    (ran : x.run s = .ok (a, after)) : (discard x).run s = .ok (PUnit.unit, after) := by
  change StateT.run ((fun _ : α => PUnit.unit) <$> x) s = _
  rw [StateT.run_map, ran]
  rfl

theorem discard_run_error {α : Type} {x : SysM α} {s : Context} {err : Stop}
    (ran : x.run s = .error err) : (discard x).run s = .error err := by
  change StateT.run ((fun _ : α => PUnit.unit) <$> x) s = _
  rw [StateT.run_map, ran]
  rfl

theorem scatterRead_run {buffers : List UserBuffer} {bytes : List UInt8}
    {ctx withCount after : Context} {copied : Nat} {ended : CopyEnd}
    (packet : readCount.run ctx = .ok (copied, withCount)) (bounded : copied ≤ bytes.length)
    (scatter : (Files.scatterWithCount buffers bytes copied).run withCount = .ok (ended, after)) :
    (scatterRead buffers bytes).run ctx = .ok (copied, after) := by
  simp only [scatterRead, StateT.run_bind, packet, ok_bind, discard_run scatter,
    ofCount_run bounded]
  rfl

/-- The copied count a successful `scatterRead` returns is within the bytes. In particular a
scatter of no bytes returns 0, as the old `scatterWithCount` did without reading an answer. -/
theorem scatterRead_bound {buffers : List UserBuffer} {bytes : List UInt8} {ctx after : Context}
    {copied : Nat} (ran : (scatterRead buffers bytes).run ctx = .ok (copied, after)) :
    copied ≤ bytes.length := by
  simp only [scatterRead, StateT.run_bind] at ran
  cases rc : readCount.run ctx with
  | error err =>
    rw [rc] at ran
    contradiction
  | ok pair =>
  obtain ⟨n, withCount⟩ := pair
  rw [rc, ok_bind] at ran
  cases sc : (Files.scatterWithCount buffers bytes n).run withCount with
  | error err =>
    rw [discard_run_error sc] at ran
    contradiction
  | ok pair =>
  obtain ⟨ended, mid⟩ := pair
  rw [discard_run sc, ok_bind] at ran
  by_cases bounded : n ≤ bytes.length
  case neg =>
    rw [ofCount_run_over bounded] at ran
    contradiction
  rw [ofCount_run bounded, ok_bind] at ran
  obtain ⟨rfl, -⟩ := Prod.mk.inj (Except.ok.inj ran)
  exact bounded

theorem scatterRead_nil {buffers : List UserBuffer} {ctx after : Context} {copied : Nat}
    (ran : (scatterRead buffers []).run ctx = .ok (copied, after)) : copied = 0 :=
  Nat.le_zero.mp (scatterRead_bound ran)

/-- Invert the kernel's scalar read on a nonempty pipe. This includes the epoll
wake when a read frees a slot in a full pipe, and a fault partway through the scatter.
The successful prefix returned by the read can be shorter than the copied prefix. -/
theorem read_nonempty {ctx final : Context} {out : Outcome}
    {id : PipeId} {q : LinuxUser.Pipe} (found : ctx.kernel.pipe? id = some q)
    (nonempty : q.isEmpty = false) (file : OpenFileId) (opened : OpenFile)
    (addr count : BitVec 64) (positive : min count.toNat Files.maxRwCount ≠ 0)
    (ran : (Syscalls.Pipe.read file opened id addr count).run ctx = .ok (out, final)) :
    let length := min count.toNat Files.maxRwCount
    ∃ copied sc, (scatterRead [⟨addr.toNat, length⟩] (q.peek length)).run ctx =
        .ok (copied, sc) ∧
      let used := q.consumedLength length copied
      out = .returns (if used == 0 then Errno.EFAULT.result else BitVec.ofNat 64 used) ∧
      final.kernel.pipe? id = some (q.consume used) ∧
      final.kernel.backing = sc.kernel.backing ∧ final.kernel.spaces = sc.kernel.spaces := by
  intro length
  unfold Syscalls.Pipe.read at ran
  change (if length == 0 then pure (Outcome.returns 0) else (lookupPipe id >>= _)).run ctx = _ at ran
  simp only [beq_iff_eq, positive, length, ite_false, StateT.run_bind, lookupPipe_found ctx found,
    ok_bind, StateT.run_get, pure_bind, nonempty, Bool.false_and, Bool.false_eq_true] at ran
  change (lookupPipe id >>= _).run ctx = _ at ran
  rw [StateT.run_bind, lookupPipe_found ctx found, ok_bind] at ran
  simp only [nonempty, Bool.false_eq_true, ite_false, StateT.run_bind] at ran
  cases rc : readCount.run ctx with
  | error err =>
    rw [rc] at ran
    contradiction
  | ok pair =>
  obtain ⟨n, withCount⟩ := pair
  rw [rc, ok_bind] at ran
  cases sc : (Files.scatterWithCount [⟨addr.toNat, length⟩] (q.peek length) n).run withCount with
  | error err =>
    rw [discard_run_error sc] at ran
    contradiction
  | ok pair =>
  obtain ⟨ended, after⟩ := pair
  rw [discard_run sc, ok_bind] at ran
  by_cases bounded : n ≤ (q.peek length).length
  case neg =>
    rw [ofCount_run_over bounded] at ran
    contradiction
  rw [ofCount_run bounded, ok_bind] at ran
  refine ⟨n, after, scatterRead_run rc bounded sc, ?_⟩
  let used := q.consumedLength length n
  let newPipe := q.consume used
  let saved := {after with kernel.pipes := after.kernel.pipes.insert id newPipe}
  let woke := {saved with kernel := saved.kernel.notifyPipeWriters id (Poll.writableMask.setWidth 32)}
  let value := Outcome.returns (if used == 0 then Errno.EFAULT.result else BitVec.ofNat 64 used)
  change ((if q.isFull && decide (newPipe.buffers.length < q.buffers.length)
    then _ else _ : SysM Outcome).run saved) = _ at ran
  split at ran
  · change Except.ok (ε := Stop) (value, woke) = .ok (out, final) at ran
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj ran)
    refine ⟨rfl, ?_, rfl, rfl⟩
    change (after.kernel.pipes.insert id newPipe).get? id = some newPipe
    simp
  · change Except.ok (ε := Stop) (value, saved) = .ok (out, final) at ran
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj ran)
    refine ⟨rfl, ?_, rfl, rfl⟩
    change (after.kernel.pipes.insert id newPipe).get? id = some newPipe
    simp

end ProvableZdr.Gate.Contracts.Sink
