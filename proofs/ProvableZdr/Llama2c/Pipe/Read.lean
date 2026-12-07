import ProvableZdr.Llama2c.Pipe.Launch
import LinuxUserProofs.Process.PipeVectorTransfer

namespace ProvableZdr.Llama2c.Pipe

open LinuxUser LinuxUser.Syscalls LinuxUser.Syscalls.Files

private theorem ok_bind {α β : Type} (x : α) (f : α → Except Stop β) :
    (Except.ok x >>= f) = f x := rfl

private def getQueue (id : PipeId) : SysM LinuxUser.Pipe := do
  let some q := (← get).kernel.pipe? id | throw (.gap "pipe target is absent")
  return q

private theorem getQueue_found (ctx : Context) {id q} (found : ctx.kernel.pipe? id = some q) :
    (getQueue id).run ctx = .ok (q, ctx) := by
  simp only [getQueue, StateT.run_bind, StateT.run_get, pure_bind, found]
  rfl

/-- The copy step of a pipe read (lean-x86): the reply's count comes first (`readCount`),
then the copy of that prefix (`scatterWithCount`, whose end the read ignores), then the bound on
the count (`ReadChoice.ofCount`). -/
def countedScatter (buffers : List UserBuffer) (bytes : List UInt8) : SysM Nat := do
  let copied ← readCount
  discard <| scatterWithCount buffers bytes copied
  if bytes.length < copied then throw (.input .invalid)
  return copied

/-- `discard` keeps the state of the copy it runs. -/
private theorem run_discard {α : Type} (x : SysM α) (ctx : Context) :
    (discard x).run ctx = (fun p => (PUnit.unit, p.2)) <$> x.run ctx := by
  change StateT.run ((fun _ : α => PUnit.unit) <$> x) ctx = _
  rw [StateT.run_map]

theorem countedScatter_run (buffers : List UserBuffer) (bytes : List UInt8) (ctx : Context) :
    (countedScatter buffers bytes).run ctx = (do
      let (copied, counted) ← readCount.run ctx
      let (_, after) ← (scatterWithCount buffers bytes copied).run counted
      if bytes.length < copied then throw (.input .invalid)
      return (copied, after) : Except Stop (Nat × Context)) := by
  simp only [countedScatter, StateT.run_bind, run_discard]
  cases readCount.run ctx with
  | error stop => rfl
  | ok pair =>
    obtain ⟨copied, c⟩ := pair
    simp only [ok_bind]
    cases (scatterWithCount buffers bytes copied).run c with
    | error stop => rfl
    | ok pair =>
      obtain ⟨_, a⟩ := pair
      by_cases over : bytes.length < copied <;> simp [over] <;> rfl

/-- The source has no writer. Every answer is therefore either a user-copy stop, EOF,
a transfer of completed buffer shares, or EFAULT. A full source can wake its writers
after a read releases a slot, even when the prompt was only a few bytes long. -/
def sourceResult (ctx : Context) (id : PipeId) (q : LinuxUser.Pipe)
    (buffers : List UserBuffer) (count : Nat) : Except Stop (Outcome × Context) := do
  if count == 0 || q.isEmpty then return (.returns 0, ctx)
  let (copied, after) ← (countedScatter buffers (q.peek count)).run ctx
  let used := q.consumedLength count copied
  let rest := q.consume used
  let k := {after.kernel with pipes := after.kernel.pipes.insert id rest}
  let k := if q.isFull && rest.buffers.length < q.buffers.length then
    k.notifyPipeWriters id (Poll.writableMask.setWidth 32) else k
  return (.returns (if used == 0 then Errno.EFAULT.result else BitVec.ofNat 64 used),
    {after with kernel := k})

theorem source_returns {ctx : Context} {id : PipeId} {q : LinuxUser.Pipe}
    {bs : List UserBuffer} {n : Nat} {o : Outcome} {after : Context}
    (accepted : sourceResult ctx id q bs n = .ok (o, after)) : ∃ r, o = .returns r := by
  unfold sourceResult at accepted
  split at accepted
  · cases accepted; exact ⟨_, rfl⟩
  · cases transfer : (countedScatter bs (q.peek n)).run ctx with
    | error stop => rw [transfer] at accepted; cases accepted
    | ok pair =>
      rw [transfer] at accepted
      cases accepted; exact ⟨_, rfl⟩

/-- `ReadChoice.ofCount` bounds the reply's count by the bytes the read offered. -/
private theorem ofCount_run (available copied : Nat) (ctx : Context) :
    (Syscalls.Pipe.ReadChoice.ofCount available copied).run ctx =
      if h : copied ≤ available then .ok (⟨copied, h⟩, ctx) else .error (.input .invalid) := by
  unfold Syscalls.Pipe.ReadChoice.ofCount
  split <;> rfl

/-- Both pipe read entry points run the same iterator after a vector import: the reply's count,
the copy, then the bound on the count (lean-x86). -/
local macro "source_iterator" q:ident n:term:arg found:ident closed:ident : tactic => `(tactic|
  (change (if _ == 0 then pure (Outcome.returns 0) else (getQueue _ >>= _)).run _ = _
   split
   · simp_all [sourceResult] <;> rfl
   · rename_i nonzero
     rw [StateT.run_bind, getQueue_found _ $found, ok_bind]
     simp only [StateT.run_bind, StateT.run_get, pure_bind, ($closed),
       Bool.and_false, Bool.false_and, Bool.false_eq_true, ite_false]
     change (getQueue _ >>= _).run _ = _
     rw [StateT.run_bind, getQueue_found _ $found, ok_bind]
     cases empty : ($q).isEmpty with
     | true =>
       simp [StateT.run_bind, empty, sourceResult, ($closed)] <;> rfl
     | false =>
       simp only [empty, Bool.false_eq_true, ite_false, StateT.run_bind, sourceResult,
         Bool.or_false, nonzero, countedScatter_run]
       cases counted : readCount.run _ with
       | error stop => rfl
       | ok pair =>
         obtain ⟨copied, c⟩ := pair
         simp only [ok_bind, run_discard]
         cases scatter : (scatterWithCount _ _ copied).run c with
         | error stop => rfl
         | ok pair =>
           obtain ⟨ended, a⟩ := pair
           simp only [ok_bind]
           rw [show ((fun p => (PUnit.unit, p.snd)) <$> (Except.ok (ended, a) : Except Stop (CopyEnd × Context))) =
             .ok (PUnit.unit, a) from rfl, ok_bind, ofCount_run]
           by_cases bound : copied ≤ (($q).peek $n).length
           · simp only [bound, ↓reduceDIte, Nat.not_lt.mpr bound, ite_false, ok_bind, pure_bind]
             split <;> rfl
           · simp only [bound, ↓reduceDIte, Nat.lt_of_not_le bound, ite_true]
             rfl))

theorem source_read (ctx : Context) (endId : OpenFileId) (opened : OpenFile) {id : PipeId}
    {q : LinuxUser.Pipe} (found : ctx.kernel.pipe? id = some q)
    (closed : ctx.kernel.pipeHasWriter id = false) (address count : BitVec 64) :
    let n := min count.toNat maxRwCount
    (Syscalls.Pipe.read endId opened id address count).run ctx =
      sourceResult ctx id q [⟨address.toNat, n⟩] n := by
  dsimp only
  unfold Syscalls.Pipe.read
  source_iterator q (min count.toNat maxRwCount) found closed

theorem source_readv (ctx copied : Context) (endId : OpenFileId) (opened : OpenFile) {id : PipeId}
    {q : LinuxUser.Pipe} (found : copied.kernel.pipe? id = some q)
    (closed : copied.kernel.pipeHasWriter id = false) (vector : BitVec 64) (n : BitVec 32)
    (iter : ImportedIovecs)
    (imported : (importUserIovecs vector n.toNat).run ctx = .ok (.imported iter, copied)) :
    (Syscalls.Pipe.vector endId opened id vector n false).run ctx =
      sourceResult copied id q iter.buffers iter.request := by
  unfold Syscalls.Pipe.vector
  rw [StateT.run_bind, imported, ok_bind]
  source_iterator q iter.request found closed

/-- An admitted fault on the first nonempty destination provides a reply even when no
bytes can be consumed. It needs no knowledge of later destinations. The reply's count, zero, is
read before the copy (`readCount`, lean-x86); the copy takes the fault and ends there. -/
theorem scatter_fault (k : KernelData) (sp : AddressSpace) (b : UserBuffer) (rest : List UserBuffer)
    (bytes : List UInt8) (selected : k.currentSpace? = some sp) (nonempty : bytes ≠ [])
    (positive : b.length ≠ 0) (range : AddressSpace.isUserRange b.address
      (min b.length bytes.length) = true)
    (full : sp.accessiblePrefix k.backing .write b.address (min b.length bytes.length) =
      min b.length bytes.length) (growths : Option (List (AddressSpaceId × Nat))) (cpu : CpuInfo) :
    (scatterWithCount (b :: rest) bytes 0).run ⟨k,[.error Errno.EFAULT], [], growths, cpu⟩ =
      .ok (.environmentFault, ⟨k,[],[],growths,cpu⟩) := by
  let n := min b.length bytes.length
  have size : (bytes.take n).length = n := by simp [n]
  have pos : n ≠ 0 := by have := List.length_pos_iff.mpr nonempty; dsimp [n]; omega
  have bounds : b.address ≤ Memory.Range.taskSize ∧ n ≤ Memory.Range.taskSize - b.address := by
    simpa [AddressSpace.isUserRange, n, Memory.Range.taskSize] using range
  have addr : (BitVec.ofNat 64 b.address).toNat = b.address := by
    have lim := bounds.1
    change b.address ≤ 2^47-4096 at lim
    exact Nat.mod_eq_of_lt (by omega)
  let ctx : Context := ⟨k,[.error Errno.EFAULT],[],growths,cpu⟩
  have access : (checkUserAccess .write b.address n).run ctx = .ok ((),ctx) :=
    LinuxUserProofs.VM.checkUserAccess_run _ _ _ _ _ _ selected full
  have spaceRun : getAddressSpace.run ctx = .ok (sp,ctx) := by
    simp [getAddressSpace, StateT.run_bind, ctx, selected]; rfl
  have emptyCopy : k.copyToUser b.address [] = some k := by
    cases ht : k.currentTask? with
    | none => simp [KernelData.currentSpace?, ht] at selected
    | some t =>
      simp only [KernelData.copyToUser, ht, Option.bind_eq_bind, Option.bind_some, List.length_nil,
        show k.copyFilePages t.space b.address 0 = k from rfl, selected]
      rfl
  have sizePos : 0 < min b.length bytes.length := Nat.pos_of_ne_zero pos
  have low := Nat.not_lt.mpr bounds.1
  have zeroTest : (0 == min b.length bytes.length) = false :=
    beq_eq_false_iff_ne.mpr (Nat.ne_of_lt sizePos)
  have fault : (writeUserBytesEnd (BitVec.ofNat 64 b.address) (bytes.take n) 0 true).run ctx =
      .ok (.environmentFault, ⟨k,[],[],growths,cpu⟩) := by
    simp [writeUserBytesEnd, StateT.run_bind, size, addr, bounds.1, Nat.min_eq_left bounds.2,
      range, access, spaceRun, ok_bind, emptyCopy, full, checkShortCopyFault, readAnswer, ctx, sizePos, zeroTest, low, n]
    <;> rfl
  have take : min b.length bytes.length = n := rfl
  simp [scatterWithCount, StateT.run_bind, ok_bind, nonempty, List.forIn_cons,
    positive, take, fault, ctx]
  <;> rfl

/-- A scalar read has a complete packet whenever the offered copy-out prefix is
writable. EOF takes an empty packet. With data, the model permits a first-copy EFAULT. -/
theorem source_packet (k : KernelData) (sp : AddressSpace) (endId : OpenFileId)
    (opened : OpenFile) (id : PipeId) (q : LinuxUser.Pipe)
    (found : k.pipe? id = some q) (closed : k.pipeHasWriter id = false)
    (selected : k.currentSpace? = some sp) (address count : BitVec 64)
    (growths : Option (List (AddressSpaceId × Nat))) (cpu : CpuInfo) :
    let n := min count.toNat maxRwCount
    let bytes := q.peek n
    let size := min n bytes.length
    (0 < size → AddressSpace.isUserRange address.toNat size = true ∧
      sp.accessiblePrefix k.backing .write address.toNat size = size) →
    ∃ answers value t, (Syscalls.Pipe.read endId opened id address count).run
      ⟨k,answers,[],growths,cpu⟩ = .ok (.returns value,t) ∧ t.answers = [] := by
  intro n bytes size ready
  let ctx (a : List Answer) : Context := ⟨k,a,[],growths,cpu⟩
  have run (a) := source_read (ctx a) endId opened found closed address count
  change ∃ a v t, (Syscalls.Pipe.read endId opened id address count).run (ctx a) = .ok (.returns v,t) ∧ t.answers = []
  by_cases finished : (n == 0 || q.isEmpty) = true
  · refine ⟨[], 0, ctx [], (run []).trans ?_, rfl⟩
    change sourceResult (ctx []) id q _ n = _
    simp [sourceResult, finished]; rfl
  · have pos : n ≠ 0 := by intro h; simp [h] at finished
    -- The reply's count `c` comes first, then the copy's answers `a`.
    have offer (c a e t) (effect : (scatterWithCount [⟨address.toNat,n⟩] bytes c).run (ctx a) =
        .ok (e,t)) (complete : t.answers = []) (bound : c ≤ bytes.length) :
        ∃ a v t, (Syscalls.Pipe.read endId opened id address count).run (ctx a) = .ok (.returns v,t) ∧
          t.answers = [] := by
      refine ⟨.value c :: a, ?_⟩
      rw [run]
      change ∃ v t, sourceResult (ctx (.value c :: a)) id q [⟨address.toNat,n⟩] n = .ok (.returns v,t) ∧
        t.answers = []
      have counted : readCount.run (ctx (.value c :: a)) = .ok (c, ctx a) := rfl
      simp only [sourceResult, countedScatter_run, finished, counted, ok_bind, ← show bytes = q.peek n from rfl, effect,
        Nat.not_lt.mpr bound, ite_false]
      exact ⟨_, _, rfl, complete⟩
    by_cases empty : bytes = []
    · apply offer 0 [] .completed (ctx []) _ rfl (Nat.zero_le _)
      simp [empty, scatterWithCount]; rfl
    · have positive : 0 < size := by have := List.length_pos_iff.mpr empty; dsimp [size]; omega
      obtain ⟨range, full⟩ := ready positive
      exact offer 0 _ _ _ (scatter_fault k sp ⟨address.toNat,n⟩ [] bytes selected empty pos
        range full growths cpu) rfl (Nat.zero_le _)

end ProvableZdr.Llama2c.Pipe
