import ProvableZdr.Gate.Contracts.Wire.ScatterReadback

namespace ProvableZdr.Gate.Contracts.Wire
open LinuxUser LinuxUser.Socket LinuxUser.Syscalls LinuxUser.Syscalls.Socket LinuxUser.Syscalls.Socket.Message

/-- A receive blocks or returns a signed count within the original iterator's capacity.
Errors and EOF have a zero natural count. -/
def ReceiveResult (it : SocketTransfer) (out : Outcome) : Prop :=
  out = .blocked ∨ ∃ v, out = .returns v ∧ v.toInt.toNat ≤ it.completed + it.remaining

/-- A returned receive preserves the task table. A blocked receive records the
original syscall entry and saves the iterator for its eventual resume. -/
inductive ReadTaskEffect (allowed : Wait → Prop) (before after : KernelData) : Outcome → Prop where
  | returned {v} (tasks : after.tasks = before.tasks) : ReadTaskEffect allowed before after (.returns v)
  | blocked {tid t en w} (selected : before.current = some tid) (found : before.task? tid = some t)
      (phase : t.phase = .syscall en) (wait : allowed w)
      (tasks : after.tasks = (before.setTask tid {t with phase := .blocked en w}).tasks) :
      ReadTaskEffect allowed before after .blocked

theorem ReadTaskEffect.transport {p q k k' u u' o} (effect : ReadTaskEffect p k' u o)
    (source : Attempt.SameTables k k') (target : (u' : KernelData).tasks = u.tasks)
    (allowed : ∀ w, p w → q w) : ReadTaskEffect q k u' o := by
  cases effect with
  | returned tasks => exact .returned (target.trans (tasks.trans source.tasks))
  | blocked selected found phase wait tasks =>
    refine ReadTaskEffect.blocked (source.current ▸ selected) ?_ phase (allowed _ wait) ?_
    · simpa only [KernelData.task?,source.tasks] using found
    · simpa only [KernelData.setTask,source.tasks] using target.trans tasks

abbrev ReceiveEffect (it : SocketTransfer) (before after : KernelData) (out : Outcome) :=
  ReceiveResult it out ∧ ReadTaskEffect (· = .socket (.vsock (.receive it))) before after out

/-- A return preserves the task and file tables. Every byte in its signed
return count is backed by a readable page in the scalar caller's space. -/
def ReceiveReadback (it : SocketTransfer) (k u : KernelData) (out : Outcome) : Prop :=
  ∀ v, out = .returns v → Attempt.SameTables k u ∧ ∀ base t, ScalarQueueCursor it k base t →
    ReadablePrefix u t.space base v.toInt.toNat

abbrev CheckedReceive (it : SocketTransfer) (k u : KernelData) (out : Outcome) :=
  ReceiveEffect it k u out ∧ ReceiveReadback it k u out

/-- On return a receive keeps the kernel tables, including descriptor tables.
On blocking it performs exactly the recorded task update. -/
inductive ReceiveKernel (it : SocketTransfer) (k u : KernelData) : Outcome → Prop where
  | returned {v} (tables : ReadTables k u) : ReceiveKernel it k u (.returns v)
  | blocked {tid t en} (selected : k.current = some tid) (found : k.task? tid = some t)
      (phase : t.phase = .syscall en) (written : u = k.setTask tid
        {t with phase := .blocked en (.socket (.vsock (.receive it)))}) : ReceiveKernel it k u .blocked

private theorem nat_return_le (n : Nat) : (BitVec.ofNat 64 n).toInt.toNat ≤ n := by
  have reduced := Nat.mod_le n (2^64)
  rw [BitVec.toInt_eq_toNat_cond,BitVec.toNat_ofNat]
  split <;> omega

theorem errno_return_count (err : Errno) : err.result.toInt.toNat = 0 := by
  obtain ⟨n,lo,hi⟩ := err
  change (BitVec.ofInt 64 (-(n : Int))).toInt.toNat = 0
  rw [BitVec.toInt_ofInt_eq_self (by decide) (by change -9223372036854775808 ≤ -(n : Int); omega)
    (by change -(n : Int) < 9223372036854775808; omega)]
  omega

private theorem stopped_le (it : SocketTransfer) (err : Errno) :
    (if it.completed == 0 then err.result else BitVec.ofNat 64 it.completed).toInt.toNat ≤ it.completed := by
  split
  · rw [errno_return_count]; omega
  · exact nat_return_le _

private theorem unchanged {it k v} (small : v.toInt.toNat ≤ it.completed) :
    CheckedReceive it k k (.returns v) ∧ ReceiveKernel it k k (.returns v) := by
  refine ⟨?_,.returned (.refl _)⟩
  refine ⟨⟨.inr ⟨_,rfl,by omega⟩,.returned rfl⟩,?_⟩
  rintro _ ⟨⟩
  exact ⟨.refl _,fun _ _ cur i hi => cur.pages i (by omega)⟩

private theorem queue_result {ctx it id sock peer q out after} (connected : Connected ctx it id sock peer q)
    {resuming} (opened : (!resuming && q.closing) = false)
    (canRead : (!resuming && sock.shutdown.read) = false) (remaining : it.remaining ≠ 0)
    (nonempty : q.received.isEmpty = false) (ran : (Vsock.receive it resuming).run ctx = .ok (out,after)) :
    CheckedReceive it ctx.kernel after.kernel out ∧ ReceiveKernel it ctx.kernel after.kernel out := by
  rcases receive_queue_cases connected resuming opened canRead remaining nonempty ran with
    ⟨last,rest,copies,rfl⟩ | ⟨copied,last,rest,fault,rfl⟩
  · have small := nat_return_le (min it.remaining q.received.length)
    have count := copies.account.1
    have fits := Nat.min_le_left it.remaining q.received.length
    refine ⟨?_,.returned copies.readTables⟩
    refine ⟨⟨.inr ⟨_,rfl,by omega⟩,.returned copies.tables.tasks⟩,?_⟩
    rintro _ ⟨⟩
    exact ⟨copies.tables,fun _ _ cur i hi => copies.readable cur i (by omega)⟩
  · have small : (if sock.shutdown.read then 0 else Errno.EFAULT.result : BitVec 64).toInt.toNat = 0 := by
      split
      · rfl
      · exact errno_return_count _
    refine ⟨?_,.returned fault.readTables⟩
    refine ⟨⟨.inr ⟨_,rfl,by omega⟩,.returned fault.tables.tasks⟩,?_⟩
    rintro _ ⟨⟩
    exact ⟨fault.tables,fun _ _ _ i hi => absurd hi (by omega)⟩

private theorem wait_result {ctx it out after}
    (ran : ((privconst% LinuxUser.Syscalls.Socket.Vsock LinuxUser.Syscalls.Socket.Vsock.waitFor)
      it (.receive it)).run ctx = .ok (out,after)) : CheckedReceive it ctx.kernel after.kernel out ∧ ReceiveKernel it ctx.kernel after.kernel out := by
  change ((if it.flags &&& MSG_DONTWAIT != 0 then pure _ else getCurrentTask >>= _) : SysM Outcome).run ctx = _ at ran
  split at ran
  · cases ran; exact unchanged (stopped_le _ _)
  · obtain ⟨t,mid,task,rest⟩ := Attempt.run_bind_ok ran
    obtain ⟨rfl,_⟩ := Attempt.getCurrentTask_run task
    change ((if t.signalPending then pure _ else block _) : SysM Outcome).run mid = _ at rest
    split at rest
    · cases rest; exact unchanged (stopped_le _ _)
    · obtain ⟨rfl,tid,t,en,current,found,phase,written⟩ := Attempt.block_run_frame rest
      refine ⟨?_,.blocked current found phase written⟩
      exact ⟨⟨.inl rfl,.blocked current found phase rfl (congrArg KernelData.tasks written)⟩,fun _ eq => nomatch eq⟩

/-- Invert every accepted connected receive, including a resumed receive on a closed
socket, an empty queue with a pending error, and partial progress before a scatter fault. -/
theorem receive_kernel_checked {ctx it id sock peer q out after} (connected : Connected ctx it id sock peer q)
    (resuming : Bool) (ran : (Vsock.receive it resuming).run ctx = .ok (out,after)) : CheckedReceive it ctx.kernel after.kernel out ∧ ReceiveKernel it ctx.kernel after.kernel out := by
  by_cases queuedPath : (!resuming && q.closing) = false ∧
      (!resuming && sock.shutdown.read) = false ∧ it.remaining ≠ 0 ∧ q.received.isEmpty = false
  · exact queue_result connected queuedPath.1 queuedPath.2.1 queuedPath.2.2.1 queuedPath.2.2.2 ran
  unfold Vsock.receive at ran
  change (vsockHeld it.file >>= _).run ctx = _ at ran
  rw [StateT.run_bind,connected.held,ok_bind] at ran
  dsimp only at ran
  split at ran
  · cases ran
    cases q.done <;> first | exact unchanged (Nat.zero_le _) | exact unchanged (by rw [errno_return_count]; omega)
  split at ran
  · cases ran; exact unchanged (Nat.zero_le _)
  split at ran
  · split at ran
    · cases ran; exact unchanged (Nat.zero_le _)
    · exact wait_result ran
  · simp_all

/-- Interrupted reads may expose a pending error, EOF, or progress made before
blocking. When there is no signal, the saved iterator runs the receive handler. -/
theorem resume_receive_kernel_checked {ctx it id sock peer q out after} (connected : Connected ctx it id sock peer q)
    (interrupt : Bool) (ran : (Vsock.resumeTransfer it false interrupt).run ctx = .ok (out,after)) :
    CheckedReceive it ctx.kernel after.kernel out ∧ ReceiveKernel it ctx.kernel after.kernel out := by
  unfold Vsock.resumeTransfer at ran
  obtain ⟨task,mid,found,rest⟩ := Attempt.run_bind_ok ran
  have same := (Attempt.getCurrentTask_run found).1
  subst mid
  dsimp only at rest
  split at rest
  · cases interrupt
    · cases rest
    · change (vsockHeld it.file >>= _).run ctx = _ at rest
      rw [StateT.run_bind,connected.held,ok_bind] at rest
      dsimp only at rest
      split at rest
      · cases rest; exact unchanged (Nat.zero_le _)
      · cases rest; exact unchanged (stopped_le _ _)
  · exact receive_kernel_checked connected true rest

theorem receive_checked {ctx it id sock peer q out after} (connected : Connected ctx it id sock peer q)
    (resuming : Bool) (ran : (Vsock.receive it resuming).run ctx = .ok (out,after)) :
    CheckedReceive it ctx.kernel after.kernel out := (receive_kernel_checked connected resuming ran).1

end ProvableZdr.Gate.Contracts.Wire
