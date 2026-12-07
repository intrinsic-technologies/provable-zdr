import ProvableZdr.Gate.Contracts.Sink.HandlerView
import ProvableZdr.Gate.Contracts.Attempt.Private

namespace ProvableZdr.Gate.Contracts.Sink
open LinuxUser LinuxUser.Syscalls

/-- Successful wait4 operations retain the queue and open-file tables. A proof
at a saved snapshot can also reuse a kernel read earlier in the same handler. -/
def KeepsView {α : Type} (v : WaitView) (k : KernelData) (body : SysM α) : Prop := ∀ ctx value after,
  v.observe ctx.kernel = v.observe k → body.run ctx = .ok (value, after) →
    v.observe after.kernel = v.observe k

namespace KeepsView
variable {v : WaitView}

theorem bind {α β} {k : KernelData} {a : SysM α} {f : α → SysM β}
    (first : KeepsView v k a) (rest : ∀ x, KeepsView v k (f x)) : KeepsView v k (a >>= f) := by
  intro ctx y last same accepted
  rw [StateT.run_bind] at accepted
  cases h : a.run ctx with
  | error stop => rw [h] at accepted; contradiction
  | ok pair =>
    obtain ⟨x,mid⟩ := pair
    rw [h] at accepted
    exact rest x _ _ _ (first _ _ _ same h) accepted

theorem get {α} {k : KernelData} {f : Context → SysM α}
    (rest : ∀ ctx, v.observe ctx.kernel = v.observe k → KeepsView v k (f ctx)) :
    KeepsView v k ((getThe Context) >>= f) := by
  intro ctx value after same run
  exact rest ctx same _ _ _ same run

theorem ret {α} (k : KernelData) (a : α) : KeepsView v k (pure a) := by
  intro ctx a' after same h
  cases h
  exact same

theorem stop {α} (k : KernelData) (e : Stop) : KeepsView v k (throw e : SysM α) := by
  rintro _ _ _ _ ⟨⟩

theorem set {k next : KernelData} (h : v.observe next = v.observe k) :
    KeepsView v k (setKernel next) := by
  rintro _ _ _ _ ⟨⟩
  exact h

theorem stop_bind {α β} (k : KernelData) (e : Stop) (tail : α → SysM β) :
    KeepsView v k (throw e >>= tail) := by
  rintro _ _ _ _ ⟨⟩

theorem reply (k : KernelData) : KeepsView v k readAnswer := by
  rintro ⟨_,a,_,_,_⟩ _ _ same h
  cases a <;> cases h <;> exact same

theorem succeeds (k : KernelData) (err : Errno) : KeepsView v k (readSucceedsOr err) := by
  unfold readSucceedsOr
  apply bind (reply k)
  intro answer
  split <;> first | apply ret | apply stop

theorem read_task (k : KernelData) : KeepsView v k getCurrentTask := by
  unfold getCurrentTask
  apply get; intro c _
  split <;> first | apply ret | apply stop

theorem current_task (k : KernelData) (f : Task → Task) (stable : ∀ t, (f t).signalPending = t.signalPending) :
    KeepsView v k (modifyCurrentTask f) := by
  intro ctx value last before ran
  cases selected : ctx.kernel.current with
  | none =>
    simp [modifyCurrentTask, getCurrent, selected, StateT.run_bind, StateT.run_get] at ran
    cases ran
  | some tid =>
    cases found : ctx.kernel.task? tid with
    | none =>
      simp [modifyCurrentTask, getCurrent, getCurrentTask, KernelData.currentTask?, selected, found,
        StateT.run_bind, StateT.run_get] at ran
      cases ran
    | some task =>
      have current : getCurrent.run ctx = .ok (tid,ctx) := by
        simp only [getCurrent, StateT.run_bind, StateT.run_get, pure_bind, selected]; rfl
      have currentTask : ctx.kernel.currentTask? = some task := by
        simp [KernelData.currentTask?, selected, found]
      have reader : getCurrentTask.run ctx = .ok (task,ctx) := by
        simp only [getCurrentTask, StateT.run_bind, StateT.run_get, pure_bind, currentTask]; rfl
      have executed : (modifyCurrentTask f).run ctx =
          .ok ((),{ctx with kernel := ctx.kernel.setTask tid (f task)}) := by
        simp only [modifyCurrentTask, StateT.run_bind, current]
        change (getCurrentTask.run ctx >>= fun p =>
          (modifyKernel fun u => u.setTask tid (f p.1)).run p.2) = _
        rw [reader]
        rfl
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Except.ok.inj (ran.symm.trans executed))
      exact (v.setTask _ found stable).trans before

theorem blocking (k : KernelData) (wait : Wait) : KeepsView v k (block wait) := by
  unfold block
  apply bind (a := getSyscallEntry)
  · unfold getSyscallEntry
    apply bind (read_task k)
    intro task
    split <;> first | apply ret | apply stop
  intro entry
  apply bind (current_task k (fun t => {t with phase := .blocked entry wait}) (fun _ => rfl))
  intro; apply ret

/-- Checking a mapping may consume a stack-growth answer. It cannot itself
change the kernel resource tables, even when it marks a failed growth. -/
theorem access (k : KernelData) (a : AddressSpace.Access) (address count : Nat) :
    KeepsView v k (checkUserAccess a address count) := by
  unfold checkUserAccess
  apply get
  intro ctx _
  split <;> try apply ret
  rename_i t _
  unfold checkUserAccessFor
  apply get
  intro context _
  split
  · apply stop_bind
  · change KeepsView v k (do
      let context ← getThe Context
      let kernel := context.kernel
      let some space := kernel.space? t.space | return ()
      if space.accessiblePrefix kernel.backing a address count == count then return ()
      let .grows start pages _ _ := StackGrowth.accessOutcome kernel t.space
        ((kernel.limits? t).getD {}) a address count | return ()
      let some failed := context.failedGrowths | throw (.gap StackGrowth.copyGapReason)
      let stack := (t.space,start + pages)
      if failed.contains stack then return ()
      if ← readSucceedsOr Errno.EFAULT then
        throw (.input (.grewStack t.space.val start pages (← getThe Context).answers.length))
      modify fun c => {c with failedGrowths := some (stack :: failed)})
    apply get; intro c _
    try dsimp only
    split <;> try exact ret k ()
    split
    · exact ret k ()
    split <;> try exact ret k ()
    split <;> try apply stop
    try dsimp only
    split
    · exact ret k ()
    apply bind (succeeds k _)
    intro flag
    split
    · apply get; intro c _; apply stop_bind
    · rintro _ _ _ same ⟨⟩; exact same

private theorem failed (k : KernelData) (address : BitVec 64) (count : Nat) :
    KeepsView v k (failStore address count) := by
  unfold failStore modifyKernel
  apply get; intro c same
  exact set ((v.copy (failed_store_tables _ _ _)).trans same)

/-- On lean-x86 the scalar store behind `writeUser32`/`writeUser64` is private to
`LinuxUser.Syscalls.UserMemory`; its body is unchanged. -/
theorem scalar (k : KernelData) (n : Nat) (address : BitVec 64) (value : BitVec (8*n)) :
    KeepsView v k ((privconst% LinuxUser.Syscalls.UserMemory LinuxUser.Syscalls.writeUserScalar)
      n address value) := by
  change KeepsView v k (do
    checkUserAccess .write address.toNat n
    let kernel := (← MonadState.get).kernel
    let stored := if AddressSpace.isUserRange address.toNat n then
        kernel.copyToUser address.toNat (littleEndianBytes value.toNat n) else none
    let some kernel := stored | do failStore address n; return false
    if !(← readSucceedsOr Errno.EFAULT) then
      failStore address n
      return false
    setKernel kernel
    return true)
  apply bind (access _ _ _ _); intro _
  apply get; intro c same
  dsimp only
  split
  · rename_i stored how
    have good : c.kernel.copyToUser address.toNat (littleEndianBytes value.toNat n) = some stored := by
      split at how <;> first | exact how | contradiction
    apply bind (succeeds k _); intro flag
    split
    · apply bind (failed k _ _); intro; apply ret
    · apply bind (set ((v.copy (copy_tables good)).trans same)); intro; apply ret
  · apply bind (failed k _ _); intro; apply ret

private theorem space (k : KernelData) : KeepsView v k getAddressSpace := by
  unfold getAddressSpace
  apply get; intro c _
  split <;> first | apply ret | apply stop

private theorem short_copy (k : KernelData) (count reached : Nat) :
    KeepsView v k (checkShortCopyFault count reached) := by
  unfold checkShortCopyFault
  split
  · apply bind (reply k); intro answer
    cases answer <;> dsimp only <;> try apply stop
    split <;> first | apply stop | apply ret
  · apply ret

/-- On lean-x86 the copy-out returns how it ended (`CopyEnd`); `writeUserBytesWithCount`
reports whether that was `.completed`. -/
theorem bytesEnd (k : KernelData) (address : BitVec 64) (data : List UInt8) (count : Nat)
    (full : Bool) : KeepsView v k (writeUserBytesEnd address data count full) := by
  unfold writeUserBytesEnd
  try dsimp only
  split <;> (try (apply bind (access k _ _ _); intro _))
  all_goals
    apply get; intro c same
    apply bind (space k); intro mapping
    try dsimp only
    split
    · split <;> first | apply stop_bind | apply ret
    · split
      · apply stop_bind
      · split
        · rename_i copied how
          apply bind (short_copy k _ _); intro _
          apply bind (set ((v.copy (copy_tables how)).trans same)); intro; apply ret
        · apply stop

theorem bytesWithCount (k : KernelData) (address : BitVec 64) (data : List UInt8) (count : Nat)
    (full : Bool) : KeepsView v k (writeUserBytesWithCount address data count full) := by
  unfold writeUserBytesWithCount
  apply bind (bytesEnd k _ _ _ _); intro _
  apply ret

theorem bytes (k : KernelData) (address : BitVec 64) (data : List UInt8) (full : Bool) :
    KeepsView v k (writeUserBytes address data full) := by
  unfold writeUserBytes
  apply bind (reply k)
  intro answer
  cases answer <;> dsimp only <;> try apply stop
  exact bytesWithCount k _ _ _ _

end KeepsView
end ProvableZdr.Gate.Contracts.Sink
