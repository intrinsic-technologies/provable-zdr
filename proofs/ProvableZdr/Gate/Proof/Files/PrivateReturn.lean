import ProvableZdr.Gate.Proof.Files.PrivateCopy
import ProvableZdr.Gate.Proof.Files.Return

namespace ProvableZdr.Gate.Proof.Files
open Spec Spec.Gate LinuxUser LinuxUser.Syscalls

/-- The filesystem tree and the bytes on every page held by an inode. -/
structure InodeFrame (k u : KernelData) : Prop where
  tree : u.fileSystem = k.fileSystem
  bytes : ∀ p ∈ k.fileSystem.pages, ∀ off < BackingStore.pageSize, u.backing.read p off = k.backing.read p off

theorem InodeFrame.refl (k : KernelData) : InodeFrame k k := ⟨rfl,fun _ _ _ _ => rfl⟩

theorem InodeFrame.trans {k u v} (x : InodeFrame k u) (y : InodeFrame u v) : InodeFrame k v :=
  ⟨y.tree.trans x.tree,fun page hp off limit =>
    (y.bytes page (x.tree ▸ hp) off limit).trans (x.bytes page hp off limit)⟩

/-- Filesystem and byte observations on a fixed set of physical pages. -/
structure PageFrame (protectedPage : BackingStore.PageId → Prop) (k u : KernelData) : Prop where
  tree : u.fileSystem = k.fileSystem
  bytes : ∀ p, protectedPage p → ∀ off < BackingStore.pageSize, u.backing.read p off = k.backing.read p off

theorem PageFrame.refl {protectedPage} (k : KernelData) : PageFrame protectedPage k k :=
  ⟨rfl,fun _ _ _ _ => rfl⟩

theorem PageFrame.trans {protectedPage k u v} (x : PageFrame protectedPage k u)
    (y : PageFrame protectedPage u v) : PageFrame protectedPage k v :=
  ⟨y.tree.trans x.tree,fun p hp off limit => (y.bytes p hp off limit).trans (x.bytes p hp off limit)⟩

variable {protectedPage : BackingStore.PageId → Prop}

private theorem PageFrame.modifyTask (k : KernelData) (tid f) : PageFrame protectedPage k (k.modifyTask tid f) :=
  ⟨rfl,fun _ _ _ _ => rfl⟩

/-- Kernel fields that survive a copy to PID 1's writable anonymous pages, including
the four ID stores on return to a registered rseq area. -/
structure PrivateReturnFrame (protectedPage : BackingStore.PageId → Prop) (k u : KernelData) : Prop
    extends PageFrame protectedPage k u where
  spaces : u.spaces = k.spaces
  cursor : u.backing.nextPage = k.backing.nextPage

private theorem PrivateReturnFrame.refl (k : KernelData) : PrivateReturnFrame protectedPage k k :=
  ⟨.refl _,rfl,rfl⟩

private theorem PrivateReturnFrame.modifyTask (k : KernelData) (tid f) :
    PrivateReturnFrame protectedPage k (k.modifyTask tid f) := ⟨.modifyTask _ _ _,rfl,rfl⟩

private theorem PrivateReturnFrame.trans {k u v} (x : PrivateReturnFrame protectedPage k u)
    (y : PrivateReturnFrame protectedPage u v) : PrivateReturnFrame protectedPage k v :=
  ⟨x.toPageFrame.trans y.toPageFrame,y.spaces.trans x.spaces,y.cursor.trans x.cursor⟩

private theorem field_files {base : BitVec 64} {failure : Stop} (fields : List (BitVec 64 × BitVec 32))
    {k after : KernelData} (priv : PrivatePages protectedPage k) {t}
    (active : k.currentTask? = some t) (space : t.space = ⟨0⟩)
    (ran : fields.foldlM (fun current (offset,value) => do
      let some next := current.copyToUser (base+offset).toNat (littleEndianBytes value.toNat 4) | throw failure
      return next) k = (.ok after : Except Stop KernelData)) : PrivateReturnFrame protectedPage k after := by
  induction fields generalizing k with
  | nil => cases ran; exact .refl _
  | cons field rest ih =>
    obtain ⟨offset,value⟩ := field
    rw [List.foldlM_cons] at ran
    cases copied : k.copyToUser (base+offset).toNat (littleEndianBytes value.toNat 4) with
    | none => simp only [copied] at ran; cases ran
    | some mid =>
      simp only [copied,pure_bind] at ran
      obtain ⟨eq,cursor,bytes⟩ := private_copy_memory priv active space copied
      have pass : PrivatePages protectedPage mid := by
        rw [eq]; exact ⟨priv.anonymous,priv.disjoint⟩
      have frame : PrivateReturnFrame protectedPage k mid := ⟨⟨by rw [eq],bytes⟩,by rw [eq],cursor⟩
      have current : mid.currentTask? = some t := by rw [eq]; exact active
      exact frame.trans (ih pass current ran)

private theorem refresh_files {k after : KernelData} (priv : PrivatePages protectedPage k)
    (spaces : ∀ t, k.task? pid1 = some t → t.space = ⟨0⟩)
    (ran : Rseq.refresh k pid1 = .ok after) : PrivateReturnFrame protectedPage k after := by
  unfold Rseq.refresh at ran
  split at ran <;> try (cases ran; exact .refl _)
  rename_i t found
  split at ran
  · rename_i registration _
    try dsimp only at ran
    split at ran <;> try contradiction
    try dsimp only at ran
    split at ran <;> try contradiction
    try dsimp only at ran
    split at ran <;> try contradiction
    try dsimp only at ran
    split at ran <;> try contradiction
    try dsimp only at ran
    split at ran <;> try contradiction
    have current : k.current = some pid1 := by
      first | assumption | (rename_i h; simp_all)
    have active : k.currentTask? = some t := by simp [KernelData.currentTask?,current,found]
    change (do
      let next ← (Rseq.idFields k.processor.id k.processor.id k.processor.node Rseq.singleCpuMmCid).foldlM
        (fun current (off,v) => do
          let some out := current.copyToUser (registration.address+off).toNat (littleEndianBytes v.toNat 4)
            | throw (.gap "rseq return-to-user access would force SIGSEGV or require a kernel page fault")
          return out) k
      return next.modifyTask pid1 fun t => {t with rseqNotify := false}) = (.ok after : Except Stop KernelData) at ran
    generalize h : (List.foldlM (m := Except Stop) _ k (Rseq.idFields k.processor.id k.processor.id k.processor.node Rseq.singleCpuMmCid) : Except Stop KernelData) = writes at ran
    cases writes with
    | error _ => contradiction
    | ok next =>
      cases ran
      exact (field_files (base := registration.address) _ priv active (spaces t found) h).trans (.modifyTask _ _ _)
  · split at ran <;> cases ran <;> first | exact .refl _ | exact .modifyTask _ _ _


/-- A PID-1 rseq refresh preserves the address spaces, allocation cursor and
protected bytes, including when the registration writes its ID fields. -/
theorem rseq_return_memory {s u : KernelState} {es out}
    (priv : PrivatePages protectedPage s.external)
    (spaces : ∀ t, s.external.task? pid1 = some t → t.space = ⟨0⟩)
    (ran : Rseq.onUserReturn pid1 (.next s es) = .next u out) : PrivateReturnFrame protectedPage s.external u.external := by
  simp only [Rseq.onUserReturn] at ran
  cases check : Rseq.refreshIfNotified s.external pid1 with
  | error stop => rw [check] at ran; cases stop <;> contradiction
  | ok next =>
    rw [check] at ran; cases ran
    unfold Rseq.refreshIfNotified at check
    split at check
    · exact refresh_files priv spaces check
    · cases check; exact .refl _

/-- Invert an accepted quiet syscall return through the pending entry, the
actual resumed user context and Linux's optional rseq refresh. -/
theorem quiet_user_return {s u : KernelState} {p : Machine.Platform} {r : Result} {es value}
    (returned : r.outcome = .returns value)
    (quiet : ∀ t, r.kernel.task? pid1 = some t → t.signalPending = false)
    (done_ : Engine.completeSyscall p s pid1 r = .next u es) :
    ∃ call : KernelData.PendingSyscall r.kernel pid1,
      let ret := Engine.resumeSyscall {s with external := r.kernel} call (Engine.returnFromSyscall call.entry value)
      ret.external.task? pid1 = some {call.task with phase := .user} ∧
        Rseq.onUserReturn pid1 (.next ret r.events) = .next u es := by
  simp only [Engine.completeSyscall,returned,Rseq.guardTransition] at done_
  split at done_ <;> try contradiction
  split at done_
  · exact absurd done_ ProvableZdr.Gate.LinuxLemmas.gap_ite_ne_next
  cases caller : r.kernel.pendingSyscall? pid1 with
  | none => simp [caller] at done_
  | some call =>
    simp only [caller] at done_
    let resumed := Engine.resumeSyscall {s with external := r.kernel} call (Engine.returnFromSyscall call.entry value)
    let t := {call.task with phase := Task.Phase.user}
    have present : resumed.external.task? pid1 = some t := by
      simp [resumed,t,Engine.resumeSyscall,LinuxUserProofs.task?_setTask]
    have quiet' : t.signalPending = false := quiet call.task (Option.get_mem call.present)
    change Engine.deliverSignals p resumed pid1 r.events = .next u es at done_
    simp only [Engine.deliverSignals,present,quiet',Bool.false_eq_true,ite_false] at done_
    exact ⟨call,present,done_⟩

/-- A quiet PID-1 syscall return preserves every protected byte even when rseq
is registered and all four ID stores are requested. -/
theorem quiet_return_memory {s u : KernelState} {p : Machine.Platform} {r : Result} {es value}
    (returned : r.outcome = .returns value) (priv : PrivatePages protectedPage r.kernel)
    (live : ∀ t, r.kernel.task? pid1 = some t → t.signalPending = false ∧ t.space = ⟨0⟩)
    (done_ : Engine.completeSyscall p s pid1 r = .next u es) : PrivateReturnFrame protectedPage r.kernel u.external := by
  obtain ⟨call,present,refresh⟩ := quiet_user_return returned (fun t found => (live t found).1) done_
  let resumed := Engine.resumeSyscall {s with external := r.kernel} call (Engine.returnFromSyscall call.entry value)
  have frame : PrivateReturnFrame protectedPage r.kernel resumed.external := ⟨⟨rfl,fun _ _ _ _ => rfl⟩,rfl,rfl⟩
  refine frame.trans (rseq_return_memory (s := resumed) ⟨priv.anonymous,priv.disjoint⟩ ?_ refresh)
  intro t newer
  cases Option.some.inj (present.symm.trans newer)
  exact (live call.task (Option.get_mem call.present)).2

theorem quiet_return_on_pages {s u : KernelState} {p : Machine.Platform} {r : Result} {es value}
    (returned : r.outcome = .returns value) (priv : PrivatePages protectedPage r.kernel)
    (live : ∀ t, r.kernel.task? pid1 = some t → t.signalPending = false ∧ t.space = ⟨0⟩)
    (done_ : Engine.completeSyscall p s pid1 r = .next u es) : PageFrame protectedPage r.kernel u.external :=
  (quiet_return_memory returned priv live done_).toPageFrame

/-- The only kernel update on return to an unregistered task clears its
notification. Both outcomes retain the complete backing store. -/
theorem unregistered_user_return {s u : KernelState} {tid es out t}
    (present : s.external.task? tid = some t) (unregistered : t.rseq = none)
    (refresh : Rseq.onUserReturn tid (.next s es) = .next u out) :
    u.external = s.external ∨ u.external = s.external.modifyTask tid Rseq.clear := by
  simp only [Rseq.onUserReturn] at refresh
  cases check : Rseq.refreshIfNotified s.external tid with
  | error stop => rw [check] at refresh; cases stop <;> contradiction
  | ok after =>
    rw [check] at refresh
    cases refresh
    unfold Rseq.refreshIfNotified at check
    split at check
    · simp only [Rseq.refresh,present,unregistered] at check
      split at check <;> cases check <;> simp
    · cases check; exact .inl rfl

/-- An unregistered task has no rseq destination. Even a scheduled refresh
can only clear its notification bit, leaving all backing bytes intact. -/
theorem quiet_return_unregistered {s u : KernelState} {p : Machine.Platform} {r : Result} {es value}
    (returned : r.outcome = .returns value)
    (live : ∀ t, r.kernel.task? pid1 = some t → t.signalPending = false ∧ t.rseq = none)
    (done_ : Engine.completeSyscall p s pid1 r = .next u es) : PageFrame protectedPage r.kernel u.external := by
  obtain ⟨call,present,refresh⟩ := quiet_user_return returned (fun t found => (live t found).1) done_
  let resumed := Engine.resumeSyscall {s with external := r.kernel} call (Engine.returnFromSyscall call.entry value)
  change Rseq.onUserReturn pid1 (.next resumed r.events) = .next u es at refresh
  let t := {call.task with phase := Task.Phase.user}
  have task : resumed.external.task? pid1 = some t := present
  have unregistered : t.rseq = none := (live call.task (Option.get_mem call.present)).2
  have frame : PageFrame protectedPage r.kernel resumed.external := ⟨rfl,fun _ _ _ _ => rfl⟩
  rcases unregistered_user_return task unregistered refresh with same | cleared
  · rw [same]; exact frame
  · rw [cleared]; exact frame.trans (.modifyTask _ _ _)

theorem quiet_return_files {s u : KernelState} {p : Machine.Platform} {r : Result} {es value}
    (returned : r.outcome = .returns value) (priv : Control.PrivateWrites r.kernel)
    (live : ∀ t, r.kernel.task? pid1 = some t → t.signalPending = false ∧ t.space = ⟨0⟩)
    (done_ : Engine.completeSyscall p s pid1 r = .next u es) : InodeFrame r.kernel u.external := by
  have frame := quiet_return_on_pages returned (.of_files priv) live done_
  exact ⟨frame.tree,frame.bytes⟩

end ProvableZdr.Gate.Proof.Files
