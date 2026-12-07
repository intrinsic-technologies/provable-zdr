import ProvableZdr.Gate.Proof.Files.ModelWriteKernel
import ProvableZdr.Gate.Proof.Files.WriteBufferChecks
import ProvableZdr.Gate.Proof.Machine.Extra.ChildOpenFault
import ProvableZdr.Gate.Proof.Machine.Extra.ChildOpenGrowth
import ProvableZdr.Gate.Contracts.Attempt.Private

/-! # The write buffer across stack retries

A write on a regular file asks for a stack retry only from a copy of its own
buffer. The fault is then at an unmapped page at or above the buffer's first
page, in the caller's address space. Growing the stack there leaves every
buffer byte that was readable before as it was, so the committed run of the
handler reads the same prefix of the buffer as the entry state holds.

`WriteBufferChecks.regular` excludes a retry when the whole requested range is
accessible. Here nothing is assumed about the range. -/

namespace ProvableZdr.Gate.Proof.Files.ModelWrite
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUser.Syscalls LinuxUser.Syscalls.Files
open WriteActions (KernelKeeps)
open Extra.ChildTrack (open_growth_space readPrefix_cons)

/-- The fault of a stack retry requested from `k` by a copy at `addr`. -/
def FaultAt (k : KernelData) (addr sid start : Nat) : Prop :=
  ∀ task sp, k.currentTask? = some task → k.space? task.space = some sp →
    sid = task.space.val ∧ addr / BackingStore.pageSize ≤ start ∧ sp.mapping? start = none

/-- Every stack retry that `act` requests from `k` is the fault of a copy at `addr`. -/
def RetryAt (k : KernelData) {α} (act : SysM α) (addr : Nat) : Prop :=
  ∀ ctx, ctx.kernel = k → ∀ sid start count rest,
    act.run ctx = .error (.input (.grewStack sid start count rest)) → FaultAt k addr sid start

namespace RetryAt

theorem never {k : KernelData} {addr : Nat} {α} {act : SysM α} (safe : WriteBufferChecks.NoRetry k act) :
    RetryAt k act addr :=
  fun ctx origin sid start count rest grew => (safe ctx origin sid start count rest grew).elim

theorem free {k : KernelData} {addr : Nat} {α} {act : SysM α} (safe : NoGrowth act) : RetryAt k act addr :=
  fun ctx _ sid start count rest grew => (safe ctx sid start count rest grew).elim

theorem cast {k : KernelData} {a b : Nat} {α} {act : SysM α} (h : RetryAt k act a) (same : a = b) :
    RetryAt k act b := same ▸ h

theorem before {k : KernelData} {addr : Nat} {α β} {act : SysM α} {f : α → SysM β}
    (first : RetryAt k act addr) (same : KernelKeeps (· = k) act) (tail : ∀ v, RetryAt k (f v) addr) :
    RetryAt k (act >>= f) addr := by
  intro ctx origin sid start count rest grew
  rw [StateT.run_bind] at grew
  cases ran : act.run ctx with
  | error stop => rw [ran] at grew; cases grew; exact first ctx origin _ _ _ _ ran
  | ok pair =>
    obtain ⟨v,mid⟩ := pair
    rw [ran] at grew
    exact tail v mid (same origin ran) _ _ _ _ grew

theorem finish {k : KernelData} {addr : Nat} {α β} {act : SysM α} {f : α → SysM β}
    (first : RetryAt k act addr) (tail : ∀ v, NoGrowth (f v)) : RetryAt k (act >>= f) addr := by
  intro ctx origin sid start count rest grew
  rw [StateT.run_bind] at grew
  cases ran : act.run ctx with
  | error stop => rw [ran] at grew; cases grew; exact first ctx origin _ _ _ _ ran
  | ok pair => obtain ⟨v,mid⟩ := pair; rw [ran] at grew; exact (tail v mid _ _ _ _ grew).elim

end RetryAt

/-- The access check of a copy: its only retry is its own fault. -/
theorem access_at (k : KernelData) (addr n : Nat) : RetryAt k (checkUserAccess .read addr n) addr := by
  rintro ctx rfl sid start count rest grew task sp active vm
  unfold checkUserAccess at grew
  simp only [StateT.run_bind, StateT.run_get, pure_bind, active] at grew
  unfold checkUserAccessFor at grew
  simp only [StateT.run_bind, StateT.run_get, pure_bind] at grew
  split at grew <;> first
    | (solve | cases grew)
    | exact (privconst% ProvableZdr.Gate.Proof.Machine.Extra.ChildOpenFault
        ProvableZdr.Gate.Proof.Extra.ChildTrack.check_fault) vm grew

/-- Copy of the local `packet` macro of `WriteBufferChecks.lean`. -/
local macro "packet" : tactic => `(tactic| (try dsimp only) <;> first
  | with_reducible exact NoGrowth.answer
  | exact NoGrowth.get
  | apply (privconst% ProvableZdr.Gate.Proof.Files.WriteBufferChecks
      ProvableZdr.Gate.Proof.Files.WriteBufferChecks.missing_fact)
  | with_reducible apply NoGrowth.pure
  | with_reducible apply NoGrowth.gap
  | with_reducible apply NoGrowth.invariant
  | with_reducible exact NoGrowth.invalid
  | with_reducible exact NoGrowth.missing
  | with_reducible apply NoGrowth.branch
  | with_reducible refine NoGrowth.dependent (fun _ => ?_) (fun _ => ?_)
  | with_reducible refine NoGrowth.bind ?_ (fun _ => ?_)
  | split)

/-- Copy of the local `packet_safe` macro of `WriteBufferChecks.lean`. -/
local macro "packet_safe" : tactic => `(tactic| first
  | apply (privconst% ProvableZdr.Gate.Proof.Files.WriteBufferChecks ProvableZdr.Gate.Proof.Files.WriteBufferChecks.select)
  | apply (privconst% ProvableZdr.Gate.Proof.Files.WriteBufferChecks ProvableZdr.Gate.Proof.Files.WriteBufferChecks.applied)
  | apply (privconst% ProvableZdr.Gate.Proof.Files.WriteBufferChecks ProvableZdr.Gate.Proof.Files.WriteBufferChecks.resource)
  | apply (privconst% ProvableZdr.Gate.Proof.Files.WriteBufferChecks ProvableZdr.Gate.Proof.Files.WriteBufferChecks.before_seal)
  | apply (privconst% ProvableZdr.Gate.Proof.Files.WriteBufferChecks ProvableZdr.Gate.Proof.Files.WriteBufferChecks.before_size)
  | apply (privconst% ProvableZdr.Gate.Proof.Files.WriteBufferChecks ProvableZdr.Gate.Proof.Files.WriteBufferChecks.device)
  | apply (privconst% ProvableZdr.Gate.Proof.Files.WriteBufferChecks ProvableZdr.Gate.Proof.Files.WriteBufferChecks.unsealed)
  | apply (privconst% ProvableZdr.Gate.Proof.Files.WriteBufferChecks ProvableZdr.Gate.Proof.Files.WriteBufferChecks.holds)
  | exact (privconst% ProvableZdr.Gate.Proof.Files.WriteBufferChecks ProvableZdr.Gate.Proof.Files.WriteBufferChecks.current_task)
  | apply (privconst% ProvableZdr.Gate.Proof.Files.WriteBufferChecks ProvableZdr.Gate.Proof.Files.WriteBufferChecks.file_choice)
  | packet)

/-- `WriteBufferChecks.known_check` without the accessible range. -/
private theorem known_at {k : KernelData} {transfer : WriteTransferContext}
    (known : WriteKnownContext k transfer)
    (drop : ∀ ctx : Context, ctx.kernel = k → SendSignal.sendFileSizeSignal ctx = .ok ((),ctx))
    (md cred) : RetryAt k (known.refusal? "write" md cred) transfer.buffer := by
  unfold WriteKnownContext.refusal? writeRefusal?
  refine .before (.never ((privconst% ProvableZdr.Gate.Proof.Files.WriteBufferChecks
      ProvableZdr.Gate.Proof.Files.WriteBufferChecks.limit_check) drop _ _ _ _ _))
    (by
      apply WriteActions.KernelKeeps.size_refusal_with
      apply (privconst% ProvableZdr.Gate.Proof.Files.WriteBufferChecks
        ProvableZdr.Gate.Proof.Files.WriteBufferChecks.signal_keeps)
      exact drop) ?_
  intro refusal
  cases refusal with
  | some result => exact .free (NoGrowth.pure _)
  | none =>
    dsimp only
    split
    · apply RetryAt.free
      repeat' first | (intro ctx sid start count rest bad; cases bad) | packet_safe
    · split
      · exact .free (NoGrowth.gap _)
      · exact .finish (access_at _ _ _) (fun _ => NoGrowth.pure _)

/-- `WriteBufferChecks.file` without the accessible range. -/
private theorem file_at {k : KernelData} {table} (d : DescriptorContext k table)
    (drop : ∀ ctx : Context, ctx.kernel = k → SendSignal.sendFileSizeSignal ctx = .ok ((),ctx))
    (space : AddressSpace) (addr count : BitVec 64) :
    RetryAt k (Write.executeFile d space addr count) addr.toNat := by
  unfold Write.executeFile
  split
  · repeat' ((try dsimp only) <;> first
      | with_reducible exact RetryAt.free (NoGrowth.pure _)
      | with_reducible exact RetryAt.free ((privconst% ProvableZdr.Gate.Proof.Files.WriteBufferChecks ProvableZdr.Gate.Proof.Files.WriteBufferChecks.file_choice) _ _)
      | with_reducible refine RetryAt.before (RetryAt.free ((privconst% ProvableZdr.Gate.Proof.Files.WriteBufferChecks ProvableZdr.Gate.Proof.Files.WriteBufferChecks.direct_gap) _ _)) (by apply WriteActions.direct) (fun _ => ?_)
      | with_reducible refine RetryAt.before (RetryAt.free ((privconst% ProvableZdr.Gate.Proof.Files.WriteBufferChecks ProvableZdr.Gate.Proof.Files.WriteBufferChecks.immutable) _ _)) (by apply WriteActions.immutable) (fun _ => ?_)
      | with_reducible refine RetryAt.before (RetryAt.free ((privconst% ProvableZdr.Gate.Proof.Files.WriteBufferChecks ProvableZdr.Gate.Proof.Files.WriteBufferChecks.device) _ _)) (by apply WriteActions.device) (fun _ => ?_)
      | with_reducible refine RetryAt.before (RetryAt.free ((privconst% ProvableZdr.Gate.Proof.Files.WriteBufferChecks ProvableZdr.Gate.Proof.Files.WriteBufferChecks.resource) _)) (by apply WriteActions.KernelKeeps.limit) (fun _ => ?_)
      | with_reducible refine RetryAt.before (RetryAt.free (privconst% ProvableZdr.Gate.Proof.Files.WriteBufferChecks ProvableZdr.Gate.Proof.Files.WriteBufferChecks.current_task)) (by apply WriteActions.KernelKeeps.task) (fun _ => ?_)
      | with_reducible refine RetryAt.before (RetryAt.free ((privconst% ProvableZdr.Gate.Proof.Files.WriteBufferChecks ProvableZdr.Gate.Proof.Files.WriteBufferChecks.unsealed) _ _)) (by apply WriteActions.unsealed) (fun _ => ?_)
      | with_reducible refine RetryAt.before (RetryAt.never ((privconst% ProvableZdr.Gate.Proof.Files.WriteBufferChecks ProvableZdr.Gate.Proof.Files.WriteBufferChecks.limit_check) drop _ _ _ _ _)) (by apply WriteActions.KernelKeeps.size_refusal_with; apply (privconst% ProvableZdr.Gate.Proof.Files.WriteBufferChecks ProvableZdr.Gate.Proof.Files.WriteBufferChecks.signal_keeps); exact drop) (fun _ => ?_)
      | with_reducible refine RetryAt.finish (RetryAt.cast (known_at _ drop _ _) ?_) (fun _ => ?_)
      | exact rfl
      | with_reducible refine RetryAt.finish (access_at _ _ _) (fun _ => ?_)
      | with_reducible apply (privconst% ProvableZdr.Gate.Proof.Files.WriteBufferChecks ProvableZdr.Gate.Proof.Files.WriteBufferChecks.file_choice)
      | with_reducible apply NoGrowth.pure
      | split)
  · exact RetryAt.free (NoGrowth.gap _)

/-- A write on a regular file asks for a stack retry only from a copy of its
buffer. This is `WriteBufferChecks.regular` without the accessible range. -/
theorem regular_at {k : KernelData} (args : Write.Arguments) {opened : OpenFile} {id}
    (drop : ∀ ctx : Context, ctx.kernel = k → SendSignal.sendFileSizeSignal ctx = .ok ((),ctx))
    (target : opened.target = .file id) (desc : WriteDescription k args.descriptor.toNat opened) :
    RetryAt k (Write.execute args) args.buffer.toNat := by
  rintro ctx rfl sid start count rest grew
  unfold Write.execute getFileTable getAddressSpace at grew
  simp only [StateT.run_bind,StateT.run_get,pure_bind] at grew
  cases tab : ctx.kernel.currentFileTable? with
  | none => rw [tab] at grew; cases grew
  | some table =>
    rw [tab] at grew
    simp only [StateT.run_pure,pure_bind] at grew
    cases sp : ctx.kernel.currentSpace? with
    | none => rw [sp] at grew; cases grew
    | some space =>
      rw [sp] at grew
      simp only [StateT.run_pure,pure_bind] at grew
      unfold descriptorContext? at grew
      split at grew
      · simp only [StateT.run_pure,pure_bind] at grew; contradiction
      · rename_i entry present
        split at grew
        · simp only [StateT.run_pure,pure_bind] at grew; contradiction
        · rename_i f openedAt
          let d : DescriptorContext ctx.kernel table := ⟨_,entry,f,present,openedAt⟩
          have regularFile : d.openFile.target = .file id :=
            (congrArg OpenFile.target (desc table tab d rfl)).trans target
          simp only [StateT.run_pure,pure_bind] at grew
          apply RetryAt.before (RetryAt.free ((privconst% ProvableZdr.Gate.Proof.Files.WriteBufferChecks
            ProvableZdr.Gate.Proof.Files.WriteBufferChecks.checked) d _ _)) (by apply WriteActions.checked)
            (fun result => ?_) ctx rfl _ _ _ _ grew
          cases result with
          | error => exact RetryAt.free (NoGrowth.pure _)
          | ok access =>
            change RetryAt ctx.kernel (FileOperations.write d space args.buffer args.count access) _
            unfold FileOperations.write
            split <;> first | exact file_at d drop space args.buffer args.count | simp_all

/-- Copy of the private `byte_mapping` (`Machine/Extra/ChildOpenRetry.lean`). -/
private theorem byte_mapping {sp : AddressSpace} {back : BackingStore} {a b}
    (read : sp.readByte? back .read a = some b) :
    ∃ m pb, sp.mappingAt? a = some m ∧ m.backing = some pb := by
  cases atM : sp.mappingAt? a with
  | none => simp [AddressSpace.readByte?,AddressSpace.resolve,atM] at read
  | some m =>
    cases backing : m.backing with
    | none => simp [AddressSpace.readByte?,AddressSpace.resolve,atM,backing] at read
    | some pb => exact ⟨m,pb,rfl,backing⟩

/-- Growing a stack at an unmapped page at or above the first page of a
readable range keeps the bytes of the range. `path_after_growth`
(`Machine/Extra/ChildOpenRetry.lean`) is the three-byte case. -/
theorem prefix_after_growth {k : KernelData} {id : AddressSpaceId} {sp : AddressSpace}
    {start count : Nat} {perm : AddressSpace.Permissions} {kind : AddressSpace.BackingKind} {a n : Nat}
    (vm : k.space? id = some sp)
    (allocated : ∀ q pb : Nat, (sp.pages[q]?).bind (·.backing) = some pb → pb < k.backing.nextPage)
    (above : a / BackingStore.pageSize ≤ start) (hole : sp.mapping? start = none)
    (full : (sp.readPrefix k.backing .read a n).bytes.length = n) :
    ∃ grown, (StackGrowth.grow k id start count perm kind).space? id = some grown ∧
      (grown.readPrefix (StackGrowth.grow k id start count perm kind).backing .read a n).bytes =
        (sp.readPrefix k.backing .read a n).bytes := by
  obtain ⟨grown,space,keep⟩ := open_growth_space vm start count perm kind
  have byte {addr value} (lt : addr / 4096 < start) (read : sp.readByte? k.backing .read addr = some value) :
      grown.readByte? (StackGrowth.grow k id start count perm kind).backing .read addr = some value := by
    obtain ⟨m,pb,atM,back⟩ := byte_mapping read
    have loc : LinuxUserProofs.Memory.location sp addr = some (pb,addr % BackingStore.pageSize) := by
      simp [LinuxUserProofs.Memory.location,AddressSpace.resolve,atM,back]
    have low := allocated _ _ (VM.location_backing_page loc)
    simpa only [AddressSpace.readByte?,AddressSpace.resolve,keep addr lt,atM,back,bind,Option.bind,Option.map_some,
      VM.stackGrowth_read_below _ _ _ _ _ _ _ _ low (Nat.mod_lt _ (by decide))] using read
  have step : ∀ n a, a / BackingStore.pageSize ≤ start →
      (sp.readPrefix k.backing .read a n).bytes.length = n →
      (grown.readPrefix (StackGrowth.grow k id start count perm kind).backing .read a n).bytes =
        (sp.readPrefix k.backing .read a n).bytes := by
    intro n
    induction n with
    | zero => intro a _ _; rfl
    | succ n ih =>
      intro a above full
      cases bytesEq : (sp.readPrefix k.backing .read a (n+1)).bytes with
      | nil => rw [bytesEq] at full; cases full
      | cons b bs =>
        obtain ⟨user,read,tail⟩ := readPrefix_cons bytesEq
        obtain ⟨m,pb,atM,back⟩ := byte_mapping read
        have mapped : a / BackingStore.pageSize ≠ start := by
          rintro eq
          unfold AddressSpace.mappingAt? at atM
          rw [eq,hole] at atM
          cases atM
        change a / 4096 ≤ start at above
        change a / 4096 ≠ start at mapped
        have rest : (sp.readPrefix k.backing .read (a+1) n).bytes.length = n := by
          rw [tail]
          rw [bytesEq] at full
          exact Nat.succ.inj full
        have later := ih (a+1) (by change (a+1) / 4096 ≤ start; omega) rest
        simp only [AddressSpace.readPrefix,user,Bool.not_true,Bool.false_eq_true,↓reduceIte,
          byte (by omega) read,later,tail]
  exact ⟨grown,space,step n a above full⟩

/-- The bytes the handler reads at its buffer, in every state its stack
retries reach from `k`: the bytes `k` holds there, for any prefix readable in
`k`. The caller stays the current task. -/
theorem grown_buffer {k k' : KernelData} {args : Write.Arguments} {f : OpenFile} {id : FileId}
    {t : Task} {sp : AddressSpace} {n : Nat}
    (target : f.target = .file id) (desc : WriteDescription k args.descriptor.toNat f)
    (drops : ∀ c : Context, writeSignalView c.kernel = writeSignalView k →
      SendSignal.sendFileSizeSignal c = .ok ((),c))
    (active : k.currentTask? = some t) (vm : k.space? t.space = some sp)
    (allocated : ∀ q pb : Nat, (sp.pages[q]?).bind (·.backing) = some pb → pb < k.backing.nextPage)
    (full : (sp.readPrefix k.backing .read args.buffer.toNat n).bytes.length = n)
    (grown : Grown (Write.execute args) k k') :
    k'.currentTask? = some t ∧ ∃ sp', k'.space? t.space = some sp' ∧
      (sp'.readPrefix k'.backing .read args.buffer.toNat n).bytes =
        (sp.readPrefix k.backing .read args.buffer.toNat n).bytes := by
  suffices kept : WriteDescription k' args.descriptor.toNat f ∧ writeSignalView k' = writeSignalView k ∧
      k'.currentTask? = some t ∧ ∃ sp', k'.space? t.space = some sp' ∧
        (∀ q pb : Nat, (sp'.pages[q]?).bind (·.backing) = some pb → pb < k'.backing.nextPage) ∧
        (sp'.readPrefix k'.backing .read args.buffer.toNat n).bytes =
          (sp.readPrefix k.backing .read args.buffer.toNat n).bytes by
    obtain ⟨_,_,current,sp',space,_,bytes⟩ := kept
    exact ⟨current,sp',space,bytes⟩
  induction grown with
  | same => exact ⟨desc,rfl,active,sp,vm,allocated,rfl⟩
  | @grow u sid start count rest stack _ failed _ ih =>
    obtain ⟨described,view,current,sp',space,below,bytes⟩ := ih
    obtain ⟨c,rfl,grew⟩ := failed
    obtain ⟨rfl,above,hole⟩ := regular_at args (fun ctx same => drops ctx (by rw [same]; exact view))
      target described c rfl sid start count rest grew t sp' current space
    have length : (sp'.readPrefix c.kernel.backing .read args.buffer.toNat n).bytes.length = n := by
      rw [bytes]; exact full
    obtain ⟨next,found,pages⟩ := VM.stackGrowth_pagesAllocated c.kernel t.space sp' space start count
      stack.permissions stack.kind below
    obtain ⟨other,found',same⟩ := prefix_after_growth (count := count) (perm := stack.permissions)
      (kind := stack.kind) space below above hole length
    cases Option.some.inj (found.symm.trans found')
    refine ⟨described.grow _ _ _ _ _,?_,?_,next,found,pages,same.trans bytes⟩
    · unfold StackGrowth.grow
      split <;> exact view
    · unfold StackGrowth.grow
      split <;> exact current

end ProvableZdr.Gate.Proof.Files.ModelWrite
