import LinuxUser.Syscalls
import ProvableZdr.Gate.Proof.MachineWaits
import ProvableZdr.Gate.Contracts.Attempt.Private

/-!
# A resumed wait's body keeps the selection (lean-x86)

In lean-x86, the `.returns` arm of `Syscalls.resumeStep` updates the current task's row
(`modifyCurrentTask`) without checking that it remained in `.syscall saved`.

This module proves that an interrupt or resume body of any wait the gate admits
(`Proof.GateWait`) that returns a value leaves the selection it started from (`returns_current`,
`returns_selected`). The only step of those bodies that can end the caller's group is the
`SIGPIPE` of a pipe write or a stream send (`Tkill.send`, then `Exit.fatal`), and such a run ends
with `.exits` (`send_current`).
-/

namespace ProvableZdr.Gate.LinuxLemmas.ResumeCurrent
open LinuxUser LinuxUser.Syscalls

local macro "unfold_priv " mod:ident name:ident : tactic =>
  `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore mod.getId.eraseMacroScopes name.getId.eraseMacroScopes)))

/-- Every successful run of `op` from a kernel selecting `cur` leaves `cur` selected. -/
def Keeps (cur : Option Tid) {α : Type} (op : SysM α) : Prop :=
  ∀ {ctx next : Context} {v : α}, ctx.kernel.current = cur → op.run ctx = .ok (v, next) →
    next.kernel.current = cur

/-- Every run of `op` from a kernel selecting `cur` that returns a value leaves `cur` selected. -/
def Returns (cur : Option Tid) (op : SysM Outcome) : Prop :=
  ∀ {ctx next : Context} {v : BitVec 64}, ctx.kernel.current = cur →
    op.run ctx = .ok (.returns v, next) → next.kernel.current = cur

/-- Every successful run of `op` yields a value with `post`. -/
def Yields {α : Type} (post : α → Prop) (op : SysM α) : Prop :=
  ∀ {ctx next : Context} {v : α}, op.run ctx = .ok (v, next) → post v

private theorem run_bind_ok {α β : Type} {a : SysM α} {f : α → SysM β} {ctx last : Context}
    {v : β} (ran : (a >>= f).run ctx = .ok (v, last)) :
    ∃ x mid, a.run ctx = .ok (x, mid) ∧ (f x).run mid = .ok (v, last) := by
  rw [StateT.run_bind] at ran
  cases first : a.run ctx with
  | error stop => rw [first] at ran; cases ran
  | ok pair =>
    obtain ⟨x, mid⟩ := pair
    rw [first] at ran
    exact ⟨x, mid, rfl, ran⟩

/-! ## Kernel updates that keep the selection -/

theorem copyFilePage_current {s u : KernelData} {id : AddressSpaceId} {page : Nat}
    (h : s.copyFilePage id page = some u) : u.current = s.current := by
  unfold KernelData.copyFilePage at h
  cases hs : s.space? id with
  | none => simp [hs] at h
  | some space =>
    cases hc : space.copyFilePage s.backing page with
    | none => simp [hs, hc] at h
    | some pair =>
      obtain ⟨copy, backing⟩ := pair
      simp only [hs, hc, Option.bind_eq_bind, Option.bind_some, Option.pure_def,
        Option.some.injEq] at h
      first | (subst h; rfl) | (rw [← h]; rfl) | (cases h; rfl)

theorem copyFilePages_current (s : KernelData) (id : AddressSpaceId) (address length : Nat) :
    (s.copyFilePages id address length).current = s.current := by
  have go (n page : Nat) (s : KernelData) :
      (KernelData.copyFilePages.go id s page n).current = s.current := by
    induction n generalizing s page with
    | zero => rfl
    | succ n ih =>
      simp only [KernelData.copyFilePages.go]
      split <;> try rfl
      split <;> try rfl
      split <;> try rfl
      cases got : s.copyFilePage id page with
      | none => exact ih _ _
      | some ch => exact (ih _ _).trans (copyFilePage_current got)
  unfold KernelData.copyFilePages
  split
  · rfl
  · exact go _ _ s

theorem copyToUser_current {k u : KernelData} {address : Nat} {bytes : List UInt8}
    (written : k.copyToUser address bytes = some u) : u.current = k.current := by
  unfold KernelData.copyToUser at written
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq] at written
  obtain ⟨task, _, _, _, _, _, rfl⟩ := written
  exact copyFilePages_current k task.space address bytes.length

theorem failedStore_current (k : KernelData) (address length : Nat) :
    (k.failedStore address length).current = k.current := by
  have fold (id : AddressSpaceId) (pages : List Nat) (s : KernelData) :
      (pages.foldl (fun s page => (s.copyFilePage id page).getD s) s).current = s.current := by
    induction pages generalizing s with
    | nil => rfl
    | cons page rest ih =>
      simp only [List.foldl_cons]
      rw [ih]
      cases got : s.copyFilePage id page with
      | none => rfl
      | some ch => exact copyFilePage_current got
  unfold KernelData.failedStore
  split
  · rfl
  · dsimp only
    split
    · rfl
    · split
      · rfl
      · exact fold _ _ _

/-! ## Combinators -/

namespace Keeps
variable {cur : Option Tid}

theorem ret {α : Type} (x : α) : Keeps cur (pure x : SysM α) := by
  rintro _ _ _ h ⟨⟩; exact h

theorem stop {α : Type} (err : Stop) : Keeps cur (throw err : SysM α) := by
  rintro _ _ _ _ ⟨⟩

theorem bind {α β : Type} {a : SysM α} {f : α → SysM β} (first : Keeps cur a)
    (rest : ∀ x, Keeps cur (f x)) : Keeps cur (a >>= f) := by
  intro ctx next v h ran
  obtain ⟨x, mid, left, right⟩ := run_bind_ok ran
  exact rest x (first h left) right

theorem branch {α : Type} (c : Prop) [Decidable c] (yes no : SysM α) (left : Keeps cur yes)
    (right : Keeps cur no) : Keeps cur (if c then yes else no) := by
  split <;> assumption

theorem getState : Keeps cur (get : SysM Context) := by
  rintro _ _ _ h ⟨⟩; exact h

/-- A step that reads the context, given the selection it reads. -/
theorem inspect {α : Type} {f : Context → SysM α}
    (rest : ∀ c, c.kernel.current = cur → Keeps cur (f c)) : Keeps cur (get >>= f) := by
  intro ctx next v h ran
  exact rest ctx h h (by simpa only [StateT.run_bind, StateT.run_get, pure_bind] using ran)

theorem answer : Keeps cur readAnswer := by
  rintro ⟨k, answers, events, failed, cpu⟩ _ _ h ran
  cases answers <;> cases ran; exact h

theorem put {k : KernelData} (same : k.current = cur) : Keeps cur (setKernel k) := by
  rintro _ _ _ _ ⟨⟩; exact same

/-- A store through user memory, as `if inRange then k.copyToUser … else none`. -/
theorem copy_current {c : Prop} {inst : Decidable c} {k u : KernelData} {address : Nat}
    {bytes : List UInt8} (stored : @ite _ c inst (k.copyToUser address bytes) none = some u)
    (same : k.current = cur) : u.current = cur := by
  split at stored
  · exact (copyToUser_current stored).trans same
  · cases stored

theorem update (f : KernelData → KernelData) (same : ∀ k, (f k).current = k.current) :
    Keeps cur (modifyKernel f) := by
  unfold modifyKernel
  exact inspect fun c h => put ((same c.kernel).trans h)

theorem modifyCtx (f : Context → Context) (same : ∀ c, (f c).kernel.current = c.kernel.current) :
    Keeps cur (modify f : SysM Unit) := by
  rintro _ _ _ h ⟨⟩; exact (same _).trans h

theorem discard {α : Type} {op : SysM α} (keeps : Keeps cur op) : Keeps cur (discard op) := by
  intro ctx last v h ran
  have mapped : ((fun _ => ()) <$> op).run ctx = .ok (v, last) := ran
  rw [StateT.run_map] at mapped
  cases inner : op.run ctx with
  | error stop => rw [inner] at mapped; cases mapped
  | ok pair =>
    obtain ⟨x, mid⟩ := pair
    rw [inner] at mapped
    cases mapped
    exact keeps h inner

theorem loop {α β : Type} (xs : List α) (z : β) (f : α → β → SysM (ForInStep β))
    (each : ∀ x a, Keeps cur (f x a)) : Keeps cur (forIn xs z f) := by
  induction xs generalizing z with
  | nil => exact ret z
  | cons x xs ih =>
    rw [List.forIn_cons]
    apply bind (each x z)
    rintro (_ | _) <;> first | exact ret _ | exact ih _

/-- A loop over pairs, with each element taken apart. -/
theorem loop_pair {α β γ : Type} (xs : List (α × β)) (z : γ) (f : α × β → γ → SysM (ForInStep γ))
    (each : ∀ a b acc, Keeps cur (f (a, b) acc)) : Keeps cur (forIn xs z f) :=
  loop xs z f (fun ⟨a, b⟩ acc => each a b acc)

end Keeps

namespace Yields

theorem bind {α β : Type} {post : β → Prop} {a : SysM α} {f : α → SysM β}
    (rest : ∀ x, Yields post (f x)) : Yields post (a >>= f) := by
  intro ctx next v ran
  obtain ⟨x, mid, _, right⟩ := run_bind_ok ran
  exact rest x right

theorem ret {α : Type} {post : α → Prop} {x : α} (holds : post x) :
    Yields post (pure x : SysM α) := by
  rintro _ _ _ ⟨⟩; exact holds

theorem stop {α : Type} {post : α → Prop} (err : Stop) : Yields post (throw err : SysM α) := by
  rintro _ _ _ ⟨⟩

theorem branch {α : Type} {post : α → Prop} (c : Prop) [Decidable c] (yes no : SysM α)
    (left : Yields post yes) (right : Yields post no) : Yields post (if c then yes else no) := by
  split <;> assumption

end Yields

/-- The outcomes other than a returned value. -/
abbrev NotReturned (out : Outcome) : Prop := ∀ v, out ≠ .returns v

set_option hygiene false in
/-- One structural step of a walk that keeps the selection. -/
local macro "cur_step" : tactic => `(tactic| (try dsimp only) <;> first
  | (with_reducible exact Keeps.getState)
  | (with_reducible exact Keeps.answer)
  | (with_reducible apply Keeps.ret)
  | (with_reducible apply Keeps.stop)
  | (with_reducible refine Keeps.inspect (fun _ _ => ?_))
  | (with_reducible apply Keeps.discard)
  | (with_reducible refine Keeps.bind ?_ (fun _ => ?_))
  | (with_reducible apply Keeps.branch)
  | (with_reducible refine Keeps.loop_pair _ _ _ (fun _ _ _ => ?_))
  | (with_reducible refine Keeps.loop _ _ _ (fun _ _ => ?_))
  | (rw [Std.Legacy.Range.forIn_eq_forIn_range'])
  | ((with_reducible apply Keeps.update); intro _; first | rfl | exact failedStore_current _ _ _)
  | ((with_reducible apply Keeps.modifyCtx); intro _; rfl)
  | ((with_reducible apply Keeps.put)
     first
       | assumption
       | exact (copyToUser_current (by assumption)).trans (by assumption)
       | exact Keeps.copy_current (by assumption) (by assumption))
  | split)

set_option hygiene false in
/-- One structural step of a walk that never returns a value. -/
local macro "exits_step" : tactic => `(tactic| (try dsimp only) <;> first
  | ((with_reducible apply Yields.ret); first | rfl | (intro _ bad; cases bad))
  | (with_reducible apply Yields.stop)
  | (with_reducible refine Yields.bind (fun _ => ?_))
  | split
  | (with_reducible apply Yields.branch)
  | contradiction)

/-! ## Reads and small steps -/

section Leaves
variable {cur : Option Tid}

theorem keeps_getCurrent : Keeps cur getCurrent := by unfold getCurrent; repeat' cur_step
theorem keeps_getCurrentTask : Keeps cur getCurrentTask := by unfold getCurrentTask; repeat' cur_step
theorem keeps_getAddressSpace : Keeps cur getAddressSpace := by
  unfold getAddressSpace; repeat' cur_step
theorem keeps_getProcess : Keeps cur getProcess := by unfold getProcess; repeat' cur_step
theorem keeps_getSyscallEntry : Keeps cur getSyscallEntry := by
  unfold getSyscallEntry; repeat' first | with_reducible exact keeps_getCurrentTask | cur_step
theorem keeps_succeeds (err : Errno) : Keeps cur (readSucceedsOr err) := by
  unfold readSucceedsOr; repeat' cur_step
theorem keeps_errors (errs : List Errno) : Keeps cur (readErrorAnswer? errs) := by
  unfold readErrorAnswer?; repeat' cur_step
theorem keeps_count : Keeps cur readCount := by unfold readCount; repeat' cur_step
theorem keeps_peek (n : Nat) : Keeps cur (peekAnswers n) := by unfold peekAnswers; repeat' cur_step
theorem keeps_require {α : Type} (r : Recorded α) (fact : MissingFact) :
    Keeps cur (r.require fact) := by
  unfold Recorded.require liftRequire; repeat' cur_step

theorem keeps_modifyCurrentTask (f : Task → Task) : Keeps cur (modifyCurrentTask f) := by
  unfold modifyCurrentTask
  repeat' first
    | with_reducible exact keeps_getCurrent
    | with_reducible exact keeps_getCurrentTask
    | cur_step

theorem keeps_block (wait : Wait) : Keeps cur (Syscalls.block wait) := by
  unfold Syscalls.block
  repeat' first
    | with_reducible exact keeps_getSyscallEntry
    | with_reducible apply keeps_modifyCurrentTask
    | cur_step

private theorem keeps_stackGrowth (task : Task) (access : AddressSpace.Access) (address length : Nat) :
    Keeps cur ((privconst% LinuxUser.Syscalls.Monad LinuxUser.Syscalls.checkStackGrowthFor)
      task access address length) := by
  unfold_priv LinuxUser.Syscalls.Monad LinuxUser.Syscalls.checkStackGrowthFor
  repeat' first | with_reducible apply keeps_succeeds | cur_step

theorem keeps_access (access : AddressSpace.Access) (address length : Nat) :
    Keeps cur (checkUserAccess access address length) := by
  unfold checkUserAccess checkUserAccessFor
  repeat' first | with_reducible apply keeps_stackGrowth | cur_step

/-! ## User memory -/

private theorem keeps_writeScalar (n : Nat) (address : BitVec 64) (value : BitVec (8 * n)) :
    Keeps cur ((privconst% LinuxUser.Syscalls.UserMemory LinuxUser.Syscalls.writeUserScalar)
      n address value) := by
  unfold_priv LinuxUser.Syscalls.UserMemory LinuxUser.Syscalls.writeUserScalar
  unfold failStore
  repeat' first
    | with_reducible apply keeps_access
    | with_reducible apply keeps_succeeds
    | cur_step

theorem keeps_write32 (address : BitVec 64) (value : BitVec 32) :
    Keeps cur (writeUser32 address value) := by
  unfold writeUser32; exact keeps_writeScalar _ _ _

theorem keeps_writeEnd (address : BitVec 64) (bytes : List UInt8) (count : Nat) (full : Bool) :
    Keeps cur (writeUserBytesEnd address bytes count full) := by
  unfold writeUserBytesEnd checkShortCopyFault
  repeat' first
    | with_reducible apply keeps_access
    | with_reducible exact keeps_getAddressSpace
    | cur_step

theorem keeps_writeCount (address : BitVec 64) (bytes : List UInt8) (count : Nat) (full : Bool) :
    Keeps cur (writeUserBytesWithCount address bytes count full) := by
  unfold writeUserBytesWithCount
  repeat' first | with_reducible apply keeps_writeEnd | cur_step

theorem keeps_writeBytes (address : BitVec 64) (bytes : List UInt8) (full : Bool) :
    Keeps cur (writeUserBytes address bytes full) := by
  unfold writeUserBytes
  repeat' first | with_reducible apply keeps_writeCount | cur_step

theorem keeps_scatter (buffers : List UserBuffer) (bytes : List UInt8) (count : Nat) :
    Keeps cur (Files.scatterWithCount buffers bytes count) := by
  unfold Files.scatterWithCount
  repeat' first | with_reducible apply keeps_writeEnd | cur_step

theorem keeps_readBuffers (buffers : List UserBuffer) (count : Nat) (fault : Option Nat) :
    Keeps cur (Files.readBuffers buffers count fault) := by
  unfold Files.readBuffers
  repeat' first
    | with_reducible apply keeps_access
    | with_reducible exact keeps_getAddressSpace
    | cur_step

/-! ## `SIGPIPE` -/

theorem fatal_exits (pid : ProcessId) (status : ExitStatus) :
    Yields (· = Outcome.exits) (Exit.fatal pid status) := by
  unfold Exit.fatal
  repeat' exits_step

private theorem keeps_discardInitStop (pid : ProcessId) (signal : Nat) :
    Keeps cur (SendSignal.discardInitStop pid signal) := by
  unfold SendSignal.discardInitStop; repeat' cur_step

private theorem keeps_signalAction (group : Process) (signal : Nat) :
    Keeps cur (SendSignal.action group signal) := by
  unfold SendSignal.action; repeat' cur_step

private theorem keeps_ignored (kernel : KernelData) (pid : ProcessId) (blocked : Bool)
    (action : Signal.Action) (signal : Nat) :
    Keeps cur (SendSignal.ignored kernel pid blocked action signal) := by
  unfold SendSignal.ignored
  repeat' first | with_reducible apply keeps_require | cur_step

private theorem keeps_queueEntry (sender : Task) (tgid : ProcessId) (target : Process)
    (receiver : UserId) (signal : Nat) (code : BitVec 32) :
    Keeps cur (SendSignal.queueEntry sender tgid target receiver signal code) := by
  unfold SendSignal.queueEntry SendSignal.QueueAllocation.read
  repeat' first | with_reducible apply keeps_succeeds | cur_step

theorem keeps_prepare (target : Tid) (receiver : Task) (signal : Nat) (code : BitVec 32) :
    Keeps cur (SendSignal.prepare target receiver signal code) := by
  unfold SendSignal.prepare
  repeat' first
    | with_reducible exact keeps_getCurrentTask
    | with_reducible exact keeps_getProcess
    | with_reducible apply keeps_discardInitStop
    | with_reducible apply keeps_signalAction
    | with_reducible apply keeps_ignored
    | with_reducible apply keeps_queueEntry
    | cur_step

theorem keeps_queue (target : Tid) (info : Signal.Info) : Keeps cur (SendSignal.queue target info) := by
  unfold SendSignal.queue; repeat' cur_step

/-- A sent signal either ends the caller's group, with `.exits`, or keeps the selection. -/
theorem send_current (target : Tid) (receiver : Task) (signal : Nat) (code : BitVec 32)
    {ctx next : Context} {out : Outcome} (h : ctx.kernel.current = cur)
    (ran : (Tkill.send target receiver signal code).run ctx = .ok (out, next)) :
    out = .exits ∨ next.kernel.current = cur := by
  unfold Tkill.send at ran
  obtain ⟨delivery, mid, prep, tail⟩ := run_bind_ok ran
  have kept := keeps_prepare target receiver signal code h prep
  cases delivery with
  | dropped result =>
    try dsimp only at tail
    cases tail
    exact .inr kept
  | queued info =>
    try dsimp only at tail
    obtain ⟨_, mid2, queued, fin⟩ := run_bind_ok tail
    cases fin
    exact .inr (keeps_queue target info kept queued)
  | fatal =>
    try dsimp only at tail
    obtain ⟨_, _, _, fin⟩ := run_bind_ok tail
    unfold SendSignal.killCaller at fin
    exact .inl (fatal_exits _ _ fin)

end Leaves

namespace Returns
variable {cur : Option Tid}

theorem of_keeps {op : SysM Outcome} (keeps : Keeps cur op) : Returns cur op :=
  fun h ran => keeps h ran

theorem ret (out : Outcome) : Returns cur (pure out : SysM Outcome) := of_keeps (Keeps.ret out)

theorem stop (err : Stop) : Returns cur (throw err : SysM Outcome) := of_keeps (Keeps.stop err)

theorem bind {α : Type} {a : SysM α} {f : α → SysM Outcome} (first : Keeps cur a)
    (rest : ∀ x, Returns cur (f x)) : Returns cur (a >>= f) := by
  intro ctx next v h ran
  obtain ⟨x, mid, left, right⟩ := run_bind_ok ran
  exact rest x (first h left) right

theorem branch (c : Prop) [Decidable c] (yes no : SysM Outcome) (left : Returns cur yes)
    (right : Returns cur no) : Returns cur (if c then yes else no) := by
  split <;> assumption

theorem inspect {f : Context → SysM Outcome}
    (rest : ∀ c, c.kernel.current = cur → Returns cur (f c)) : Returns cur (get >>= f) := by
  intro ctx next v h ran
  exact rest ctx h h (by simpa only [StateT.run_bind, StateT.run_get, pure_bind] using ran)

/-- `return ← op`. -/
theorem then_pure {op : SysM Outcome} (inner : Returns cur op) :
    Returns cur (op >>= fun out => pure out) := by
  intro ctx next v h ran
  obtain ⟨x, mid, left, right⟩ := run_bind_ok ran
  cases right
  exact inner h left

/-- A `SIGPIPE` step: the run goes on only when the signal did not end the group. -/
theorem signal {f : Outcome → SysM Outcome} (target : Tid) (receiver : Task) (sig : Nat)
    (code : BitVec 32) (rest : ∀ out, out ≠ .exits → Returns cur (f out))
    (exits : Yields NotReturned (f .exits)) :
    Returns cur (Tkill.send target receiver sig code >>= f) := by
  intro ctx next v h ran
  obtain ⟨out, mid, left, right⟩ := run_bind_ok ran
  by_cases ended : out = .exits
  · subst ended
    exact absurd rfl (exits right v)
  · rcases send_current target receiver sig code h left with bad | kept
    · exact absurd bad ended
    · exact rest out ended kept right

end Returns

set_option hygiene false in
/-- One structural step of a walk whose returning runs keep the selection. -/
local macro "ret_step" : tactic => `(tactic| (try dsimp only) <;> first
  | (with_reducible refine Returns.signal _ _ _ _ (fun _ _ => ?_) ?_)
  | (with_reducible refine Returns.then_pure ?_)
  | (with_reducible refine Returns.inspect (fun _ _ => ?_))
  | (with_reducible refine Returns.bind ?_ (fun _ => ?_))
  | (with_reducible apply Returns.branch)
  | (with_reducible apply Returns.ret)
  | (with_reducible apply Returns.stop)
  | split
  | (with_reducible apply Returns.of_keeps))

/-! ## Pipes -/

section Pipe
variable {cur : Option Tid}

private theorem keeps_getPipe (file : OpenFileId) :
    Keeps cur ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.getPipe) file) := by
  unfold_priv LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.getPipe
  repeat' cur_step

private theorem keeps_pipeOf (id : PipeId) :
    Keeps cur ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.pipeOf) id) := by
  unfold_priv LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.pipeOf
  repeat' cur_step

private theorem keeps_setPipe (id : PipeId) (pipe : LinuxUser.Pipe) :
    Keeps cur ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.setPipe) id pipe) := by
  unfold_priv LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.setPipe
  repeat' cur_step

private theorem keeps_notifyReaders (id : PipeId) :
    Keeps cur ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.notifyReaders) id) := by
  unfold_priv LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.notifyReaders
  repeat' cur_step

private theorem keeps_notifyWriters (id : PipeId) :
    Keeps cur ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.notifyWriters) id) := by
  unfold_priv LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.notifyWriters
  repeat' cur_step

private theorem keeps_notifyAfterWrite (id : PipeId) (first : Bool) :
    Keeps cur ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.notifyAfterWrite)
      id first) := by
  unfold_priv LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.notifyAfterWrite
  repeat' first
    | with_reducible apply keeps_notifyReaders
    | with_reducible apply keeps_notifyWriters
    | cur_step

private theorem keeps_ofCount (available count : Nat) :
    Keeps cur (Pipe.ReadChoice.ofCount available count) := by
  unfold Pipe.ReadChoice.ofCount; repeat' cur_step

private theorem keeps_writeChoice (chunks : Nat) : Keeps cur (Pipe.WriteChoice.read chunks) := by
  unfold Pipe.WriteChoice.read
  repeat' first | with_reducible apply keeps_peek | cur_step

set_option hygiene false in
local macro "pipe_walk" : tactic => `(tactic| repeat' first
  | (with_reducible refine Keeps.loop_pair _ _ _ (fun _ _ _ => ?_))
  | (with_reducible apply keeps_getPipe)
  | (with_reducible apply keeps_pipeOf)
  | (with_reducible apply keeps_setPipe)
  | (with_reducible apply keeps_notifyReaders)
  | (with_reducible apply keeps_notifyWriters)
  | (with_reducible apply keeps_notifyAfterWrite)
  | (with_reducible apply keeps_ofCount)
  | (with_reducible apply keeps_writeChoice)
  | (with_reducible exact keeps_count)
  | (with_reducible exact keeps_getCurrent)
  | (with_reducible exact keeps_getCurrentTask)
  | (with_reducible apply keeps_scatter)
  | (with_reducible apply keeps_readBuffers)
  | (with_reducible apply keeps_block)
  | ret_step
  | cur_step
  | exits_step)

private theorem keeps_readPass (file : OpenFileId) (opened : OpenFile) (id : PipeId)
    (buffers : List UserBuffer) (count : Nat) (first : Bool) :
    Keeps cur ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.readPass)
      file opened id buffers count first) := by
  unfold_priv LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.readPass
  pipe_walk

theorem keeps_resumeRead (file : OpenFileId) (buffers : List UserBuffer) (count : Nat) :
    Keeps cur (Pipe.resumeRead file buffers count) := by
  unfold Pipe.resumeRead
  repeat' first | with_reducible apply keeps_readPass | with_reducible apply keeps_getPipe | cur_step

theorem keeps_interruptRead (file : OpenFileId) : Keeps cur (Pipe.interruptRead file) := by
  unfold Pipe.interruptRead
  pipe_walk

theorem keeps_interruptWrite (file : OpenFileId) (written : Nat) :
    Keeps cur (Pipe.interruptWrite file written) := by
  unfold Pipe.interruptWrite
  pipe_walk

set_option maxHeartbeats 1400000 in
private theorem returns_writePass (file : OpenFileId) (opened : OpenFile) (id : PipeId)
    (buffers : List UserBuffer) (count written : Nat) (first : Bool) :
    Returns cur ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.writePass)
      file opened id buffers count written first) := by
  unfold_priv LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.writePass
  pipe_walk

theorem returns_resumeWrite (file : OpenFileId) (buffers : List UserBuffer) (count written : Nat) :
    Returns cur (Pipe.resumeWrite file buffers count written) := by
  unfold Pipe.resumeWrite
  refine Returns.bind (keeps_getPipe file) (fun pair => ?_)
  exact returns_writePass _ _ _ _ _ _ _

end Pipe

/-! ## `wait4` and sleeps -/

section Wait
variable {cur : Option Tid}

private theorem keeps_statusWord (core : Option Bool) (status : ExitStatus) :
    Keeps cur ((privconst% LinuxUser.Syscalls.Wait4 LinuxUser.Syscalls.Wait4.statusWord)
      core status) := by
  unfold_priv LinuxUser.Syscalls.Wait4 LinuxUser.Syscalls.Wait4.statusWord
  repeat' first | (unfold Wait4.DumpChoice.read) | cur_step

private theorem keeps_selectChild {α : Type} (pidOf : α → ProcessId) (first : α) (others : List α) :
    Keeps cur (selectChild pidOf first others) := by
  unfold selectChild; repeat' cur_step

private theorem keeps_usage : Keeps cur Wait4.UsageChoice.read := by
  unfold Wait4.UsageChoice.read; repeat' cur_step

theorem keeps_wait4 (target : WaitTarget) (address usage : BitVec 64) :
    Keeps cur (Wait4.resume target address usage) := by
  unfold Wait4.resume
  unfold_priv LinuxUser.Syscalls.Wait4 LinuxUser.Syscalls.Wait4.doWait
  repeat' first
    | with_reducible exact keeps_getCurrentTask
    | with_reducible apply keeps_selectChild
    | with_reducible exact keeps_usage
    | with_reducible apply keeps_statusWord
    | with_reducible apply keeps_write32
    | with_reducible apply keeps_writeBytes
    | with_reducible apply keeps_block
    | cur_step

theorem keeps_readTime (clock : Clock) : Keeps cur (Time.readTime clock) := by
  unfold Time.readTime setTime; repeat' cur_step

theorem keeps_sleepResume (sleep : Sleep) : Keeps cur (Time.Nanosleep.resume sleep) := by
  unfold Time.Nanosleep.resume Time.readExpiry Time.readAtOrAfter
  repeat' first | with_reducible apply keeps_readTime | cur_step

theorem keeps_sleepInterrupt (sleep : Sleep) : Keeps cur (Time.Nanosleep.interrupt sleep) := by
  unfold Time.Nanosleep.interrupt
  repeat' first
    | with_reducible apply keeps_readTime
    | with_reducible apply keeps_writeBytes
    | cur_step

end Wait

/-! ## AF_VSOCK -/

section Vsock
variable {cur : Option Tid}

theorem keeps_heldSocket (file : OpenFileId) : Keeps cur (Socket.heldSocket file) := by
  unfold Socket.heldSocket; repeat' cur_step

private theorem keeps_held (file : OpenFileId) :
    Keeps cur ((privconst% LinuxUser.Syscalls.Socket.Vsock LinuxUser.Syscalls.Socket.Vsock.held)
      file) := by
  unfold_priv LinuxUser.Syscalls.Socket.Vsock LinuxUser.Syscalls.Socket.Vsock.held
  repeat' first | with_reducible apply keeps_heldSocket | cur_step

private theorem keeps_setState (id : SocketId) (state : LinuxUser.Socket.VsockState) :
    Keeps cur ((privconst% LinuxUser.Syscalls.Socket.Vsock LinuxUser.Syscalls.Socket.Vsock.setState)
      id state) := by
  unfold_priv LinuxUser.Syscalls.Socket.Vsock LinuxUser.Syscalls.Socket.Vsock.setState
  repeat' cur_step

private theorem keeps_waitFor (transfer : SocketTransfer) (wait : VsockWait) :
    Keeps cur ((privconst% LinuxUser.Syscalls.Socket.Vsock LinuxUser.Syscalls.Socket.Vsock.waitFor)
      transfer wait) := by
  unfold_priv LinuxUser.Syscalls.Socket.Vsock LinuxUser.Syscalls.Socket.Vsock.waitFor
  repeat' first
    | with_reducible exact keeps_getCurrentTask
    | with_reducible apply keeps_block
    | cur_step

theorem keeps_gather (buffers : List UserBuffer) (count : Nat) :
    Keeps cur (Socket.Message.gather buffers count) := by
  unfold Socket.Message.gather
  repeat' first
    | with_reducible apply keeps_peek
    | with_reducible apply keeps_readBuffers
    | with_reducible apply keeps_succeeds
    | cur_step

theorem keeps_emit (socket : SocketId) (output : LinuxUser.Socket.NetworkOutput) :
    Keeps cur (Socket.Network.emit socket output) := by
  unfold Socket.Network.emit; repeat' cur_step

set_option hygiene false in
local macro "vsock_walk" : tactic => `(tactic| repeat' first
  | (with_reducible apply keeps_held)
  | (with_reducible apply keeps_setState)
  | (with_reducible apply keeps_waitFor)
  | (with_reducible apply keeps_gather)
  | (with_reducible apply keeps_emit)
  | (with_reducible apply keeps_errors)
  | (with_reducible exact keeps_count)
  | (with_reducible apply keeps_scatter)
  | (with_reducible exact keeps_getCurrent)
  | (with_reducible exact keeps_getCurrentTask)
  | (with_reducible apply keeps_block)
  | (with_reducible apply returns_brokenPipe)
  | (with_reducible apply returns_send)
  | (with_reducible apply keeps_receive)
  | ret_step
  | cur_step
  | exits_step)

theorem keeps_resumeConnect (file : OpenFileId) (interrupt : Bool) :
    Keeps cur (Socket.Vsock.resumeConnect file interrupt) := by
  unfold Socket.Vsock.resumeConnect
  vsock_walk

theorem returns_brokenPipe (completed : Nat) (flags : BitVec 32) :
    Returns cur (Socket.Stream.brokenPipe completed flags) := by
  unfold Socket.Stream.brokenPipe
  vsock_walk

theorem returns_send (transfer : SocketTransfer) : Returns cur (Socket.Vsock.send transfer) := by
  unfold Socket.Vsock.send
  vsock_walk

theorem keeps_receive (transfer : SocketTransfer) (resuming : Bool) :
    Keeps cur (Socket.Vsock.receive transfer resuming) := by
  unfold Socket.Vsock.receive
  vsock_walk

theorem returns_resumeTransfer (transfer : SocketTransfer) (sending interrupt : Bool) :
    Returns cur (Socket.Vsock.resumeTransfer transfer sending interrupt) := by
  unfold Socket.Vsock.resumeTransfer
  vsock_walk

end Vsock

/-! ## The bodies of a gate wait -/

/-- `body` is the interrupt, retry or signal body of the wait. -/
abbrev Chosen (tid : Tid) (task : Task) (entry : SyscallEntry) (wait : Wait) (body : SysM Outcome) :
    Prop :=
  (waitOperations tid task entry wait).interrupt = some body ∨
    (waitOperations tid task entry wait).resume = .asCurrent body ∨
    (waitOperations tid task entry wait).resume = .signalOnly body

set_option hygiene false in
local macro "bodies" : tactic => `(tactic|
  (rcases chosen with h | h | h <;> cases h
   all_goals first
     | (with_reducible exact Returns.of_keeps (keeps_interruptRead _))
     | (with_reducible exact Returns.of_keeps (keeps_resumeRead _ _ _))
     | (with_reducible exact Returns.of_keeps (keeps_interruptWrite _ _))
     | (with_reducible exact returns_resumeWrite _ _ _ _)
     | (with_reducible exact Returns.ret _)
     | (with_reducible exact Returns.of_keeps (keeps_wait4 _ _ _))
     | (with_reducible exact Returns.of_keeps (keeps_sleepResume _))
     | (with_reducible exact Returns.of_keeps (keeps_sleepInterrupt _))
     | (with_reducible exact Returns.of_keeps (keeps_resumeConnect _ _))
     | (with_reducible exact returns_resumeTransfer _ _ _)))

section Bodies
variable {tid : Tid} {task : Task} {entry : SyscallEntry} {body : SysM Outcome}

private theorem body_pipeRead {file buffer count}
    (chosen : Chosen tid task entry (.pipeRead file buffer count) body) (cur : Option Tid) :
    Returns cur body := by bodies
set_option maxHeartbeats 800000 in
private theorem body_pipeWrite {file buffer count written}
    (chosen : Chosen tid task entry (.pipeWrite file buffer count written) body) (cur : Option Tid) :
    Returns cur body := by bodies
private theorem body_pipeReadv {file buffers count}
    (chosen : Chosen tid task entry (.pipeReadv file buffers count) body) (cur : Option Tid) :
    Returns cur body := by bodies
set_option maxHeartbeats 800000 in
private theorem body_pipeWritev {file buffers count written}
    (chosen : Chosen tid task entry (.pipeWritev file buffers count written) body) (cur : Option Tid) :
    Returns cur body := by bodies
private theorem body_child {target status usage}
    (chosen : Chosen tid task entry (.child target status usage) body) (cur : Option Tid) :
    Returns cur body := by bodies
private theorem body_pause (chosen : Chosen tid task entry .pause body) (cur : Option Tid) :
    Returns cur body := by bodies
private theorem body_sleep {sleep} (chosen : Chosen tid task entry (.sleep sleep) body)
    (cur : Option Tid) : Returns cur body := by bodies
private theorem body_connect {file}
    (chosen : Chosen tid task entry (.socket (.vsock (.connect file))) body) (cur : Option Tid) :
    Returns cur body := by bodies
private theorem body_send {transfer}
    (chosen : Chosen tid task entry (.socket (.vsock (.send transfer))) body) (cur : Option Tid) :
    Returns cur body := by bodies
private theorem body_receive {transfer}
    (chosen : Chosen tid task entry (.socket (.vsock (.receive transfer))) body) (cur : Option Tid) :
    Returns cur body := by bodies

end Bodies

open ProvableZdr.Gate.Proof in
/-- Each interrupt or resume body of a wait the gate admits keeps the selection whenever it
returns a value. -/
theorem body_returns {tid : Tid} {task : Task} {entry : SyscallEntry} {wait : Wait}
    (gate : GateWait wait) {body : SysM Outcome}
    (chosen : (waitOperations tid task entry wait).interrupt = some body ∨
      (waitOperations tid task entry wait).resume = .asCurrent body ∨
      (waitOperations tid task entry wait).resume = .signalOnly body)
    (cur : Option Tid) : Returns cur body := by
  cases wait with
  | pipeRead => exact body_pipeRead chosen cur
  | pipeWrite => exact body_pipeWrite chosen cur
  | pipeReadv => exact body_pipeReadv chosen cur
  | pipeWritev => exact body_pipeWritev chosen cur
  | child => exact body_child chosen cur
  | pause => exact body_pause chosen cur
  | sleep => exact body_sleep chosen cur
  | socket wait =>
    cases wait with
    | vsock wait =>
      cases wait with
      | connect => exact body_connect chosen cur
      | send => exact body_send chosen cur
      | receive => exact body_receive chosen cur
  | _ => exact False.elim gate

open ProvableZdr.Gate.Proof in
/-- A run of such a body that returns a value ends with the selection it started with. -/
theorem returns_current {tid : Tid} {task : Task} {entry : SyscallEntry} {wait : Wait}
    (gate : GateWait wait) {body : SysM Outcome}
    (chosen : (waitOperations tid task entry wait).interrupt = some body ∨
      (waitOperations tid task entry wait).resume = .asCurrent body ∨
      (waitOperations tid task entry wait).resume = .signalOnly body)
    {ctx next : Context} {value : BitVec 64}
    (ran : body.run ctx = .ok (.returns value, next)) : next.kernel.current = ctx.kernel.current :=
  body_returns gate chosen ctx.kernel.current rfl ran

/-! ## The selected task stays live

`returns_live`: a returning run of such a body, started with the selected task not exiting, ends
with the selected task not exiting. The walk below mirrors the one above (`Lives` for `Keeps`,
`LivesR` for `Returns`) for `Alive cur`: `cur` is selected, and the selected task, if any, has no
exit work. The steps of these bodies that write task rows block the caller (`Syscalls.block`),
queue or discard pending signals (`SendSignal.queue`, `SendSignal.discardInitStop`) or retire an
exact-PID wait (`KernelData.reapProcess`); none gives a task exit work. The `SIGPIPE` step that
ends the caller's group ends with `.exits` (`send_live`). -/

section Live

/-- `cur` is selected, and the selected task, if any, is not exiting. -/
private def Alive (cur : Option Tid) (k : KernelData) : Prop :=
  k.current = cur ∧ ∀ t, k.currentTask? = some t → t.exitWork = none

private theorem copyFilePage_tasks {s u : KernelData} {id : AddressSpaceId} {page : Nat}
    (h : s.copyFilePage id page = some u) : u.tasks = s.tasks := by
  unfold KernelData.copyFilePage at h
  cases hs : s.space? id with
  | none => simp [hs] at h
  | some space =>
    cases hc : space.copyFilePage s.backing page with
    | none => simp [hs, hc] at h
    | some pair =>
      obtain ⟨copy, backing⟩ := pair
      simp only [hs, hc, Option.bind_eq_bind, Option.bind_some, Option.pure_def,
        Option.some.injEq] at h
      first | (subst h; rfl) | (rw [← h]; rfl) | (cases h; rfl)

private theorem copyFilePages_tasks (s : KernelData) (id : AddressSpaceId) (address length : Nat) :
    (s.copyFilePages id address length).tasks = s.tasks := by
  have go (n page : Nat) (s : KernelData) :
      (KernelData.copyFilePages.go id s page n).tasks = s.tasks := by
    induction n generalizing s page with
    | zero => rfl
    | succ n ih =>
      simp only [KernelData.copyFilePages.go]
      split <;> try rfl
      split <;> try rfl
      split <;> try rfl
      cases got : s.copyFilePage id page with
      | none => exact ih _ _
      | some ch => exact (ih _ _).trans (copyFilePage_tasks got)
  unfold KernelData.copyFilePages
  split
  · rfl
  · exact go _ _ s

private theorem copyToUser_tasks {k u : KernelData} {address : Nat} {bytes : List UInt8}
    (written : k.copyToUser address bytes = some u) : u.tasks = k.tasks := by
  unfold KernelData.copyToUser at written
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq] at written
  obtain ⟨task, _, _, _, _, _, rfl⟩ := written
  exact copyFilePages_tasks k task.space address bytes.length

private theorem failedStore_tasks (k : KernelData) (address length : Nat) :
    (k.failedStore address length).tasks = k.tasks := by
  have fold (id : AddressSpaceId) (pages : List Nat) (s : KernelData) :
      (pages.foldl (fun s page => (s.copyFilePage id page).getD s) s).tasks = s.tasks := by
    induction pages generalizing s with
    | nil => rfl
    | cons page rest ih =>
      simp only [List.foldl_cons]
      rw [ih]
      cases got : s.copyFilePage id page with
      | none => rfl
      | some ch => exact copyFilePage_tasks got
  unfold KernelData.failedStore
  split
  · rfl
  · dsimp only
    split
    · rfl
    · split
      · rfl
      · exact fold _ _ _

private theorem task?_set_cases {k : KernelData} {i q : Tid} {t t' : Task}
    (got : (k.setTask i t).task? q = some t') : t' = t ∨ k.task? q = some t' := by
  simp only [KernelData.task?, KernelData.setTask, Std.TreeMap.get?_eq_getElem?,
    Std.TreeMap.getElem?_insert, Std.compare_eq_iff_eq] at got ⊢
  split at got
  · exact .inl (Option.some.inj got).symm
  · exact .inr got

private theorem task?_modify_cases {k : KernelData} {i q : Tid} {f : Task → Task} {t' : Task}
    (got : (k.modifyTask i f).task? q = some t') : ∃ t, k.task? q = some t ∧ (t' = f t ∨ t' = t) := by
  simp only [KernelData.task?, KernelData.modifyTask, Std.TreeMap.get?_eq_getElem?,
    Std.TreeMap.getElem?_modify, Std.compare_eq_iff_eq] at got ⊢
  split at got
  · rename_i same
    rw [← same]
    cases was : k.tasks[i]? with
    | none => rw [was] at got; cases got
    | some t => rw [was] at got; cases got; exact ⟨t, rfl, .inl rfl⟩
  · exact ⟨t', got, .inr rfl⟩

private theorem task?_map_cases {k u : KernelData} {f : Tid → Task → Task} {q : Tid} {t' : Task}
    (tasks : u.tasks = k.tasks.map f) (got : u.task? q = some t') :
    ∃ t, k.task? q = some t ∧ t' = f q t := by
  simp only [KernelData.task?, tasks, Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_map] at got ⊢
  cases was : k.tasks[q]? with
  | none => rw [was] at got; cases got
  | some t => rw [was] at got; cases got; exact ⟨t, rfl, rfl⟩

namespace Alive
variable {cur : Option Tid}

/-- A kernel with `k`'s selection, each of whose rows is new and live or comes from `k`'s row by a
step that keeps a live task live. -/
private theorem frame {k u : KernelData} (h : Alive cur k) (same : u.current = k.current)
    (rows : ∀ i t', u.task? i = some t' → t'.exitWork = none ∨
      ∃ t, k.task? i = some t ∧ (t.exitWork = none → t'.exitWork = none)) :
    Alive cur u := by
  refine ⟨same.trans h.1, fun t' got => ?_⟩
  cases sel : k.current with
  | none =>
    have now : u.current = none := same.trans sel
    simp [KernelData.currentTask?, now] at got
  | some i =>
    have now : u.current = some i := same.trans sel
    have row : u.task? i = some t' := by
      simpa only [KernelData.currentTask?, now, Option.bind_some] using got
    rcases rows i t' row with live | ⟨t, was, keep⟩
    · exact live
    · apply keep
      apply h.2 t
      simp only [KernelData.currentTask?, sel, Option.bind_some]
      exact was

private theorem of_tasks {k u : KernelData} (h : Alive cur k) (same : u.current = k.current)
    (tasks : u.tasks = k.tasks) : Alive cur u :=
  Alive.frame h same fun _ t' got =>
    .inr ⟨t', by simpa only [KernelData.task?, tasks] using got, id⟩

private theorem copy {k u : KernelData} {address : Nat} {bytes : List UInt8}
    (written : k.copyToUser address bytes = some u) (h : Alive cur k) : Alive cur u :=
  Alive.of_tasks h (copyToUser_current written) (copyToUser_tasks written)

private theorem copy_ite {c : Prop} {inst : Decidable c} {k u : KernelData} {address : Nat}
    {bytes : List UInt8} (stored : @ite _ c inst (k.copyToUser address bytes) none = some u)
    (h : Alive cur k) : Alive cur u := by
  split at stored
  · exact copy stored h
  · cases stored

private theorem failedStore {k : KernelData} (h : Alive cur k) (address length : Nat) :
    Alive cur (k.failedStore address length) :=
  Alive.of_tasks h (failedStore_current _ _ _) (failedStore_tasks _ _ _)

private theorem setTask {k : KernelData} (h : Alive cur k) (i : Tid) {t : Task}
    (live : t.exitWork = none) : Alive cur (k.setTask i t) := by
  refine Alive.frame h rfl fun _ t' got => ?_
  rcases task?_set_cases got with same | was
  · left; rw [same]; exact live
  · exact .inr ⟨t', was, id⟩

private theorem modifyTask {k : KernelData} (h : Alive cur k) (i : Tid) {f : Task → Task}
    (keep : ∀ t, t.exitWork = none → (f t).exitWork = none) : Alive cur (k.modifyTask i f) := by
  refine Alive.frame h rfl fun _ t' got => ?_
  obtain ⟨t, was, changed | same⟩ := task?_modify_cases got
  · exact .inr ⟨t, was, fun live => by rw [changed]; exact keep t live⟩
  · exact .inr ⟨t, was, fun live => by rw [same]; exact live⟩

private theorem mapTasks {k u : KernelData} (h : Alive cur k) (f : Tid → Task → Task)
    (keep : ∀ i t, t.exitWork = none → (f i t).exitWork = none)
    (same : u.current = k.current) (tasks : u.tasks = k.tasks.map f) : Alive cur u := by
  refine Alive.frame h same fun i t' got => ?_
  obtain ⟨t, was, rfl⟩ := task?_map_cases tasks got
  exact .inr ⟨t, was, keep i t⟩

/-- `wait4`'s reap: blocked exact-PID waits on the reaped group become blocked `stalePid` waits. -/
private theorem reap {k : KernelData} (h : Alive cur k) (pid q : ProcessId) (g : Process → Process) :
    Alive cur ((k.reapProcess pid).modifyProcess q g) := by
  refine Alive.mapTasks h _ ?_ rfl rfl
  intro _ t live
  try dsimp only
  split <;> (try split) <;> first | rfl | exact live

/-- `SendSignal.discardInitStop`'s update: pending `SIGCONT`s leave the group's queues. -/
private theorem discard {k : KernelData} (h : Alive cur k) (pid : ProcessId) (g : Process → Process)
    (f : Tid → Task → Task) (keep : ∀ i t, t.exitWork = none → (f i t).exitWork = none) :
    Alive cur { k.modifyProcess pid g with tasks := (k.modifyProcess pid g).tasks.map f } :=
  Alive.mapTasks h f keep rfl rfl

end Alive

/-- Every successful run of `op` from an `Alive cur` kernel ends in an `Alive cur` kernel. -/
private def Lives (cur : Option Tid) {α : Type} (op : SysM α) : Prop :=
  ∀ {ctx next : Context} {v : α}, Alive cur ctx.kernel → op.run ctx = .ok (v, next) →
    Alive cur next.kernel

/-- Every run of `op` from an `Alive cur` kernel that returns a value ends in an `Alive cur`
kernel. -/
private def LivesR (cur : Option Tid) (op : SysM Outcome) : Prop :=
  ∀ {ctx next : Context} {v : BitVec 64}, Alive cur ctx.kernel →
    op.run ctx = .ok (.returns v, next) → Alive cur next.kernel

namespace Lives
variable {cur : Option Tid}

private theorem ret {α : Type} (x : α) : Lives cur (pure x : SysM α) := by
  rintro _ _ _ h ⟨⟩; exact h

private theorem stop {α : Type} (err : Stop) : Lives cur (throw err : SysM α) := by
  rintro _ _ _ _ ⟨⟩

private theorem bind {α β : Type} {a : SysM α} {f : α → SysM β} (first : Lives cur a)
    (rest : ∀ x, Lives cur (f x)) : Lives cur (a >>= f) := by
  intro ctx next v h ran
  obtain ⟨x, mid, left, right⟩ := run_bind_ok ran
  exact rest x (first h left) right

private theorem branch {α : Type} (c : Prop) [Decidable c] (yes no : SysM α) (left : Lives cur yes)
    (right : Lives cur no) : Lives cur (if c then yes else no) := by
  split <;> assumption

private theorem getState : Lives cur (get : SysM Context) := by
  rintro _ _ _ h ⟨⟩; exact h

private theorem inspect {α : Type} {f : Context → SysM α}
    (rest : ∀ c, Alive cur c.kernel → Lives cur (f c)) : Lives cur (get >>= f) := by
  intro ctx next v h ran
  exact rest ctx h h (by simpa only [StateT.run_bind, StateT.run_get, pure_bind] using ran)

private theorem answer : Lives cur readAnswer := by
  rintro ⟨k, answers, events, failed, cpu⟩ _ _ h ran
  cases answers <;> cases ran; exact h

private theorem put {k : KernelData} (h : Alive cur k) : Lives cur (setKernel k) := by
  rintro _ _ _ _ ⟨⟩; exact h

private theorem update (f : KernelData → KernelData) (same : ∀ k, Alive cur k → Alive cur (f k)) :
    Lives cur (modifyKernel f) := by
  unfold modifyKernel
  exact inspect fun c h => put (same c.kernel h)

private theorem modifyCtx (f : Context → Context) (same : ∀ c, Alive cur c.kernel → Alive cur (f c).kernel) :
    Lives cur (modify f : SysM Unit) := by
  rintro c _ _ h ⟨⟩
  exact same c h

private theorem discard {α : Type} {op : SysM α} (keeps : Lives cur op) : Lives cur (discard op) := by
  intro ctx last v h ran
  have mapped : ((fun _ => ()) <$> op).run ctx = .ok (v, last) := ran
  rw [StateT.run_map] at mapped
  cases inner : op.run ctx with
  | error stop => rw [inner] at mapped; cases mapped
  | ok pair =>
    obtain ⟨x, mid⟩ := pair
    rw [inner] at mapped
    cases mapped
    exact keeps h inner

private theorem loop {α β : Type} (xs : List α) (z : β) (f : α → β → SysM (ForInStep β))
    (each : ∀ x a, Lives cur (f x a)) : Lives cur (forIn xs z f) := by
  induction xs generalizing z with
  | nil => exact ret z
  | cons x xs ih =>
    rw [List.forIn_cons]
    apply bind (each x z)
    rintro (_ | _) <;> first | exact ret _ | exact ih _

private theorem loop_pair {α β γ : Type} (xs : List (α × β)) (z : γ) (f : α × β → γ → SysM (ForInStep γ))
    (each : ∀ a b acc, Lives cur (f (a, b) acc)) : Lives cur (forIn xs z f) :=
  loop xs z f (fun ⟨a, b⟩ acc => each a b acc)

end Lives

set_option hygiene false in
/-- One structural step of a walk that keeps the selected task live. -/
local macro "live_step" : tactic => `(tactic| (try dsimp only) <;> first
  | (with_reducible exact Lives.getState)
  | (with_reducible exact Lives.answer)
  | (with_reducible apply Lives.ret)
  | (with_reducible apply Lives.stop)
  | (with_reducible refine Lives.inspect (fun _ _ => ?_))
  | (with_reducible apply Lives.discard)
  | (with_reducible refine Lives.bind ?_ (fun _ => ?_))
  | (with_reducible apply Lives.branch)
  | (with_reducible refine Lives.loop_pair _ _ _ (fun _ _ _ => ?_))
  | (with_reducible refine Lives.loop _ _ _ (fun _ _ => ?_))
  | (rw [Std.Legacy.Range.forIn_eq_forIn_range'])
  | ((with_reducible apply Lives.update); intro _ h
     first
       | exact Alive.of_tasks h rfl rfl
       | exact Alive.failedStore h _ _
       | exact Alive.modifyTask h _ (fun _ live => by exact live)
       | exact h)
  | ((with_reducible apply Lives.modifyCtx); intro _ h; exact h)
  | ((with_reducible apply Lives.put)
     first
       | assumption
       | exact Alive.copy (by assumption) (by assumption)
       | exact Alive.copy_ite (by assumption) (by assumption)
       | exact Alive.reap (by assumption) _ _ _
       | exact Alive.discard (by assumption) _ _ _ (fun _ t live => by split <;> exact live))
  | split)

section Leaves
variable {cur : Option Tid}

private theorem lives_getCurrent : Lives cur getCurrent := by unfold getCurrent; repeat' live_step
private theorem lives_getCurrentTask : Lives cur getCurrentTask := by
  unfold getCurrentTask; repeat' live_step
private theorem lives_getAddressSpace : Lives cur getAddressSpace := by
  unfold getAddressSpace; repeat' live_step
private theorem lives_getProcess : Lives cur getProcess := by unfold getProcess; repeat' live_step
private theorem lives_getSyscallEntry : Lives cur getSyscallEntry := by
  unfold getSyscallEntry; repeat' first | with_reducible exact lives_getCurrentTask | live_step
private theorem lives_succeeds (err : Errno) : Lives cur (readSucceedsOr err) := by
  unfold readSucceedsOr; repeat' live_step
private theorem lives_errors (errs : List Errno) : Lives cur (readErrorAnswer? errs) := by
  unfold readErrorAnswer?; repeat' live_step
private theorem lives_count : Lives cur readCount := by unfold readCount; repeat' live_step
private theorem lives_peek (n : Nat) : Lives cur (peekAnswers n) := by
  unfold peekAnswers; repeat' live_step
private theorem lives_require {α : Type} (r : Recorded α) (fact : MissingFact) :
    Lives cur (r.require fact) := by
  unfold Recorded.require liftRequire; repeat' live_step

/-- A caller update that never gives exit work. -/
private theorem lives_modifyCurrentTask (f : Task → Task) (keep : ∀ t, (f t).exitWork = none) :
    Lives cur (modifyCurrentTask f) := by
  unfold modifyCurrentTask
  refine Lives.bind lives_getCurrent (fun tid => ?_)
  refine Lives.bind lives_getCurrentTask (fun task => ?_)
  apply Lives.update
  intro k h
  exact Alive.setTask h tid (keep task)

private theorem lives_block (wait : Wait) : Lives cur (Syscalls.block wait) := by
  unfold Syscalls.block
  repeat' first
    | with_reducible exact lives_getSyscallEntry
    | ((with_reducible apply lives_modifyCurrentTask); intro _; rfl)
    | live_step

private theorem lives_stackGrowth (task : Task) (access : AddressSpace.Access) (address length : Nat) :
    Lives cur ((privconst% LinuxUser.Syscalls.Monad LinuxUser.Syscalls.checkStackGrowthFor)
      task access address length) := by
  unfold_priv LinuxUser.Syscalls.Monad LinuxUser.Syscalls.checkStackGrowthFor
  repeat' first | with_reducible apply lives_succeeds | live_step

private theorem lives_access (access : AddressSpace.Access) (address length : Nat) :
    Lives cur (checkUserAccess access address length) := by
  unfold checkUserAccess checkUserAccessFor
  repeat' first | with_reducible apply lives_stackGrowth | live_step

private theorem lives_writeScalar (n : Nat) (address : BitVec 64) (value : BitVec (8 * n)) :
    Lives cur ((privconst% LinuxUser.Syscalls.UserMemory LinuxUser.Syscalls.writeUserScalar)
      n address value) := by
  unfold_priv LinuxUser.Syscalls.UserMemory LinuxUser.Syscalls.writeUserScalar
  unfold failStore
  repeat' first
    | with_reducible apply lives_access
    | with_reducible apply lives_succeeds
    | live_step

private theorem lives_write32 (address : BitVec 64) (value : BitVec 32) :
    Lives cur (writeUser32 address value) := by
  unfold writeUser32; exact lives_writeScalar _ _ _

private theorem lives_writeEnd (address : BitVec 64) (bytes : List UInt8) (count : Nat) (full : Bool) :
    Lives cur (writeUserBytesEnd address bytes count full) := by
  unfold writeUserBytesEnd checkShortCopyFault
  repeat' first
    | with_reducible apply lives_access
    | with_reducible exact lives_getAddressSpace
    | live_step

private theorem lives_writeCount (address : BitVec 64) (bytes : List UInt8) (count : Nat) (full : Bool) :
    Lives cur (writeUserBytesWithCount address bytes count full) := by
  unfold writeUserBytesWithCount
  repeat' first | with_reducible apply lives_writeEnd | live_step

private theorem lives_writeBytes (address : BitVec 64) (bytes : List UInt8) (full : Bool) :
    Lives cur (writeUserBytes address bytes full) := by
  unfold writeUserBytes
  repeat' first | with_reducible apply lives_writeCount | live_step

private theorem lives_scatter (buffers : List UserBuffer) (bytes : List UInt8) (count : Nat) :
    Lives cur (Files.scatterWithCount buffers bytes count) := by
  unfold Files.scatterWithCount
  repeat' first | with_reducible apply lives_writeEnd | live_step

private theorem lives_readBuffers (buffers : List UserBuffer) (count : Nat) (fault : Option Nat) :
    Lives cur (Files.readBuffers buffers count fault) := by
  unfold Files.readBuffers
  repeat' first
    | with_reducible apply lives_access
    | with_reducible exact lives_getAddressSpace
    | live_step

private theorem lives_discardInitStop (pid : ProcessId) (signal : Nat) :
    Lives cur (SendSignal.discardInitStop pid signal) := by
  unfold SendSignal.discardInitStop; repeat' live_step

private theorem lives_signalAction (group : Process) (signal : Nat) :
    Lives cur (SendSignal.action group signal) := by
  unfold SendSignal.action; repeat' live_step

private theorem lives_ignored (kernel : KernelData) (pid : ProcessId) (blocked : Bool)
    (action : Signal.Action) (signal : Nat) :
    Lives cur (SendSignal.ignored kernel pid blocked action signal) := by
  unfold SendSignal.ignored
  repeat' first | with_reducible apply lives_require | live_step

private theorem lives_queueEntry (sender : Task) (tgid : ProcessId) (target : Process)
    (receiver : UserId) (signal : Nat) (code : BitVec 32) :
    Lives cur (SendSignal.queueEntry sender tgid target receiver signal code) := by
  unfold SendSignal.queueEntry SendSignal.QueueAllocation.read
  repeat' first | with_reducible apply lives_succeeds | live_step

private theorem lives_prepare (target : Tid) (receiver : Task) (signal : Nat) (code : BitVec 32) :
    Lives cur (SendSignal.prepare target receiver signal code) := by
  unfold SendSignal.prepare
  repeat' first
    | with_reducible exact lives_getCurrentTask
    | with_reducible exact lives_getProcess
    | with_reducible apply lives_discardInitStop
    | with_reducible apply lives_signalAction
    | with_reducible apply lives_ignored
    | with_reducible apply lives_queueEntry
    | live_step

private theorem lives_queue (target : Tid) (info : Signal.Info) :
    Lives cur (SendSignal.queue target info) := by
  unfold SendSignal.queue; repeat' live_step

/-- A sent signal either ends the caller's group, with `.exits`, or keeps the selected task
live. -/
private theorem send_live (target : Tid) (receiver : Task) (signal : Nat) (code : BitVec 32)
    {ctx next : Context} {out : Outcome} (h : Alive cur ctx.kernel)
    (ran : (Tkill.send target receiver signal code).run ctx = .ok (out, next)) :
    out = .exits ∨ Alive cur next.kernel := by
  unfold Tkill.send at ran
  obtain ⟨delivery, mid, prep, tail⟩ := run_bind_ok ran
  have kept := lives_prepare target receiver signal code h prep
  cases delivery with
  | dropped result =>
    try dsimp only at tail
    cases tail
    exact .inr kept
  | queued info =>
    try dsimp only at tail
    obtain ⟨_, mid2, queued, fin⟩ := run_bind_ok tail
    cases fin
    exact .inr (lives_queue target info kept queued)
  | fatal =>
    try dsimp only at tail
    obtain ⟨_, _, _, fin⟩ := run_bind_ok tail
    unfold SendSignal.killCaller at fin
    exact .inl (fatal_exits _ _ fin)

end Leaves

namespace LivesR
variable {cur : Option Tid}

private theorem of_lives {op : SysM Outcome} (keeps : Lives cur op) : LivesR cur op :=
  fun h ran => keeps h ran

private theorem ret (out : Outcome) : LivesR cur (pure out : SysM Outcome) := of_lives (Lives.ret out)

private theorem stop (err : Stop) : LivesR cur (throw err : SysM Outcome) := of_lives (Lives.stop err)

private theorem bind {α : Type} {a : SysM α} {f : α → SysM Outcome} (first : Lives cur a)
    (rest : ∀ x, LivesR cur (f x)) : LivesR cur (a >>= f) := by
  intro ctx next v h ran
  obtain ⟨x, mid, left, right⟩ := run_bind_ok ran
  exact rest x (first h left) right

private theorem branch (c : Prop) [Decidable c] (yes no : SysM Outcome) (left : LivesR cur yes)
    (right : LivesR cur no) : LivesR cur (if c then yes else no) := by
  split <;> assumption

private theorem inspect {f : Context → SysM Outcome}
    (rest : ∀ c, Alive cur c.kernel → LivesR cur (f c)) : LivesR cur (get >>= f) := by
  intro ctx next v h ran
  exact rest ctx h h (by simpa only [StateT.run_bind, StateT.run_get, pure_bind] using ran)

private theorem then_pure {op : SysM Outcome} (inner : LivesR cur op) :
    LivesR cur (op >>= fun out => pure out) := by
  intro ctx next v h ran
  obtain ⟨x, mid, left, right⟩ := run_bind_ok ran
  cases right
  exact inner h left

private theorem signal {f : Outcome → SysM Outcome} (target : Tid) (receiver : Task) (sig : Nat)
    (code : BitVec 32) (rest : ∀ out, out ≠ .exits → LivesR cur (f out))
    (exits : Yields NotReturned (f .exits)) :
    LivesR cur (Tkill.send target receiver sig code >>= f) := by
  intro ctx next v h ran
  obtain ⟨out, mid, left, right⟩ := run_bind_ok ran
  by_cases ended : out = .exits
  · subst ended
    exact absurd rfl (exits right v)
  · rcases send_live target receiver sig code h left with bad | kept
    · exact absurd bad ended
    · exact rest out ended kept right

end LivesR

set_option hygiene false in
/-- One structural step of a walk whose returning runs keep the selected task live. -/
local macro "liveR_step" : tactic => `(tactic| (try dsimp only) <;> first
  | (with_reducible refine LivesR.signal _ _ _ _ (fun _ _ => ?_) ?_)
  | (with_reducible refine LivesR.then_pure ?_)
  | (with_reducible refine LivesR.inspect (fun _ _ => ?_))
  | (with_reducible refine LivesR.bind ?_ (fun _ => ?_))
  | (with_reducible apply LivesR.branch)
  | (with_reducible apply LivesR.ret)
  | (with_reducible apply LivesR.stop)
  | split
  | (with_reducible apply LivesR.of_lives))

section Pipe
variable {cur : Option Tid}

private theorem lives_getPipe (file : OpenFileId) :
    Lives cur ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.getPipe) file) := by
  unfold_priv LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.getPipe
  repeat' live_step

private theorem lives_pipeOf (id : PipeId) :
    Lives cur ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.pipeOf) id) := by
  unfold_priv LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.pipeOf
  repeat' live_step

private theorem lives_setPipe (id : PipeId) (pipe : LinuxUser.Pipe) :
    Lives cur ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.setPipe) id pipe) := by
  unfold_priv LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.setPipe
  repeat' live_step

private theorem lives_notifyReaders (id : PipeId) :
    Lives cur ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.notifyReaders) id) := by
  unfold_priv LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.notifyReaders
  repeat' live_step

private theorem lives_notifyWriters (id : PipeId) :
    Lives cur ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.notifyWriters) id) := by
  unfold_priv LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.notifyWriters
  repeat' live_step

private theorem lives_notifyAfterWrite (id : PipeId) (first : Bool) :
    Lives cur ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.notifyAfterWrite)
      id first) := by
  unfold_priv LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.notifyAfterWrite
  repeat' first
    | with_reducible apply lives_notifyReaders
    | with_reducible apply lives_notifyWriters
    | live_step

private theorem lives_ofCount (available count : Nat) :
    Lives cur (Pipe.ReadChoice.ofCount available count) := by
  unfold Pipe.ReadChoice.ofCount; repeat' live_step

private theorem lives_writeChoice (chunks : Nat) : Lives cur (Pipe.WriteChoice.read chunks) := by
  unfold Pipe.WriteChoice.read
  repeat' first | with_reducible apply lives_peek | live_step

set_option hygiene false in
local macro "live_pipe_walk" : tactic => `(tactic| repeat' first
  | (with_reducible refine Lives.loop_pair _ _ _ (fun _ _ _ => ?_))
  | (with_reducible apply lives_getPipe)
  | (with_reducible apply lives_pipeOf)
  | (with_reducible apply lives_setPipe)
  | (with_reducible apply lives_notifyReaders)
  | (with_reducible apply lives_notifyWriters)
  | (with_reducible apply lives_notifyAfterWrite)
  | (with_reducible apply lives_ofCount)
  | (with_reducible apply lives_writeChoice)
  | (with_reducible exact lives_count)
  | (with_reducible exact lives_getCurrent)
  | (with_reducible exact lives_getCurrentTask)
  | (with_reducible apply lives_scatter)
  | (with_reducible apply lives_readBuffers)
  | (with_reducible apply lives_block)
  | liveR_step
  | live_step
  | exits_step)

private theorem lives_readPass (file : OpenFileId) (opened : OpenFile) (id : PipeId)
    (buffers : List UserBuffer) (count : Nat) (first : Bool) :
    Lives cur ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.readPass)
      file opened id buffers count first) := by
  unfold_priv LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.readPass
  live_pipe_walk

private theorem lives_resumeRead (file : OpenFileId) (buffers : List UserBuffer) (count : Nat) :
    Lives cur (Pipe.resumeRead file buffers count) := by
  unfold Pipe.resumeRead
  repeat' first | with_reducible apply lives_readPass | with_reducible apply lives_getPipe | live_step

private theorem lives_interruptRead (file : OpenFileId) : Lives cur (Pipe.interruptRead file) := by
  unfold Pipe.interruptRead
  live_pipe_walk

private theorem lives_interruptWrite (file : OpenFileId) (written : Nat) :
    Lives cur (Pipe.interruptWrite file written) := by
  unfold Pipe.interruptWrite
  live_pipe_walk

set_option maxHeartbeats 1400000 in
private theorem livesR_writePass (file : OpenFileId) (opened : OpenFile) (id : PipeId)
    (buffers : List UserBuffer) (count written : Nat) (first : Bool) :
    LivesR cur ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.writePass)
      file opened id buffers count written first) := by
  unfold_priv LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.writePass
  live_pipe_walk

private theorem livesR_resumeWrite (file : OpenFileId) (buffers : List UserBuffer) (count written : Nat) :
    LivesR cur (Pipe.resumeWrite file buffers count written) := by
  unfold Pipe.resumeWrite
  refine LivesR.bind (lives_getPipe file) (fun pair => ?_)
  exact livesR_writePass _ _ _ _ _ _ _

end Pipe

section Wait
variable {cur : Option Tid}

private theorem lives_statusWord (core : Option Bool) (status : ExitStatus) :
    Lives cur ((privconst% LinuxUser.Syscalls.Wait4 LinuxUser.Syscalls.Wait4.statusWord)
      core status) := by
  unfold_priv LinuxUser.Syscalls.Wait4 LinuxUser.Syscalls.Wait4.statusWord
  repeat' first | (unfold Wait4.DumpChoice.read) | live_step

private theorem lives_selectChild {α : Type} (pidOf : α → ProcessId) (first : α) (others : List α) :
    Lives cur (selectChild pidOf first others) := by
  unfold selectChild; repeat' live_step

private theorem lives_usage : Lives cur Wait4.UsageChoice.read := by
  unfold Wait4.UsageChoice.read; repeat' live_step

private theorem lives_wait4 (target : WaitTarget) (address usage : BitVec 64) :
    Lives cur (Wait4.resume target address usage) := by
  unfold Wait4.resume
  unfold_priv LinuxUser.Syscalls.Wait4 LinuxUser.Syscalls.Wait4.doWait
  repeat' first
    | with_reducible exact lives_getCurrentTask
    | with_reducible apply lives_selectChild
    | with_reducible exact lives_usage
    | with_reducible apply lives_statusWord
    | with_reducible apply lives_write32
    | with_reducible apply lives_writeBytes
    | with_reducible apply lives_block
    | live_step

private theorem lives_readTime (clock : Clock) : Lives cur (Time.readTime clock) := by
  unfold Time.readTime setTime; repeat' live_step

private theorem lives_sleepResume (sleep : Sleep) : Lives cur (Time.Nanosleep.resume sleep) := by
  unfold Time.Nanosleep.resume Time.readExpiry Time.readAtOrAfter
  repeat' first | with_reducible apply lives_readTime | live_step

private theorem lives_sleepInterrupt (sleep : Sleep) : Lives cur (Time.Nanosleep.interrupt sleep) := by
  unfold Time.Nanosleep.interrupt
  repeat' first
    | with_reducible apply lives_readTime
    | with_reducible apply lives_writeBytes
    | live_step

end Wait

section Vsock
variable {cur : Option Tid}

private theorem lives_heldSocket (file : OpenFileId) : Lives cur (Socket.heldSocket file) := by
  unfold Socket.heldSocket; repeat' live_step

private theorem lives_held (file : OpenFileId) :
    Lives cur ((privconst% LinuxUser.Syscalls.Socket.Vsock LinuxUser.Syscalls.Socket.Vsock.held)
      file) := by
  unfold_priv LinuxUser.Syscalls.Socket.Vsock LinuxUser.Syscalls.Socket.Vsock.held
  repeat' first | with_reducible apply lives_heldSocket | live_step

private theorem lives_setState (id : SocketId) (state : LinuxUser.Socket.VsockState) :
    Lives cur ((privconst% LinuxUser.Syscalls.Socket.Vsock LinuxUser.Syscalls.Socket.Vsock.setState)
      id state) := by
  unfold_priv LinuxUser.Syscalls.Socket.Vsock LinuxUser.Syscalls.Socket.Vsock.setState
  repeat' live_step

private theorem lives_waitFor (transfer : SocketTransfer) (wait : VsockWait) :
    Lives cur ((privconst% LinuxUser.Syscalls.Socket.Vsock LinuxUser.Syscalls.Socket.Vsock.waitFor)
      transfer wait) := by
  unfold_priv LinuxUser.Syscalls.Socket.Vsock LinuxUser.Syscalls.Socket.Vsock.waitFor
  repeat' first
    | with_reducible exact lives_getCurrentTask
    | with_reducible apply lives_block
    | live_step

private theorem lives_gather (buffers : List UserBuffer) (count : Nat) :
    Lives cur (Socket.Message.gather buffers count) := by
  unfold Socket.Message.gather
  repeat' first
    | with_reducible apply lives_peek
    | with_reducible apply lives_readBuffers
    | with_reducible apply lives_succeeds
    | live_step

private theorem lives_emit (socket : SocketId) (output : LinuxUser.Socket.NetworkOutput) :
    Lives cur (Socket.Network.emit socket output) := by
  unfold Socket.Network.emit; repeat' live_step

set_option hygiene false in
local macro "live_vsock_walk" : tactic => `(tactic| repeat' first
  | (with_reducible apply lives_held)
  | (with_reducible apply lives_setState)
  | (with_reducible apply lives_waitFor)
  | (with_reducible apply lives_gather)
  | (with_reducible apply lives_emit)
  | (with_reducible apply lives_errors)
  | (with_reducible exact lives_count)
  | (with_reducible apply lives_scatter)
  | (with_reducible exact lives_getCurrent)
  | (with_reducible exact lives_getCurrentTask)
  | (with_reducible apply lives_block)
  | (with_reducible apply livesR_brokenPipe)
  | (with_reducible apply livesR_send)
  | (with_reducible apply lives_receive)
  | liveR_step
  | live_step
  | exits_step)

private theorem lives_resumeConnect (file : OpenFileId) (interrupt : Bool) :
    Lives cur (Socket.Vsock.resumeConnect file interrupt) := by
  unfold Socket.Vsock.resumeConnect
  live_vsock_walk

private theorem livesR_brokenPipe (completed : Nat) (flags : BitVec 32) :
    LivesR cur (Socket.Stream.brokenPipe completed flags) := by
  unfold Socket.Stream.brokenPipe
  live_vsock_walk

private theorem livesR_send (transfer : SocketTransfer) : LivesR cur (Socket.Vsock.send transfer) := by
  unfold Socket.Vsock.send
  live_vsock_walk

private theorem lives_receive (transfer : SocketTransfer) (resuming : Bool) :
    Lives cur (Socket.Vsock.receive transfer resuming) := by
  unfold Socket.Vsock.receive
  live_vsock_walk

private theorem livesR_resumeTransfer (transfer : SocketTransfer) (sending interrupt : Bool) :
    LivesR cur (Socket.Vsock.resumeTransfer transfer sending interrupt) := by
  unfold Socket.Vsock.resumeTransfer
  live_vsock_walk

end Vsock

set_option hygiene false in
local macro "live_bodies" : tactic => `(tactic|
  (rcases chosen with h | h | h <;> cases h
   all_goals first
     | (with_reducible exact LivesR.of_lives (lives_interruptRead _))
     | (with_reducible exact LivesR.of_lives (lives_resumeRead _ _ _))
     | (with_reducible exact LivesR.of_lives (lives_interruptWrite _ _))
     | (with_reducible exact livesR_resumeWrite _ _ _ _)
     | (with_reducible exact LivesR.ret _)
     | (with_reducible exact LivesR.of_lives (lives_wait4 _ _ _))
     | (with_reducible exact LivesR.of_lives (lives_sleepResume _))
     | (with_reducible exact LivesR.of_lives (lives_sleepInterrupt _))
     | (with_reducible exact LivesR.of_lives (lives_resumeConnect _ _))
     | (with_reducible exact livesR_resumeTransfer _ _ _)))

section LiveBodies
variable {tid : Tid} {task : Task} {entry : SyscallEntry} {body : SysM Outcome}

private theorem live_pipeRead {file buffer count}
    (chosen : Chosen tid task entry (.pipeRead file buffer count) body) (cur : Option Tid) :
    LivesR cur body := by live_bodies
set_option maxHeartbeats 800000 in
private theorem live_pipeWrite {file buffer count written}
    (chosen : Chosen tid task entry (.pipeWrite file buffer count written) body) (cur : Option Tid) :
    LivesR cur body := by live_bodies
private theorem live_pipeReadv {file buffers count}
    (chosen : Chosen tid task entry (.pipeReadv file buffers count) body) (cur : Option Tid) :
    LivesR cur body := by live_bodies
set_option maxHeartbeats 800000 in
private theorem live_pipeWritev {file buffers count written}
    (chosen : Chosen tid task entry (.pipeWritev file buffers count written) body) (cur : Option Tid) :
    LivesR cur body := by live_bodies
private theorem live_child {target status usage}
    (chosen : Chosen tid task entry (.child target status usage) body) (cur : Option Tid) :
    LivesR cur body := by live_bodies
private theorem live_pause (chosen : Chosen tid task entry .pause body) (cur : Option Tid) :
    LivesR cur body := by live_bodies
private theorem live_sleep {sleep} (chosen : Chosen tid task entry (.sleep sleep) body)
    (cur : Option Tid) : LivesR cur body := by live_bodies
private theorem live_connect {file}
    (chosen : Chosen tid task entry (.socket (.vsock (.connect file))) body) (cur : Option Tid) :
    LivesR cur body := by live_bodies
private theorem live_send {transfer}
    (chosen : Chosen tid task entry (.socket (.vsock (.send transfer))) body) (cur : Option Tid) :
    LivesR cur body := by live_bodies
private theorem live_receive {transfer}
    (chosen : Chosen tid task entry (.socket (.vsock (.receive transfer))) body) (cur : Option Tid) :
    LivesR cur body := by live_bodies

end LiveBodies

open ProvableZdr.Gate.Proof in
private theorem body_live {tid : Tid} {task : Task} {entry : SyscallEntry} {wait : Wait}
    (gate : GateWait wait) {body : SysM Outcome}
    (chosen : (waitOperations tid task entry wait).interrupt = some body ∨
      (waitOperations tid task entry wait).resume = .asCurrent body ∨
      (waitOperations tid task entry wait).resume = .signalOnly body)
    (cur : Option Tid) : LivesR cur body := by
  cases wait with
  | pipeRead => exact live_pipeRead chosen cur
  | pipeWrite => exact live_pipeWrite chosen cur
  | pipeReadv => exact live_pipeReadv chosen cur
  | pipeWritev => exact live_pipeWritev chosen cur
  | child => exact live_child chosen cur
  | pause => exact live_pause chosen cur
  | sleep => exact live_sleep chosen cur
  | socket wait =>
    cases wait with
    | vsock wait =>
      cases wait with
      | connect => exact live_connect chosen cur
      | send => exact live_send chosen cur
      | receive => exact live_receive chosen cur
  | _ => exact False.elim gate

end Live

open ProvableZdr.Gate.Proof in
/-- A run of such a body that returns a value, started with the selected task (if any) not
exiting, ends with the selected task (if any) not exiting. The only step of these bodies that
can give the caller exit work is the `SIGPIPE` that ends its group, and that run ends with
`.exits`. -/
theorem returns_live {tid : Tid} {task : Task} {entry : SyscallEntry} {wait : Wait}
    (gate : GateWait wait) {body : SysM Outcome}
    (chosen : (waitOperations tid task entry wait).interrupt = some body ∨
      (waitOperations tid task entry wait).resume = .asCurrent body ∨
      (waitOperations tid task entry wait).resume = .signalOnly body)
    {ctx next : Context} {value : BitVec 64}
    (live : ∀ t, ctx.kernel.currentTask? = some t → t.exitWork = none)
    (ran : body.run ctx = .ok (.returns value, next)) :
    ∀ t, next.kernel.currentTask? = some t → t.exitWork = none :=
  (body_live gate chosen ctx.kernel.current ⟨rfl, live⟩ ran).2

end ProvableZdr.Gate.LinuxLemmas.ResumeCurrent
