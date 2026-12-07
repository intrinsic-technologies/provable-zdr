import ProvableZdr.Gate.Proof.Machine.Quiet.Handlers.PipeLib
import ProvableZdr.Gate.Proof.Machine.Quiet.Handlers.PipeExit
import ProvableZdr.Gate.Proof.Machine.Quiet.Handlers.TtyWalk
import ProvableZdr.Gate.Contracts.Reply.PipeWrite
import ProvableZdr.Gate.Proof.Machine.ChildTransfers

/-! # A pipe write pass

`Pipe.writePass` on pipe `id` changes no other pipe's bytes (`PipeKeptBut id`), and a one-byte
pass that adds a byte to `id` returns the bytes written before it plus one, leaving the current
task and the task table as they were. -/

namespace ProvableZdr.Gate.Proof.Quiet.Handlers
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls
open ProvableZdr.Gate.Proof.Quiet.Handlers.Walk

set_option quotPrecheck false
local notation "WritePass" => privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.writePass
local notation "PipeOf" => privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.pipeOf
local notation "SetPipe" => privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.setPipe
local notation "NotifyAfterWrite" =>
  privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.notifyAfterWrite

/-- No pipe other than `id` gains a byte value. -/
def PipeKeptBut (id : PipeId) (k u : KernelData) : Prop :=
  ∀ id', id' ≠ id → ∀ b, b ∈ pbytes u id' → b ∈ pbytes k id'

theorem PipeKeptBut.refl (id : PipeId) (k : KernelData) : PipeKeptBut id k k := fun _ _ _ h => h

theorem PipeKeptBut.trans {id : PipeId} {a b c : KernelData} (ab : PipeKeptBut id a b)
    (bc : PipeKeptBut id b c) : PipeKeptBut id a c :=
  fun i ne x h => ab i ne x (bc i ne x h)

theorem PipeKeptBut.of_kept {id : PipeId} {k u : KernelData} (h : PipeKept k u) : PipeKeptBut id k u :=
  fun i _ x m => h i x m

instance (id : PipeId) : Pre (PipeKeptBut id) := ⟨PipeKeptBut.refl id, fun ab bc => ab.trans bc⟩

theorem pbytes_insert_ne (k : KernelData) {id j : PipeId} (p : Pipe) (ne : j ≠ id) :
    pbytes {k with pipes := k.pipes.insert id p} j = pbytes k j := by
  have hne : compare id j ≠ .eq := fun hc => ne (Nat.compare_eq_eq.mp hc).symm
  simp only [pbytes, KernelData.pipe?, Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_insert, hne,
    ite_false]

theorem pbytes_insert_eq (k : KernelData) (id : PipeId) (p : Pipe) :
    pbytes {k with pipes := k.pipes.insert id p} id = p.buffers.flatMap (·.bytes) := by
  simp only [pbytes, KernelData.pipe?, Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_insert,
    Nat.compare_eq_eq.mpr rfl, ite_true, Option.map_some, Option.getD_some]

theorem PipeKeptBut.insert (id : PipeId) (k : KernelData) (p : Pipe) :
    PipeKeptBut id k {k with pipes := k.pipes.insert id p} := by
  intro j ne b mem
  rwa [pbytes_insert_ne k p ne] at mem

macro_rules | `(tactic| hwalk_leaf) => `(tactic| ((with_reducible show PipeKeptBut _ _ _); first
  | with_reducible exact PipeKeptBut.refl _ _
  | with_reducible exact PipeKeptBut.insert _ _ _
  | (refine PipeKeptBut.of_kept ?_; pipe_leaf; done)))

/-! ## Reads -/

open ProvableZdr.Gate.Proof.Walk in
theorem reads_forIn {α β : Type} (xs : List α) (init : β) (f : α → β → SysM (ForInStep β))
    (each : ∀ x b, Reads (f x b)) : Reads (forIn xs init f) := by
  induction xs generalizing init with
  | nil => exact Reads.ret _
  | cons x xs ih =>
    rw [List.forIn_cons]
    refine Reads.bind (each x init) (fun r => ?_)
    cases r with
    | done b => exact Reads.ret _
    | yield b => exact ih b

open ProvableZdr.Gate.Proof.Walk in
theorem reads_readBuffers (bs : List UserBuffer) (n : Nat) (fault : Option Nat) :
    Reads (Files.readBuffers bs n fault) := by
  have access (a addr len) : Reads (checkUserAccess a addr len) :=
    fun run => Contracts.Attempt.checkUserAccess_keeps _ _ _ _ _ _ run
  unfold Files.readBuffers
  repeat' first
    | with_reducible exact Reads.space
    | with_reducible apply access
    | with_reducible refine reads_forIn _ _ _ (fun _ _ => ?_)
    | reads_step

/-! ## Values -/

/-- Every successful run of `op` returns a value with `Q`. -/
def Rets {α : Type} (Q : α → Prop) (op : SysM α) : Prop :=
  ∀ {ctx last v}, op.run ctx = .ok (v, last) → Q v

theorem Rets.bind {α β : Type} {Q : β → Prop} {a : SysM α} {f : α → SysM β}
    (rest : ∀ x, Rets Q (f x)) : Rets Q (a >>= f) := by
  intro ctx last v ran
  obtain ⟨x, mid, _, tail⟩ := run_bind_ok ran
  exact rest x tail

theorem Rets.ret {α : Type} {Q : α → Prop} {x : α} (h : Q x) : Rets Q (pure x : SysM α) := by
  rintro _ _ _ ⟨⟩; exact h

theorem Rets.stop {α : Type} {Q : α → Prop} (err : Stop) : Rets Q (throw err : SysM α) := by
  rintro _ _ _ ⟨⟩

theorem Rets.branch {α : Type} {Q : α → Prop} (c : Prop) [Decidable c] {y n : SysM α}
    (hy : Rets Q y) (hn : Rets Q n) : Rets Q (if c then y else n) := by
  split <;> assumption

/-! ## One byte -/

theorem mergeLength_one (p : Pipe) : p.mergeLength 1 = 0 ∨ p.mergeLength 1 = 1 := by
  unfold Pipe.mergeLength
  split
  · split
    · exact .inr (by decide)
    · exact .inl rfl
  · exact .inl rfl

theorem writeChunks_one (p : Pipe) (merges : Bool) :
    p.writeChunks 1 merges = [] ∨ p.writeChunks 1 merges = [1] := by
  unfold Pipe.writeChunks
  dsimp only
  have hm : (if merges then p.mergeLength 1 else 0) = 0 ∨
      (if merges then p.mergeLength 1 else 0) = 1 := by
    cases merges
    · exact .inl rfl
    · exact mergeLength_one p
  generalize (if merges then p.mergeLength 1 else 0) = m at hm ⊢
  rcases hm with rfl | rfl
  · have q : (1 - 0 + Pipe.pageSize - 1) / Pipe.pageSize = 1 := by decide
    rw [q]
    rcases Nat.eq_zero_or_pos p.freeSlots with h | h
    · left; simp [h]
    · right; rw [Nat.min_eq_right h]; decide
  · right
    have q : (Pipe.pageSize - 1) / Pipe.pageSize = 0 := by decide
    simp only [Nat.sub_self, Nat.zero_add, q, Nat.min_zero, List.range_zero, List.map_nil,
      List.append_nil]
    rfl


theorem Rets.of_imp {α : Type} {P : Prop} {Q : α → Prop} {op : SysM α} (h : P → Rets Q op) :
    Rets (fun v => P → Q v) op :=
  fun ran p => h p ran

theorem Rets.forIn_nil {α β : Type} {Q : β → Prop} (init : β) (f : α → β → SysM (ForInStep β))
    (h : Q init) : Rets Q (forIn ([] : List α) init f) := by
  rw [List.forIn_nil]
  exact Rets.ret h

theorem Rets.forIn_one {α β : Type} {Q : β → Prop} (x : α) (init : β) (f : α → β → SysM (ForInStep β))
    (hf : Rets (fun r : ForInStep β => match r with | .done b => Q b | .yield b => Q b) (f x init)) :
    Rets Q (forIn [x] init f) := by
  intro ctx last v ran
  rw [List.forIn_cons] at ran
  obtain ⟨r, mid, l, rest⟩ := run_bind_ok ran
  have q := hf l
  cases r with
  | done b => cases rest; exact q
  | yield b =>
    dsimp only at rest
    rw [List.forIn_nil] at rest
    cases rest; exact q

open ProvableZdr.Gate.Proof.Walk in
theorem reads_discard {α : Type} {op : SysM α} (h : Reads op) : Reads (discard op) := by
  intro ctx last v ran
  have mapped : ((fun _ => ()) <$> op).run ctx = .ok (v, last) := ran
  rw [StateT.run_map] at mapped
  cases inner : op.run ctx with
  | error stop => rw [inner] at mapped; cases mapped
  | ok pair =>
    obtain ⟨x, mid⟩ := pair
    rw [inner] at mapped
    cases mapped
    exact h inner

open ProvableZdr.Gate.Proof.Walk in
/-- lean-x86: a pipe write reads the copy's failure, if any, with `WriteChoice.read`. -/
theorem reads_writeChoice (chunks : Nat) : Reads (Pipe.WriteChoice.read chunks) := by
  have peek (n : Nat) : Reads (peekAnswers n) := by
    unfold peekAnswers; repeat' first | reads_step | (rintro _ _ _ ⟨⟩; rfl)
  unfold Pipe.WriteChoice.read
  repeat' first
    | with_reducible apply peek
    | with_reducible exact reads_discard Reads.answer
    | reads_step
    | (rintro _ _ _ ⟨⟩; rfl)

/-! ## Unchanged pipes, task and selection -/

/-- The pipe table is unchanged. -/
def PipesSame (k u : KernelData) : Prop := u.pipes = k.pipes

/-- The pipe table, the selected task and the task table are unchanged. -/
def TaskSame (k u : KernelData) : Prop :=
  u.pipes = k.pipes ∧ u.current = k.current ∧ u.tasks = k.tasks

instance : Pre PipesSame := ⟨fun _ => rfl, fun ab bc => bc.trans ab⟩
instance : Pre TaskSame :=
  ⟨fun _ => ⟨rfl, rfl, rfl⟩, fun ab bc => ⟨bc.1.trans ab.1, bc.2.1.trans ab.2.1, bc.2.2.trans ab.2.2⟩⟩

macro_rules | `(tactic| hwalk_leaf) => `(tactic| ((with_reducible show PipesSame _ _); exact rfl))
macro_rules | `(tactic| hwalk_leaf) => `(tactic| ((with_reducible show TaskSame _ _); exact ⟨rfl, rfl, rfl⟩))

theorem pbytes_congr {k u : KernelData} (h : u.pipes = k.pipes) (id : PipeId) :
    pbytes u id = pbytes k id := by
  simp only [pbytes, KernelData.pipe?, h]

theorem notify_task (id : PipeId) (first : Bool) : Walk.Act TaskSame (NotifyAfterWrite id first) :=
  Walk.Act.of_from fun _ => by repeat' hwalk

/-- `SIGPIPE` to the writer: its preparation reads, a queued entry changes a task, and a fatal one
runs the group's exit. -/
theorem pk_sigpipe (target : Tid) (receiver : Task) :
    Walk.Act PipeKept (Tkill.send target receiver Signal.SIGPIPE Signal.SI_USER) := by
  intro c last out ran
  unfold Tkill.send at ran
  obtain ⟨delivery, mid, prep, tail⟩ := run_bind_ok ran
  have same : mid.kernel = c.kernel :=
    io_prepare_kernel (Or.inl rfl) target receiver Signal.SI_USER c mid delivery prep
  refine (PipeKept.same (congrArg (fun x : KernelData => x.pipes) same)).trans ?_
  cases delivery with
  | dropped => cases tail; exact PipeKept.refl _
  | queued info =>
    obtain ⟨_, _, queued, done_⟩ := run_bind_ok tail
    cases queued; cases done_
    exact PipeKept.same rfl
  | fatal =>
    obtain ⟨t, ctx, got, called⟩ := run_bind_ok tail
    have r : ctx.kernel = mid.kernel := ProvableZdr.Gate.Proof.Walk.Reads.task got
    exact (PipeKept.same (congrArg (fun x : KernelData => x.pipes) r)).trans (PipeExit.fatal_act _ _ called)
macro_rules
  | `(tactic| hwalk_lemma) => `(tactic| with_reducible exact Walk.From.of_act (pk_sigpipe _ _))

/-! ## A pass -/

/-- After a pass of `count` bytes on pipe `id` that had placed `written`, from kernel `k0`: no
other pipe gains a byte, and when `count` is 1, a byte new to `id` comes with the return of
`written + 1` and the same selection and tasks. -/
def PassPost (id : PipeId) (k0 : KernelData) (count written : Nat) (u : KernelData) (out : Outcome) :
    Prop :=
  PipeKeptBut id k0 u ∧ (count = 1 → ∀ b, b ∉ pbytes k0 id → b ∈ pbytes u id →
    out = .returns (BitVec.ofNat 64 (written + 1)) ∧ u.current = k0.current ∧ u.tasks = k0.tasks)

/-- Every run of `op` from kernel `k0` ends with `PassPost`. -/
def Good (id : PipeId) (k0 : KernelData) (count written : Nat) (op : SysM Outcome) : Prop :=
  ∀ {ctx last : Context} {out : Outcome}, ctx.kernel = k0 → op.run ctx = .ok (out, last) →
    PassPost id k0 count written last.kernel out

namespace Good
variable {id : PipeId} {k0 : KernelData} {count written : Nat}

theorem kept {u : KernelData} {out : Outcome} (h : PipeKept k0 u) :
    PassPost id k0 count written u out :=
  ⟨PipeKeptBut.of_kept h, fun _ b no yes => absurd (h id b yes) no⟩

theorem branch (c : Prop) [Decidable c] {y n : SysM Outcome} (hy : Good id k0 count written y)
    (hn : Good id k0 count written n) : Good id k0 count written (if c then y else n) := by
  split <;> assumption

theorem bind_reads {α : Type} {a : SysM α} {f : α → SysM Outcome}
    (ha : ProvableZdr.Gate.Proof.Walk.Reads a) (hf : ∀ x, Good id k0 count written (f x)) :
    Good id k0 count written (a >>= f) := by
  intro ctx last out hk ran
  obtain ⟨x, mid, l, r⟩ := run_bind_ok ran
  exact hf x ((ha l).trans hk) r

theorem bind_rets {α : Type} {Q : α → Prop} {a : SysM α} {f : α → SysM Outcome}
    (ha : ProvableZdr.Gate.Proof.Walk.Reads a) (hq : Rets Q a) (hf : ∀ x, Q x → Good id k0 count written (f x)) :
    Good id k0 count written (a >>= f) := by
  intro ctx last out hk ran
  obtain ⟨x, mid, l, r⟩ := run_bind_ok ran
  exact hf x (hq l) ((ha l).trans hk) r

theorem of_kept {op : SysM Outcome} (h : Walk.Act PipeKept op) : Good id k0 count written op := by
  intro ctx last out hk ran
  subst hk
  exact kept (h ran)

theorem pipeOf_run {c m : Context} {p : Pipe} (ran : (PipeOf id).run c = .ok (p, m)) :
    m = c ∧ c.kernel.pipe? id = some p := by
  rw [pipeOf_def] at ran
  simp only [StateT.run_bind, StateT.run_get, pure_bind] at ran
  split at ran
  · rename_i q found
    cases ran
    exact ⟨rfl, found⟩
  · cases ran

theorem pipeOf {f : Pipe → SysM Outcome}
    (hf : ∀ p, k0.pipe? id = some p → Good id k0 count written (f p)) :
    Good id k0 count written (PipeOf id >>= f) := by
  intro ctx last out hk ran
  obtain ⟨p, mid, l, r⟩ := run_bind_ok ran
  obtain ⟨rfl, found⟩ := pipeOf_run l
  exact hf p (hk ▸ found) hk r

/-- The store of the pass's pipe: its buffers are the old ones, or one byte was placed without a
stop; the rest keeps the pipe table, and returns `written + 1` with the same selection and tasks
after a placed byte. -/
theorem setPipe {pipe0 : Pipe} (hk : k0.pipe? id = some pipe0) (p : Pipe) {placed : Nat}
    {stopped : Option Errno}
    (hq : count = 1 → p.buffers = pipe0.buffers ∨ (placed = 1 ∧ stopped = none))
    {tail : SysM Outcome} (keeps : Walk.Act PipesSame tail)
    (ret : count = 1 → placed = 1 → stopped = none → ∀ {ctx last : Context} {out : Outcome},
      tail.run ctx = .ok (out, last) →
        out = .returns (BitVec.ofNat 64 (written + 1)) ∧ TaskSame ctx.kernel last.kernel) :
    Good id k0 count written (SetPipe id p >>= fun _ => tail) := by
  intro ctx last out hk0 ran
  obtain ⟨u, mid, l, r⟩ := run_bind_ok ran
  rw [setPipe_def] at l
  have hmid : mid.kernel = {k0 with pipes := k0.pipes.insert id p} := by
    cases l; subst hk0; rfl
  have same : last.kernel.pipes = mid.kernel.pipes := keeps r
  have bytes (j : PipeId) : pbytes last.kernel j = pbytes {k0 with pipes := k0.pipes.insert id p} j := by
    rw [pbytes_congr same, hmid]
  refine ⟨fun j ne b mem => ?_, fun one b no yes => ?_⟩
  · rw [bytes, pbytes_insert_ne k0 p ne] at mem
    exact mem
  · rw [bytes, pbytes_insert_eq] at yes
    rcases hq one with hb | ⟨hp, hs⟩
    · exfalso
      apply no
      simp only [pbytes, hk, Option.map_some, Option.getD_some]
      rw [← hb]
      exact yes
    · obtain ⟨hout, ts⟩ := ret one hp hs r
      refine ⟨hout, ?_, ?_⟩
      · rw [ts.2.1, hmid]
      · rw [ts.2.2, hmid]

end Good

set_option maxHeartbeats 4000000 in
/-- Every pass of `Pipe.writePass` ends with `PassPost`. -/
theorem good_pass (file : OpenFileId) (opened : OpenFile) (id : PipeId) (buffers : List UserBuffer)
    (count written : Nat) (first : Bool) (k0 : KernelData) :
    Good id k0 count written (WritePass file opened id buffers count written first) := by
  rw [Contracts.Reply.pipe_write_pass_def]
  refine Good.pipeOf (fun pipe0 hk => ?_)
  refine Good.bind_reads ProvableZdr.Gate.Proof.Walk.Reads.getState (fun d => ?_)
  peel_jp
  refine Good.branch _ ?_ ?_
  · exact Good.of_kept (Walk.Act.of_from fun _ => by repeat' hwalk)
  · repeat' peel_jp
    -- lean-x86: the copy's failure is read once, by `WriteChoice.read`, before the loop.
    refine Good.bind_reads (reads_writeChoice _) (fun choice => ?_)
    · repeat' peel_jp
      refine Good.bind_rets (Q := fun s => count = 1 →
        s.2.1.buffers = pipe0.buffers ∨ (s.2.2.1 = 1 ∧ s.2.2.2 = none)) ?_ ?_ ?_
      · refine reads_forIn _ _ _ (fun x b => ?_)
        repeat' first | peel_jp | use_jp | (with_reducible exact reads_readBuffers _ _ _) | reads_step
      · with_reducible refine Rets.of_imp (fun one => ?_)
        subst one
        -- lean-x86: `choice`'s type mentions the chunk count, so rewrite only the loop's list.
        rcases writeChunks_one pipe0 first with h | h
        · rw [show (pipe0.writeChunks 1 first).zipIdx = [] by rw [h]; try first | rfl | simp]
          with_reducible refine Rets.forIn_nil _ _ ?_
          exact Or.inl rfl
        · rw [show (pipe0.writeChunks 1 first).zipIdx = [(1, 0)] by rw [h]; try first | rfl | simp]
          with_reducible refine Rets.forIn_one _ _ _ ?_
          dsimp +zetaHave only
          repeat' first
            | with_reducible exact Rets.stop _
            | ((with_reducible refine Rets.ret ?_); first | exact Or.inl rfl | exact Or.inr ⟨rfl, rfl⟩)
            | with_reducible refine Rets.bind (fun _ => ?_)
            | with_reducible apply Rets.branch
            | split
      · rintro ⟨remaining, p, placed, stopped⟩ hq
        dsimp only
        repeat' peel_jp
        refine Good.setPipe hk p hq ?_ ?_
        · exact Walk.Act.of_from fun _ => by repeat' hwalk
        · rintro rfl rfl rfl ctx last out ran
          dsimp +zetaHave only at ran
          simp only [beq_self_eq_true, ↓reduceIte] at ran
          obtain ⟨u, mid, l, r⟩ := run_bind_ok ran
          cases r
          exact ⟨rfl, notify_task _ _ l⟩

/-- A write pass on pipe `id` adds no byte to another pipe, and a one-byte pass that adds a byte
to `id` returns `written + 1` with the same selection and tasks. -/
theorem writePass_post (file : OpenFileId) (opened : OpenFile) (id : PipeId) (buffers : List UserBuffer)
    (count written : Nat) (first : Bool) {ctx last : Context} {out : Outcome}
    (ran : (WritePass file opened id buffers count written first).run ctx = .ok (out, last)) :
    PassPost id ctx.kernel count written last.kernel out :=
  good_pass file opened id buffers count written first ctx.kernel rfl ran


/-! ## The tty output -/

/-- `SIGPIPE` to the writer keeps every tty's output. -/
theorem tty_sigpipe (target : Tid) (receiver : Task) :
    Walk.Act TtyKept (Tkill.send target receiver Signal.SIGPIPE Signal.SI_USER) := by
  intro c last out ran
  unfold Tkill.send at ran
  obtain ⟨delivery, mid, prep, tail⟩ := run_bind_ok ran
  have same : mid.kernel = c.kernel :=
    io_prepare_kernel (Or.inl rfl) target receiver Signal.SI_USER c mid delivery prep
  refine (TtyKept.same (congrArg (fun x : KernelData => x.ttys) same)).trans ?_
  cases delivery with
  | dropped => cases tail; exact TtyKept.refl _
  | queued info =>
    obtain ⟨_, _, queued, done_⟩ := run_bind_ok tail
    cases queued; cases done_
    exact TtyKept.same rfl
  | fatal =>
    obtain ⟨t, ctx, got, called⟩ := run_bind_ok tail
    have r : ctx.kernel = mid.kernel := ProvableZdr.Gate.Proof.Walk.Reads.task got
    refine (TtyKept.same (congrArg (fun x : KernelData => x.ttys) r)).trans ?_
    exact TtyKept.same (TtyExit.fatal ctx.kernel _ _ (ctx := ctx) rfl called)
macro_rules
  | `(tactic| hwalk_lemma) => `(tactic| with_reducible exact Walk.From.of_act (tty_sigpipe _ _))

theorem tty_readBuffers (bs : List UserBuffer) (n : Nat) (fault : Option Nat) :
    Walk.Act TtyKept (Files.readBuffers bs n fault) :=
  fun ran => TtyKept.same (congrArg (fun x : KernelData => x.ttys) (reads_readBuffers bs n fault ran))
macro_rules
  | `(tactic| hwalk_lemma) => `(tactic| with_reducible exact Walk.From.of_act (tty_readBuffers _ _ _))

set_option maxHeartbeats 4000000 in
/-- A pipe write pass keeps every tty's output. -/
theorem tty_writePass (file : OpenFileId) (opened : OpenFile) (id : PipeId) (buffers : List UserBuffer)
    (count written : Nat) (first : Bool) :
    Walk.Act TtyKept (WritePass file opened id buffers count written first) :=
  Walk.Act.of_from fun _ => by
    rw [Contracts.Reply.pipe_write_pass_def]
    repeat' hwalk
macro_rules
  | `(tactic| hwalk_lemma) => `(tactic| with_reducible exact Walk.From.of_act (tty_writePass _ _ _ _ _ _ _))


theorem tty_importIovecs (vector : BitVec 64) (count : Nat) :
    Walk.Act TtyKept (Files.importUserIovecs vector count) :=
  fun ran => TtyKept.same (congrArg (fun x : KernelData => x.ttys)
    (ProvableZdr.Gate.Proof.Walk.Reads.importIovecs vector count ran))
macro_rules
  | `(tactic| hwalk_lemma) => `(tactic| with_reducible exact Walk.From.of_act (tty_importIovecs _ _))

end ProvableZdr.Gate.Proof.Quiet.Handlers
