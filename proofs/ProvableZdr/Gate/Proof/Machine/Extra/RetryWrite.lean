import ProvableZdr.Gate.Proof.Machine.Extra.RetryReblock

/-! The wait a retried scalar pipe write installs again.

The retry reads the caller's memory chunk by chunk and blocks on the unwritten suffix of its one
buffer. The suffix starts `placed` bytes later, and the saved address is that sum cut to 64 bits;
it does not wrap, because every chunk the retry placed was read from a user range. -/

namespace ProvableZdr.Gate.Proof.Extra.KernelStop
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls Contracts.Attempt
open Procs.Retry.Write

/-! ## One successful copy from a single buffer -/

private theorem produces_after {α β : Type} {act : SysM α} {f : α → SysM β} {q : α → Prop} {post : β → Prop}
    (first : Produces act q) (each : ∀ x, q x → Produces (f x) post) : Produces (act >>= f) post := by
  intro c last out ran
  obtain ⟨x, _, one, two⟩ := run_bind_ok ran
  exact each x (first one) two

/-- The loop state of `readBuffers` over one buffer: an early result is a fault, and a copy that
left nothing to read was within a user range of the buffer. -/
@[reducible] private def ReadDone (b : UserBuffer) (size : Nat)
    (s : Option (Option (List UInt8)) × Nat × Nat × List (List UInt8)) : Prop :=
  (∀ r, s.1 = some r → r = none) ∧
  (s.1 = none → s.2.2.1 = 0 →
    size = 0 ∨ (AddressSpace.isUserRange b.address size = true ∧ size ≤ b.length))

/-- A copy of `size` bytes from one buffer that succeeds read a user range inside the buffer. -/
theorem readBuffers_one (b : UserBuffer) (size : Nat) (fault : Option Nat) :
    Produces (Files.readBuffers [b] size fault)
      (fun r => r.isSome = true →
        size = 0 ∨ (AddressSpace.isUserRange b.address size = true ∧ size ≤ b.length)) := by
  unfold Files.readBuffers
  simp only [List.forIn_cons, List.forIn_nil]
  with_reducible refine produces_after (q := ReadDone b size) ?_ ?_
  · with_reducible refine produces_after (q := fun x => ReadDone b size (match x with | .done s => s | .yield s => s)) ?_ ?_
    · repeat' (produces_goal; first
        | with_reducible apply produces_ret
        | with_reducible refine produces_bind (fun _ => ?_)
        | split)
      all_goals
        refine ⟨fun r eq => by cases eq <;> rfl, fun eq zero => ?_⟩
        first
          | exact .inl zero
          | (cases eq; done)
          | (have le : size ≤ b.length := by dsimp only at zero; omega
             have heq := ‹_ = some _›
             rw [Nat.min_eq_left le] at heq
             by_cases u : AddressSpace.isUserRange b.address size = true
             · exact .inr ⟨u, le⟩
             · simp [u] at heq)
    · intro x qx
      split <;> (with_reducible apply produces_ret; exact qx)
  · intro s q
    split
    · rename_i r heq
      with_reducible apply produces_ret
      intro some
      rw [q.1 r heq] at some
      cases some
    · rename_i heq
      split
      · with_reducible refine produces_after (q := fun _ => False) (produces_throw _ _) (fun _ no => no.elim)
      · split
        · with_reducible apply produces_ret
          intro some; cases some
        · rename_i more
          with_reducible apply produces_ret
          intro _
          exact q.2 heq (by simpa using more)

/-- The same fact for any buffer list, used where the list is one buffer. -/
theorem readBuffers_single (bs : List UserBuffer) (size : Nat) (fault : Option Nat) :
    Produces (Files.readBuffers bs size fault)
      (fun r => r.isSome = true → ∀ b, bs = [b] →
        size = 0 ∨ (AddressSpace.isUserRange b.address size = true ∧ size ≤ b.length)) := by
  intro c last out ran some b eq
  subst eq
  exact readBuffers_one b size fault ran some

/-! ## The wait a write pass installs -/

private abbrev WriteAcc := List UserBuffer × LinuxUser.Pipe × Nat × Option Errno

/-- The loop state of a write pass over the one buffer `⟨a, n⟩`: it has placed at most `n` bytes,
what is left is the suffix past them, and the placed bytes ended inside the user range. -/
private structure Suffix (a n : Nat) (acc : WriteAcc) (budget : Nat) : Prop where
  bound : acc.2.2.1 + budget ≤ n
  rest : acc.1 = [⟨a + acc.2.2.1, n - acc.2.2.1⟩] ∨ (acc.1 = [] ∧ acc.2.2.1 = n)
  user : acc.2.2.1 = 0 ∨ a + acc.2.2.1 ≤ AddressSpace.userAddressLimit

private theorem Suffix.stay {a n bs pipe placed stopped size rest}
    (fit : Suffix a n (bs,pipe,placed,stopped) (size + rest))
    (p : LinuxUser.Pipe) (err : Option Errno) (m : Nat) (le : m ≤ size + rest) :
    Suffix a n (bs,p,placed,err) m :=
  ⟨Nat.le_trans (Nat.add_le_add_left le _) fit.bound, fit.rest, fit.user⟩

private theorem Suffix.move {a n bs pipe placed stopped size rest} {r : Option (List UInt8)}
    (fit : Suffix a n (bs,pipe,placed,stopped) (size + rest)) (p : LinuxUser.Pipe) (err : Option Errno)
    (read : r.isSome = true → ∀ b, bs = [b] →
      size = 0 ∨ (AddressSpace.isUserRange b.address size = true ∧ size ≤ b.length))
    (ok : r.isSome = true) :
    Suffix a n (Files.advanceBuffers bs size,p,placed + size,err) rest := by
  obtain ⟨bound, shape, user⟩ := fit
  dsimp only at bound shape user
  rcases shape with rfl | ⟨rfl, rfl⟩
  · rcases read ok _ rfl with zero | ⟨range, le⟩
    · subst zero
      refine ⟨by dsimp only; omega, ?_, by simpa using user⟩
      dsimp only
      simp only [Files.advanceBuffers]
      split
      · left; simp
      · right; exact ⟨rfl, by omega⟩
    · dsimp only at range le
      refine ⟨by dsimp only; omega, ?_, ?_⟩
      · dsimp only
        simp only [Files.advanceBuffers]
        split
        · left; simp [Nat.add_assoc, Nat.sub_sub]
        · right; exact ⟨rfl, by omega⟩
      · right
        simp only [AddressSpace.isUserRange, Bool.and_eq_true, decide_eq_true_eq] at range
        dsimp only
        omega
  · have zero : size = 0 := by omega
    subst zero
    exact ⟨by dsimp only; omega, .inr ⟨rfl, rfl⟩, by simpa using user⟩

/-- The wait of a scalar write over `⟨a, n⟩` that blocks after `placed` more bytes: the suffix
of its buffer, at an address that did not wrap. -/
def AdvancedWriter (file : OpenFileId) (a n written : Nat) (w : Wait) : Prop :=
  ∃ placed, placed < n ∧ (placed = 0 ∨ a + placed ≤ AddressSpace.userAddressLimit) ∧
    w = .pipeWrite file (BitVec.ofNat 64 (a + placed)) (n - placed) (written + placed)

private theorem loop_installs {σ} {items : List (Nat × Nat)} {acc : σ}
    {f : Nat × Nat → σ → SysM (ForInStep σ)} {next : σ → SysM Outcome} {shape}
    (good : σ → Nat → Prop) (start : good acc (items.map Prod.fst).sum)
    (each : ∀ p s rest, good s (p.1 + rest) → Produces (f p s)
      (fun | .done z => good z 0 | .yield z => good z rest))
    (finish : ∀ s, good s 0 → WaitInstalled shape (next s)) :
    WaitInstalled shape (forIn items acc f >>= next) := by
  intro c last ran
  obtain ⟨s,mid,loop,tail⟩ := run_bind_ok ran
  exact finish s (produces_loop items acc f good start each loop) tail

set_option quotPrecheck false
local notation "WritePass" => privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.writePass

private theorem producesIf {α} {p : Prop} [Decidable p] {yes no : SysM α} {q}
    (left : Produces yes q) (right : Produces no q) : Produces (if p then yes else no) q := by
  split <;> assumption

local macro "buffer_step" : tactic => `(tactic| (produces_goal; (try dsimp only); first
  | with_reducible apply produces_throw
  | with_reducible apply produces_ret
  | with_reducible apply producesIf
  | with_reducible refine produces_after (readBuffers_single _ _ _) (fun _ _ => ?_)
  | with_reducible refine produces_bind (fun _ => ?_)
  | split))

local macro "wait_step" : tactic => `(tactic| first
  | with_reducible apply WaitInstalled.impossible (BlockEntry.NeverBlocks.returns _)
  | with_reducible apply WaitInstalled.impossible (BlockEntry.NeverBlocks.throws _)
  | exact WaitInstalled.impossible (show BlockEntry.NeverBlocks (pure .exits) by rintro _ _ ⟨⟩)
  | with_reducible refine WaitInstalled.ite _ _ _ (fun _ => ?_) (fun _ => ?_)
  | with_reducible refine WaitInstalled.bind (fun _ => ?_)
  | split)

set_option maxHeartbeats 1500000 in
private theorem advancedPass (file opened id) (buf : UserBuffer) (written first) :
    WaitInstalled (AdvancedWriter file buf.address buf.length written)
      (WritePass file opened id [buf] buf.length written first) := by
  rw [Contracts.Reply.pipe_write_pass_def]
  apply WaitInstalled.bind
  intro pipe
  apply WaitInstalled.bind
  intro ctx
  apply WaitInstalled.ite
  · intro _
    repeat' wait_step
  · intro _
    -- lean-x86: the pass reads its copy outcome (`WriteChoice.read`) before the chunk loop;
    -- there is no injected-error continuation any more.
    try dsimp +zetaHave only
    apply WaitInstalled.bind
    intro choice
    try dsimp +zetaHave only
    apply loop_installs (Suffix buf.address buf.length)
    · refine ⟨?_, .inl rfl, .inl rfl⟩
      simpa only [List.zipIdx_map_fst, Nat.zero_add] using chunks_bound_of_pass pipe buf.length first
    · rintro ⟨size,idx⟩ ⟨bs,p,placed,stopped⟩ rest fit
      dsimp only
      repeat' buffer_step
      all_goals first
        | exact Suffix.move fit _ _ (by assumption) (by rfl)
        | exact Suffix.stay fit _ _ _ (by omega)
    · rintro ⟨bs,p,placed,stopped⟩ fit
      dsimp only
      apply WaitInstalled.bind
      intro _
      cases stopped with
      | some err => repeat' wait_step
      | none =>
        by_cases eq : placed = buf.length
        · simp only [eq,beq_self_eq_true,ite_true]
          rename_i initial final
          revert initial final
          change WaitInstalled (AdvancedWriter file buf.address buf.length written) _
          repeat' wait_step
        · have small : placed ≤ buf.length := fit.bound
          have user := fit.user
          obtain rfl : bs = [⟨buf.address + placed, buf.length - placed⟩] := by
            rcases fit.rest with shape | ⟨_, done⟩
            · exact shape
            · exact (eq done).elim
          dsimp only at user
          simp only [beq_eq_false_iff_ne.mpr eq,Bool.false_eq_true,ite_false]
          rename_i initial final
          revert initial final
          change WaitInstalled (AdvancedWriter file buf.address buf.length written) _
          repeat' first
            | (rintro _ _ ⟨⟩; done)
            | (apply WaitInstalled.block
               exact ⟨placed, by omega, user, rfl⟩)
            | wait_step

/-- A retried scalar pipe write that blocks again parks on the suffix of its buffer. -/
theorem resumeWrite_installs (file : OpenFileId) (a n written : Nat) :
    WaitInstalled (AdvancedWriter file a n written) (Pipe.resumeWrite file [⟨a, n⟩] n written) := by
  unfold Pipe.resumeWrite
  apply WaitInstalled.bind
  rintro ⟨opened,id⟩
  exact advancedPass file opened id ⟨a, n⟩ written false

/-! ## A write pass that blocks has only read the caller's memory -/

private theorem getPipe_reads (file : OpenFileId) : Walk.Reads
    ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.getPipe) file) := by
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Pipe `LinuxUser.Syscalls.Pipe.getPipe))))
  repeat' reads_step

private theorem pipeOf_reads (id : PipeId) : Walk.Reads
    ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.pipeOf) id) := by
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Pipe `LinuxUser.Syscalls.Pipe.pipeOf))))
  repeat' reads_step

private theorem setPipe_kept (id : PipeId) (p : LinuxUser.Pipe) : SpacesKept
    ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.setPipe) id p) := by
  rintro _ _ _ ⟨⟩; rfl

private theorem notifyReaders_kept (id : PipeId) : SpacesKept
    ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.notifyReaders) id) := by
  rintro _ _ _ ⟨⟩; rfl

private theorem notifyWriters_kept (id : PipeId) : SpacesKept
    ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.notifyWriters) id) := by
  rintro _ _ _ ⟨⟩; rfl

private theorem discardAnswer_kept : SpacesKept (discard readAnswer) := by
  rintro ⟨k, answers, events, failed, cpu⟩ _ _ run
  cases answers <;> cases run; rfl

/-- lean-x86: a write pass reads its copy outcome from the answers before its chunk loop. -/
private theorem writeChoice_kept (n : Nat) : SpacesKept (Pipe.WriteChoice.read n) := by
  apply SpacesKept.reads
  have peek (m : Nat) : Walk.Reads (LinuxUser.Syscalls.peekAnswers m) := by
    unfold LinuxUser.Syscalls.peekAnswers; repeat' reads_step
  have drop : Walk.Reads (discard readAnswer) := by
    rintro ⟨k, answers, events, failed, cpu⟩ _ _ run
    cases answers <;> cases run; rfl
  unfold Pipe.WriteChoice.read
  repeat' first | with_reducible exact peek _ | with_reducible exact drop | reads_step

/-- One step of a walk that shows a run keeps the address spaces. -/
local macro "write_kept_step" : tactic => `(tactic| (try dsimp only) <;> first
  | with_reducible exact SpacesKept.reads (pipeOf_reads _)
  | with_reducible exact SpacesKept.reads Walk.Reads.getState
  | with_reducible exact SpacesKept.reads Walk.Reads.task
  | with_reducible exact SpacesKept.reads Walk.Reads.answer
  | with_reducible exact discardAnswer_kept
  | with_reducible exact writeChoice_kept _
  | with_reducible exact SpacesKept.reads (Quiet.Handlers.reads_readBuffers _ _ _)
  | with_reducible exact setPipe_kept _ _
  | with_reducible exact notifyReaders_kept _
  | with_reducible exact notifyWriters_kept _
  | with_reducible exact SpacesKept.block _
  | with_reducible apply SpacesKept.ret
  | with_reducible apply SpacesKept.stop
  | with_reducible apply SpacesKept.branch
  | with_reducible refine SpacesKept.loop _ _ _ (fun _ _ => ?_)
  | with_reducible refine SpacesKept.bind ?_ (fun _ => ?_)
  | split)

private theorem notifyAfterWrite_kept (id : PipeId) (first : Bool) : SpacesKept
    ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.notifyAfterWrite) id first) := by
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Pipe `LinuxUser.Syscalls.Pipe.notifyAfterWrite))))
  repeat' write_kept_step

set_option maxHeartbeats 1500000 in
/-- A write pass blocks only on its reader's side, after it read the caller's memory; the branch
that sends SIGPIPE never blocks. -/
private theorem writePass_spaces (file opened id) (buffers : List UserBuffer) (count written first) :
    BlockedSpaces (WritePass file opened id buffers count written first) := by
  rw [Contracts.Reply.pipe_write_pass_def]
  refine BlockedSpaces.bind (SpacesKept.reads (pipeOf_reads _)) (fun pipe => ?_)
  refine BlockedSpaces.bind (SpacesKept.reads Walk.Reads.getState) (fun ctx => ?_)
  apply BlockedSpaces.branch
  · apply BlockedSpaces.never
    repeat' first
      | exact (show BlockEntry.NeverBlocks (pure .exits) by rintro _ _ ⟨⟩)
      | nonblocking_step
  · apply BlockedSpaces.keeps
    repeat' first
      | with_reducible exact notifyAfterWrite_kept _ _
      | write_kept_step

theorem resumeWrite_spaces (file : OpenFileId) (bs : List UserBuffer) (n written : Nat) :
    BlockedSpaces (Pipe.resumeWrite file bs n written) := by
  unfold Pipe.resumeWrite
  apply BlockedSpaces.bind (SpacesKept.reads (getPipe_reads _))
  rintro ⟨opened,id⟩
  exact writePass_spaces file opened id bs n written false

theorem interruptWrite_never (file : OpenFileId) (written : Nat) :
    BlockEntry.NeverBlocks (Pipe.interruptWrite file written) := by
  unfold Pipe.interruptWrite
  repeat' nonblocking_step

/-! ## The retried write -/

/-- PID 1's or a child's scalar pipe write: the retry blocks again only on the suffix of its
buffer, whose copy ranges are those of the saved wait. -/
theorem reblocked_pipe_write {h s tid task entry file b n d} (stop : KernelStop h s)
    (found : s.external.task? tid = some task)
    (blocked : task.phase = .blocked entry (.pipeWrite file b n d)) :
    Reblocked s tid task entry (.pipeWrite file b n d) := by
  intro g body c mid t w' grows grown pick start ran post on row ph
  cases pick with
  | interrupt chosen =>
    cases Option.some.inj chosen
    exact (interruptWrite_never file d ran).elim
  | signal chosen => cases chosen
  | retry chosen =>
    cases chosen
    obtain ⟨tid', t', e', w, cur, got, phase, placed, lt, user, rfl⟩ :=
      resumeWrite_installs file b.toNat n d ran
    cases Option.some.inj (cur.symm.trans on)
    cases Option.some.inj (got.symm.trans row)
    cases phase.symm.trans ph
    have spaces := resumeWrite_spaces file _ n d ran
    refine ⟨rfl, (fun sw eq => by cases eq), (fun f eq => by cases eq), fun scope => ?_⟩
    obtain ⟨args, _, child, parent⟩ := stop.blocked tid task entry _ found blocked scope
    have atG : copyRanges g task .read [⟨b.toNat, n⟩] d n := CopyGrowth.waitArgs_after_growth grows args
    have moved := advance_copy_ranges atG placed (Nat.le_of_lt lt)
    have suffix : Files.advanceBuffers [⟨b.toNat, n⟩] placed = [⟨b.toNat + placed, n - placed⟩] := by
      simp [Files.advanceBuffers, lt]
    have nowrap : (BitVec.ofNat 64 (b.toNat + placed)).toNat = b.toNat + placed := by
      rw [BitVec.toNat_ofNat]
      apply Nat.mod_eq_of_lt
      rcases user with rfl | le
      · simpa using b.isLt
      · refine Nat.lt_of_le_of_lt le ?_
        unfold AddressSpace.userAddressLimit
        omega
    refine ⟨?_, ?_, fun init => parent init⟩
    · apply waitArgs_after_body start spaces post row
      show copyRanges g task .read [⟨(BitVec.ofNat 64 (b.toNat + placed)).toNat, n - placed⟩] (d + placed)
        (n - placed)
      rw [nowrap, ← suffix]
      exact moved
    · intro notInit
      rcases child notInit with ⟨_, eq⟩ | ⟨number, _⟩
      · cases eq
      · exact .inr ⟨number, _, _, _, _, rfl⟩

end ProvableZdr.Gate.Proof.Extra.KernelStop
