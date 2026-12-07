import ProvableZdr.Gate.Proof.Machine.Fields.ProcsRetryBuffers

namespace ProvableZdr.Gate.Proof.Procs.Retry
open Spec Spec.Gate LinuxUser LinuxUser.Syscalls LinuxUserProofs Walk
open Write
namespace Keeps
variable {origin : KernelData} {tid child}

private def writeWait (f : OpenFileId) (bs : List UserBuffer) (n written : Nat) : Wait :=
  match bs with
  | [b] => .pipeWrite f (BitVec.ofNat 64 b.address) n written
  | _ => .pipeWritev f bs n written

private theorem writeBlock {f : OpenFileId} {bs : List UserBuffer} {n written : Nat}
    (pipe : pipeAt origin.openFiles f = true) (pos : 0 < n) (sum : length bs = n) (ranges : Ranges bs) :
    Keeps origin tid child (block (writeWait f bs n written)) := by
  intro c last out st run
  apply st.block (reason := writeWait f bs n written) _ _ run
  · have here := (st.pipeKinds f).trans pipe
    cases bs with
    | nil => simp [length] at sum; omega
    | cons b rest =>
      cases rest with
      | nil => exact here
      | cons x xs =>
        rcases ranges with short | all
        · simp at short
        · exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
            ⟨Bool.and_eq_true_iff.mpr ⟨here, decide_eq_true pos⟩, beq_iff_eq.mpr sum.symm⟩, List.all_eq_true.mpr all⟩
  · unfold writeWait; split <;> trivial

private abbrev Acc := List UserBuffer × LinuxUser.Pipe × Nat × Option Errno

private structure Good (n : Nat) (s : Acc) (budget : Nat) : Prop where
  bound : s.2.2.1 + budget ≤ n
  total : length s.1 = n - s.2.2.1
  valid : Ranges s.1

private theorem Good.stay {n bs pipe placed stopped size rest} (g : Good n (bs, pipe, placed, stopped) (size + rest))
    (p : LinuxUser.Pipe) (e : Option Errno) (budget : Nat) (le : budget ≤ size + rest) :
    Good n (bs, p, placed, e) budget :=
  ⟨Nat.le_trans (Nat.add_le_add_left le _) g.bound, g.total, g.valid⟩

private theorem Good.move {n bs pipe placed stopped size rest} (g : Good n (bs, pipe, placed, stopped) (size + rest))
    (p : LinuxUser.Pipe) (e : Option Errno) :
    Good n (LinuxUser.Syscalls.Files.advanceBuffers bs size, p, placed + size, e) rest := by
  refine ⟨?_, ?_, advance_ranges _ _ g.valid⟩
  · simpa only [Nat.add_assoc] using g.bound
  · dsimp only; rw [advance_length, g.total]; exact Nat.sub_sub _ _ _

private theorem Good.start (bs : List UserBuffer) (p : LinuxUser.Pipe) (n : Nat) (first : Bool)
    (total : length bs = n) (ranges : Ranges bs) :
    Good n (bs, p, 0, none) (((p.writeChunks n first).zipIdx.map Prod.fst).sum) := by
  refine ⟨?_,total,ranges⟩
  simpa only [List.zipIdx_map_fst, Nat.zero_add] using chunks_bound_of_pass p n first

private theorem producesIf {α} {p : Prop} [Decidable p] {yes no : SysM α} {q}
    (left : Produces yes q) (right : Produces no q) : Produces (if p then yes else no) q := by
  split <;> assumption

open Lean Elab Tactic in
elab "produces_goal" : tactic => do
  unless (← getMainTarget).isAppOf ``Write.Produces do throwError "expected Produces"

local macro "write_produces" : tactic => `(tactic| (produces_goal; (try dsimp only); first
  | with_reducible apply Write.produces_throw
  | with_reducible apply Write.produces_ret
  | with_reducible apply producesIf
  | with_reducible refine Write.produces_bind (fun _ => ?_)
  | split))

/- Name the continuation shared by all injected-error branches of the compiled
write handler, so its loop is elaborated once. -/

set_option maxHeartbeats 3000000 in
theorem writePassFor (file : OpenFileId) (opened : OpenFile) (id : PipeId) (buffers : List UserBuffer)
    (count written : Nat) (first : Bool) (fileOk : pipeAt origin.openFiles file = true)
    (total : length buffers = count) (ranges : Ranges buffers) : Keeps origin tid child
    ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.writePass) file opened id buffers count written first) := by
  -- lean-x86: the pass reads a `WriteChoice` (copied, a faulted segment, or out of memory)
  -- before its chunk loop, and no injected-error continuation is left.
  have writeChoice (n : Nat) : Keeps origin tid child (Pipe.WriteChoice.read n) := by
    have peek (m : Nat) : Reads (LinuxUser.Syscalls.peekAnswers m) := by
      unfold LinuxUser.Syscalls.peekAnswers; repeat' reads_step
    have drop : Reads (discard readAnswer) := Walk.Reads.discard Walk.Reads.answer
    apply read; unfold Pipe.WriteChoice.read
    repeat' first | with_reducible exact peek _ | with_reducible exact drop | reads_step
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Pipe `LinuxUser.Syscalls.Pipe.writePass))))
  apply Files.WriteActions.KernelKeeps.seq (pipeOf id)
  intro pipe
  apply Files.WriteActions.KernelKeeps.seq (read Reads.getState)
  intro ctx
  apply Files.WriteActions.KernelKeeps.branch
  · repeat' first | with_reducible apply current | with_reducible apply signal | with_reducible apply notifyAfterWrite | retry_step
  · try dsimp +zetaHave only
    apply Files.WriteActions.KernelKeeps.seq (writeChoice _)
    intro choice
    try dsimp +zetaHave only
    apply Write.loopThen (Good count) (Good.start buffers pipe count first total ranges)
    · rintro ⟨size, index⟩ ⟨bs, p, placed, stopped⟩
      try dsimp +zetaHave only
      repeat' first | with_reducible apply readBuffers | retry_step
    · rintro ⟨size, idx⟩ ⟨bs, p, placed, stopped⟩ rest g
      try dsimp +zetaHave only
      repeat' write_produces
      all_goals first | exact Good.move g _ _ | exact Good.stay g _ _ _ (by omega)
    · rintro ⟨bs, p, placed, stopped⟩ g
      have bound : placed ≤ count := g.bound
      try dsimp +zetaHave only
      apply Files.WriteActions.KernelKeeps.seq (setPipe id p)
      intro _
      cases stopped with
      | some err => exact Files.WriteActions.KernelKeeps.seq (notifyAfterWrite id first) (fun _ => Files.WriteActions.KernelKeeps.ret _)
      | none =>
        by_cases eq : placed = count
        · simp only [eq, beq_self_eq_true, ite_true]
          exact Files.WriteActions.KernelKeeps.seq (notifyAfterWrite id first) (fun _ => Files.WriteActions.KernelKeeps.ret _)
        · have later := @writeBlock origin tid child file bs (count - placed) (written + placed) fileOk (by omega) g.total g.valid
          simp only [beq_eq_false_iff_ne.mpr eq, Bool.false_eq_true, ite_false]
          have vector (many : ∀ b, bs ≠ [b]) :
              Keeps origin tid child (block (.pipeWritev file bs (count - placed) (written + placed))) := by
            have reason : writeWait file bs (count - placed) (written + placed) =
                .pipeWritev file bs (count - placed) (written + placed) := by
              cases bs with
              | nil => rfl
              | cons b xs =>
                cases xs with
                | nil => exact (many b rfl).elim
                | cons => rfl
            rw [← reason]; intro c last out st ran; exact later st ran
          unfold writeWait at later
          -- `cases stopped` introduced the step's context binders; fold them back into `Keeps`.
          rename_i start finish outcome
          revert start finish outcome
          change Keeps origin tid child _
          repeat' first
            | with_reducible exact later
            | with_reducible apply current
            | with_reducible apply notifyAfterWrite
            | with_reducible apply notifyReaders
            | retry_step
          all_goals exact vector (by assumption)

theorem writePass (file : OpenFileId) (opened : OpenFile) (id : PipeId) (buffers : List UserBuffer)
    (count written : Nat) (fileOk : pipeAt origin.openFiles file = true)
    (total : length buffers = count) (ranges : Ranges buffers) : Keeps origin tid child
    ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.writePass) file opened id buffers count written false) :=
  writePassFor file opened id buffers count written false fileOk total ranges

theorem resumeWrite (file : OpenFileId) (buffers : List UserBuffer) (count written : Nat)
    (pipe : pipeAt origin.openFiles file = true) (total : length buffers = count) (ranges : Ranges buffers) :
    Keeps origin tid child (Pipe.resumeWrite file buffers count written) := by
  unfold Pipe.resumeWrite
  apply Files.WriteActions.KernelKeeps.seq (getPipe file)
  rintro ⟨opened, id⟩
  exact writePass file opened id buffers count written pipe total ranges

end Keeps

theorem resume_pipe_write {k : KernelData} {tid t e f addr n written answers cpu r child}
    (h : HandlerState child k) (sockets : OnlyVsockSockets k) (row : k.task? tid = some t)
    (blocked : t.phase = .blocked e (.pipeWrite f addr n written))
    (ran : Syscalls.run k answers (resume tid) cpu = .ok r) : Facts r.kernel child := by
  apply io_of_body h sockets row blocked _ ran
  intro g body valid chosen
  cases chosen <;> rename_i eq <;> cases eq <;> first | apply Keeps.interruptWrite | apply Keeps.resumeWrite
  · exact valid
  · simp [Write.length]
  · exact .inl (by simp)

theorem resume_pipe_writev {k : KernelData} {tid t e f bs n written answers cpu r child}
    (h : HandlerState child k) (sockets : OnlyVsockSockets k) (row : k.task? tid = some t)
    (blocked : t.phase = .blocked e (.pipeWritev f bs n written))
    (ran : Syscalls.run k answers (resume tid) cpu = .ok r) : Facts r.kernel child := by
  apply io_of_body h sockets row blocked _ ran
  intro g body valid chosen
  simp only [KernelData.taskWaitValid, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at valid
  cases chosen <;> rename_i eq <;> cases eq <;> first | apply Keeps.interruptWrite | apply Keeps.resumeWrite
  · exact valid.1.1.1
  · exact valid.1.2.symm
  · exact .inr valid.2

end ProvableZdr.Gate.Proof.Procs.Retry
