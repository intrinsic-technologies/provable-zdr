import ProvableZdr.Gate.Proof.Machine.Extra.WaitInstall
import ProvableZdr.Gate.Proof.Machine.Fields.ProcsRetryWrite
import ProvableZdr.Gate.Contracts.Reply.PipeWrite

namespace ProvableZdr.Gate.Proof.Extra.KernelStop
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls Contracts.Attempt
open Procs.Retry.Write

/-- A suspended scalar write retains its open description and one contiguous buffer. -/
def ScalarPipeWriter (file : OpenFileId) (w : Wait) : Prop :=
  ∃ addr count written, w = .pipeWrite file addr count written

private abbrev Acc := List UserBuffer × LinuxUser.Pipe × Nat × Option Errno

private structure Fits (count : Nat) (acc : Acc) (budget : Nat) : Prop where
  short : acc.1.length ≤ 1
  total : length acc.1 = count - acc.2.2.1
  bound : acc.2.2.1 + budget ≤ count

private theorem Fits.stay {count bs pipe placed stopped size rest}
    (fit : Fits count (bs,pipe,placed,stopped) (size + rest))
    (p : LinuxUser.Pipe) (err : Option Errno) (n : Nat) (le : n ≤ size + rest) :
    Fits count (bs,p,placed,err) n :=
  ⟨fit.short, fit.total, Nat.le_trans (Nat.add_le_add_left le _) fit.bound⟩

private theorem Fits.move {count bs pipe placed stopped size rest}
    (fit : Fits count (bs,pipe,placed,stopped) (size + rest)) (p : LinuxUser.Pipe) (err : Option Errno) :
    Fits count (Files.advanceBuffers bs size,p,placed + size,err) rest := by
  refine ⟨?_, ?_, by simpa only [Nat.add_assoc] using fit.bound⟩
  · have short : bs.length ≤ 1 := fit.short
    cases bs with
    | nil => simp [Files.advanceBuffers]
    | cons b tail =>
      have empty : tail = [] := List.length_eq_zero_iff.mp (by simp only [List.length_cons] at short; omega)
      subst tail
      dsimp only
      unfold Files.advanceBuffers
      split <;> simp [Files.advanceBuffers]
  · dsimp only
    rw [advance_length, fit.total, Nat.sub_sub]

private theorem Fits.singleton {count bs pipe placed stopped} (fit : Fits count (bs,pipe,placed,stopped) 0)
    (unfinished : placed ≠ count) : ∃ buf, bs = [buf] := by
  have bound : placed ≤ count := fit.bound
  have total : length bs = count - placed := fit.total
  have short : bs.length ≤ 1 := fit.short
  cases bs with
  | nil => simp [length] at total; omega
  | cons b tail => cases tail <;> simp_all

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
  | with_reducible refine produces_bind (fun _ => ?_)
  | split))

local macro "wait_step" : tactic => `(tactic| first
  | with_reducible apply WaitInstalled.impossible (BlockEntry.NeverBlocks.returns _)
  | with_reducible apply WaitInstalled.impossible (BlockEntry.NeverBlocks.throws _)
  | exact WaitInstalled.impossible (show BlockEntry.NeverBlocks (pure .exits) by rintro _ _ ⟨⟩)
  | with_reducible refine WaitInstalled.ite _ _ _ (fun _ => ?_) (fun _ => ?_)
  | with_reducible refine WaitInstalled.bind (fun _ => ?_)
  | split)

/-- The writer parks only a blocking pipe and preserves the sum of the
completed and remaining bytes from the first pass. -/
def AccountedWriter (file : OpenFileId) (opened : OpenFile) (total : Nat) (wait : Wait) : Prop :=
  ∃ addr n doneBytes, wait = .pipeWrite file addr n doneBytes ∧
    opened.hasFlag Files.OpenFlags.O_NONBLOCK = false ∧ doneBytes + n = total

set_option maxHeartbeats 1500000 in
private theorem accountedPass (file opened id) (buf : UserBuffer) (written first) :
    WaitInstalled (AccountedWriter file opened (written + buf.length)) (WritePass file opened id [buf] buf.length written first) := by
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
    apply loop_installs (Fits buf.length)
    · refine ⟨by simp, by simp [length], ?_⟩
      simpa only [List.zipIdx_map_fst, Nat.zero_add] using chunks_bound_of_pass pipe buf.length first
    · rintro ⟨size,idx⟩ ⟨bs,p,placed,stopped⟩ rest fit
      dsimp only
      repeat' buffer_step
      all_goals first | exact Fits.move fit _ _ | exact Fits.stay fit _ _ _ (by omega)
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
          change WaitInstalled (AccountedWriter file opened (written + buf.length)) _
          repeat' wait_step
        · have small : placed ≤ buf.length := fit.bound
          obtain ⟨b,rfl⟩ := fit.singleton eq
          simp only [beq_eq_false_iff_ne.mpr eq,Bool.false_eq_true,ite_false]
          rename_i initial final
          revert initial final
          change WaitInstalled (AccountedWriter file opened (written + buf.length)) _
          repeat' first
            | (rintro _ _ ⟨⟩; done)
            | (apply WaitInstalled.block
               exact ⟨_,_,_,rfl,by simpa using ‹¬ opened.hasFlag Files.OpenFlags.O_NONBLOCK = true›,by omega⟩)
            | wait_step

private theorem scalarPass (file opened id) (buf : UserBuffer) (written first) :
    WaitInstalled (ScalarPipeWriter file) (WritePass file opened id [buf] buf.length written first) :=
  WaitInstalled.widen (accountedPass file opened id buf written first) fun _ ⟨addr,n,doneBytes,eq,_,_⟩ =>
    ⟨addr,n,doneBytes,eq⟩

theorem scalar_pipe_write_accounted (file opened id addr count) :
    WaitInstalled (AccountedWriter file opened (min count.toNat Files.maxRwCount))
      (Pipe.write file opened id addr count) := by
  unfold Pipe.write
  apply WaitInstalled.ite
  · intro _; exact WaitInstalled.impossible (BlockEntry.NeverBlocks.returns _)
  · intro _ ctx last ran
    simpa only [Nat.zero_add] using accountedPass file opened id
      ⟨addr.toNat,min count.toNat Files.maxRwCount⟩ 0 true ran

/-- A scalar write starts with one buffer. If it blocks after writing a prefix,
the unconsumed suffix still fits in that buffer. -/
theorem scalar_pipe_write_formed (file opened id addr count) :
    WaitInstalled (ScalarPipeWriter file) (Pipe.write file opened id addr count) := by
  unfold Pipe.write
  apply WaitInstalled.ite
  · intro _; exact WaitInstalled.impossible (BlockEntry.NeverBlocks.returns _)
  · intro _; exact scalarPass file opened id _ 0 true

end ProvableZdr.Gate.Proof.Extra.KernelStop
