import ProvableZdr.Gate.Proof.Machine.Extra.PipeReadRetry

namespace ProvableZdr.Gate.Proof.Extra.KernelStop.ReplyCases
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs Syscalls

open Lean.Parser.Tactic in
local macro "pipe_body " n:ident " at " hyp:locationHyp : tactic =>
  `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore `LinuxUser.Syscalls.Pipe
    (`LinuxUser.Syscalls.Pipe ++ n.getId))) at $hyp:locationHyp)

/-- A first-pass pipe read checks the descriptor's nonblocking flag before it
enters the common read loop. Only the copy into the caller can stop the loop. -/
theorem scalarPipeReadStop {c : Context} {file opened id pipe tid t entry sp b n why}
    (pages : WriterPages c.kernel) (growth : c.failedGrowths ≠ none)
    (live : c.kernel.pipe? id = some pipe) (cur : c.kernel.current = some tid)
    (row : c.kernel.currentTask? = some t) (space : c.kernel.currentSpace? = some sp)
    (parent : t.space = ⟨0⟩) (saved : t.phase = .syscall entry)
    (err : (Pipe.read file opened id b n).run c = .error why) : ReadStop c.kernel c why := by
  let size := min n.toNat Files.maxRwCount
  let bs : List UserBuffer := [⟨b.toNat,size⟩]
  change ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.readIterator)
    file opened id bs size).run c = .error why at err
  pipe_body readIterator at err
  by_cases zero : (size == 0) = true
  · simp only [zero,↓reduceIte,StateT.run_pure] at err
    cases err
  simp only [zero,Bool.false_eq_true,↓reduceIte] at err
  rw [StateT.run_bind,pipe_lookup_run live,except_ok_bind] at err
  dsimp only at err
  simp only [StateT.run_bind,StateT.run_get,pure_bind] at err
  cases empty : pipe.isEmpty <;> cases writers : c.kernel.pipeHasWriter id <;>
    cases nonblock : opened.hasFlag Files.OpenFlags.O_NONBLOCK <;>
    simp only [empty,writers,nonblock,Bool.true_and,Bool.false_and,Bool.and_true,Bool.and_false,
      ↓reduceIte,Bool.false_eq_true,StateT.run_pure] at err
  all_goals first
    | (cases err; done)
    | exact pipe_read_pass_error pages growth live (by simp [empty,writers,nonblock]) cur row space parent saved err

end ProvableZdr.Gate.Proof.Extra.KernelStop.ReplyCases
