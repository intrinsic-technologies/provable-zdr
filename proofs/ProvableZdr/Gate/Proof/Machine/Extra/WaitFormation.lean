import ProvableZdr.Gate.Proof.Machine.Extra.WaitInstall
import ProvableZdr.Gate.Proof.Machine.Extra.PipeReadRetry

namespace ProvableZdr.Gate.Proof.Extra.KernelStop
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls Contracts.Attempt

/-- Pipe retries reconstruct the scalar row for a singleton buffer and retain the
entire buffer list otherwise. Both first pass and reblock use this same kernel cut. -/
private abbrev readWait (file : OpenFileId) (bs : List UserBuffer) (n : Nat) : Wait :=
  match bs with
  | [b] => .pipeRead file (BitVec.ofNat 64 b.address) n
  | _ => .pipeReadv file bs n

private theorem pipe_pass_installs (file opened id bs n first) :
    WaitInstalled (fun w => w = readWait file bs n)
      ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.readPass) file opened id bs n first) := by
  have blockWait : WaitInstalled (fun w => w = readWait file bs n) (block (readWait file bs n)) :=
    WaitInstalled.block (shape := fun w => w = readWait file bs n) _ rfl
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Pipe `LinuxUser.Syscalls.Pipe.readPass))))
  repeat' (try dsimp only) <;> first
    | exact blockWait
    | with_reducible apply WaitInstalled.impossible (BlockEntry.NeverBlocks.returns _)
    | with_reducible apply WaitInstalled.impossible (BlockEntry.NeverBlocks.throws _)
    | with_reducible refine WaitInstalled.bind (fun _ => ?_)
    | split

/-- Blocking on the first pass of a scalar pipe read stores its caller's buffer
and the capped count, directly from the arguments to read(2). -/
theorem pipe_read_formed {ctx last : Context} {e} (file opened id)
    (nr : Engine.syscallNumber e.context = 0)
    (ran : (Pipe.read file opened id (Engine.syscallArguments e.context).arg2
      (Engine.syscallArguments e.context).arg3).run ctx = .ok (.blocked,last)) :
    ∃ tid task entry wait, last.kernel.current = some tid ∧ last.kernel.task? tid = some task ∧
      task.phase = .blocked entry wait ∧ ParentWaitArgs e wait := by
  let raw := Engine.syscallArguments e.context
  let size := min raw.arg3.toNat Files.maxRwCount
  let bs : List UserBuffer := [⟨raw.arg2.toNat,size⟩]
  have shape : ParentWaitArgs e (readWait file bs size) := by
    refine ⟨nr, ?_, ?_⟩
    · intro b mem
      obtain rfl := List.mem_singleton.mp mem
      refine ⟨0, ?_, ?_⟩ <;> simp [raw,size]
    · show BitVec.ofNat 64 raw.arg2.toNat = raw.arg2
      simp
  have result : WaitInstalled (ParentWaitArgs e)
      ((privconst% LinuxUser.Syscalls.Pipe LinuxUser.Syscalls.Pipe.readIterator) file opened id bs size) := by
    run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
      `LinuxUser.Syscalls.Pipe `LinuxUser.Syscalls.Pipe.readIterator))))
    repeat' (try dsimp only) <;> first
      | exact WaitInstalled.widen (pipe_pass_installs file opened id bs size true) (fun w eq => by subst w; exact shape)
      | with_reducible apply WaitInstalled.impossible (BlockEntry.NeverBlocks.returns _)
      | with_reducible refine WaitInstalled.bind (fun _ => ?_)
      | split
  exact result ran



end ProvableZdr.Gate.Proof.Extra.KernelStop
