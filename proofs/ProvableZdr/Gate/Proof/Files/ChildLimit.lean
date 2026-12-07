import ProvableZdr.Gate.Proof.Files.CopyPacket

namespace ProvableZdr.Gate.Proof.Files
open Spec Spec.Gate LinuxUser LinuxUser.Syscalls

namespace LimitPacket
local macro "packet" : tactic => `(tactic| (try dsimp only) <;> first
  | with_reducible exact CopyAction.getState
  | with_reducible exact CopyAction.answer
  | with_reducible exact CopyAction.task
  | with_reducible apply CopyAction.ret
  | with_reducible apply CopyAction.stop
  | with_reducible refine CopyAction.seq ?_ (fun _ => ?_)
  | split)

/-- lean-x86: `Choice.read` is public. -/
private theorem choose (args target newRead) : CopyAction (Prlimit64.Choice.read args target newRead) := by
  unfold Prlimit64.Choice.read
  repeat' packet

local macro "from_step" : tactic => `(tactic| (try dsimp only) <;> first
  | with_reducible exact CopyFrom.of_action CopyAction.space
  | with_reducible exact CopyFrom.of_action CopyAction.process
  | with_reducible exact CopyFrom.of_action CopyAction.task
  | with_reducible exact CopyFrom.of_action CopyAction.current
  | with_reducible apply CopyFrom.of_action (CopyAction.ret _)
  | with_reducible apply CopyFrom.of_action (CopyAction.stop _)
  | with_reducible apply CopyFrom.of_action (CopyAction.access ..)
  | with_reducible apply CopyFrom.of_action (CopyAction.shortFault ..)
  | with_reducible apply CopyFrom.of_action (choose ..)
  | with_reducible apply CopyFrom.of_action (CopyAction.required ..)
  | with_reducible refine CopyFrom.getContext _ (fun _ saved => ?_)
  | with_reducible apply CopyFrom.branch
  | with_reducible refine CopyFrom.seq ?_ (fun _ => ?_)
  | split)

private theorem put {k u : KernelData} (frame : CopyFrame k u) : CopyFrom k (setKernel u) := by
  rintro _ _ _ _ ⟨⟩; exact frame

/-- The copy-out stores only `copyToUser`'s result. -/
private theorem write_end {k : KernelData} (address bytes count full) :
    CopyFrom k (writeUserBytesEnd address bytes count full) := by
  unfold writeUserBytesEnd
  repeat' first
    | (apply put; exact CopyFrame.trans (by assumption) (copy_frame (by assumption)))
    | from_step

/-- lean-x86: `storePair` installs the kernel, then copies with
`writeUserBytesWithCount`. -/
private theorem store {k u} (frame : CopyFrame k u) (address pair count) :
    CopyFrom k (Prlimit64.storePair u address pair count) := by
  unfold Prlimit64.storePair writeUserBytesWithCount
  refine CopyFrom.seq (put frame) (fun _ => ?_)
  repeat' first
    | with_reducible apply write_end
    | from_step

private theorem change_limit (k : KernelData) (id : ProcessId) (f : Process → Process) :
    CopyFrame k (k.modifyProcess id f) :=
  ⟨rfl,rfl,fun old => ⟨old.tree,old.cwd,old.opened,old.spaces,old.execs⟩⟩

local macro "saved_frame" : tactic => `(tactic| first
  | assumption
  | exact CopyFrame.trans (by assumption) (change_limit ..))

set_option maxHeartbeats 800000 in
theorem body (args : Prlimit64.Arguments) : CopyAction (Prlimit64.execute args) := by
  intro ctx last val done_
  suffices keeps : CopyFrom ctx.kernel (Prlimit64.execute args) from keeps (.refl _) done_
  unfold Prlimit64.execute
  repeat' first
    | (apply CopyFrom.effect; saved_frame)
    | (apply store; saved_frame)
    | from_step

end LimitPacket

/-- The launch child's limit adjustment may copy a partial old limit back.
Every accepted prlimit64 dispatch preserves the filesystem, sockets and
bounds on file references even when the limit itself has changed. -/
theorem prlimit_dispatch {k raw answers cpu result}
    (ran : Syscalls.execute k 302 raw answers cpu = .ok result) :
    CopyFrame k result.kernel ∧ ∃ v, result.outcome = .returns v :=
  returning_copy (body := fun raw => growingStacks (Prlimit64.execute (Prlimit64.Arguments.decode raw)))
    rfl (CopyAction.growing (LimitPacket.body _)) ran

end ProvableZdr.Gate.Proof.Files
