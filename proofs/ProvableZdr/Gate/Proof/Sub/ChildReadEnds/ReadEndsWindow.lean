import ProvableZdr.Gate.Proof.Sub.ChildReadEnds.ReadEndsLedger
import ProvableZdr.Gate.Census.Prov.Facts

/-! # The read-end window while the child lives

`NoReaderClose` (`ReadEndsLedger.lean`) over the edges on which the fork's child is outstanding
and still has a task. Such an edge completes a PID-1 `close` only at the three post-fork closes
`0x4037d9`, `0x4037fd`, `0x403821`, whose arguments are the words `SESSION.pipes[0]`, `[3]`, `[5]`
loaded at `0x4037c3`, `0x4037e7`, `0x40380b`. The `Request::cleanup` close (`0x4004c7`) comes only
after its `wait4` has reaped the child.

Three facts, each a separate Prop:
* `Pid1OpenSites.CloseArgs`: every pending `close` of PID 1 was called from one of the
  twelve close sites, with the argument its source gives;
* `ChildCloseSites` (the post-fork region invariant): while the child is outstanding and
  has a task, the call is one of the three post-fork closes;
* `PostForkLoadWords` (the fork-anchored row of the pipe words): the word loaded at
  `0x4037c3`, `0x4037e7` or `0x40380b` names no readable descriptor on the output or the status
  pipe. -/

namespace ProvableZdr.Gate.Proof.Sub.ChildReadEnds
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls
open ProvableZdr.Gate.Proof
open Pid1OpenSites CallSetup

/-! ## The ledger between a load and its close -/

/-- A selected PID 1 has no pending call, so the edge from it completes no descriptor call. -/
theorem fdReply_none_of_selected {e : Edge} (sel : Control.selected e.before) : fdReply e = none := by
  cases hr : fdReply e with
  | none => rfl
  | some c =>
    exfalso
    obtain ⟨b, d, a, es⟩ := e
    cases d with
    | reply answers =>
      simp only [fdReply] at hr
      split at hr
      · obtain ⟨call, _, _⟩ := Option.bind_eq_some_iff.mp hr
        obtain ⟨_, found, phase⟩ := pendingSyscall_lookup call
        have user := sel.2
        rw [found] at user
        simp [phase, Task.Phase.isUser] at user
      · cases hr
    | _ => simp [fdReply] at hr

/-! ## The window -/

end ProvableZdr.Gate.Proof.Sub.ChildReadEnds
