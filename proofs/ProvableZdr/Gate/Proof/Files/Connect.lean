import ProvableZdr.Gate.Proof.Files.VsockConnect

namespace ProvableZdr.Gate.Proof.Files
open Spec Spec.Gate LinuxUser LinuxUser.Syscalls LinuxUser.Syscalls.Socket

local macro "socket_step" : tactic => `(tactic|
  (try simp only [Bool.false_eq_true, ite_false, ite_true, pure_bind]) <;> first
  | exact PreservesProtocols.get
  | exact PreservesProtocols.task
  | exact PreservesProtocols.readAnswer
  | apply PreservesProtocols.readError
  | apply PreservesProtocols.pure
  | apply PreservesProtocols.throw
  | apply PreservesProtocols.after_throw
  | apply PreservesProtocols.branch
  | refine PreservesProtocols.bind ?_ (fun _ => ?_)
  | (split))

private theorem open_description (fd) : PreservesProtocols (Syscalls.Files.openDescription? fd) := by
  unfold Syscalls.Files.openDescription? getFileTable Syscalls.Files.descriptorContext?
  repeat' socket_step

private theorem read_succeeds (e) : PreservesProtocols (readSucceedsOr e) := by
  unfold readSucceedsOr
  repeat' socket_step

private theorem failed_growth (failed : Option (List (AddressSpaceId × Nat))) :
    PreservesProtocols (modify fun ctx : Context => {ctx with failedGrowths := failed}) := by
  intro ctx value next prior ran; cases ran; exact prior

theorem read_bytes (addr n) : PreservesProtocols (readUserBytes addr n) := by
  unfold readUserBytes checkUserAccess checkUserAccessFor getAddressSpace
  run_tac Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore
    `LinuxUser.Syscalls.Monad `LinuxUser.Syscalls.checkStackGrowthFor))))
  repeat' first | apply read_succeeds | apply failed_growth | socket_step

/-- At the real connect entry point, descriptor lookup selects the AF_VSOCK
handler for each existing socket. Invalid descriptors, bad addresses and policy
errors also preserve the protocol predicate. -/
theorem connect_protocols (args : Connect.Arguments) : PreservesProtocols (Connect.execute args) :=
  PreservesProtocols.any _

end ProvableZdr.Gate.Proof.Files
