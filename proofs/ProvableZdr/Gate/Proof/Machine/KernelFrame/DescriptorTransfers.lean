import ProvableZdr.Gate.Proof.Machine.ProcessWrite
import ProvableZdr.Gate.Proof.Machine.KernelFrame.ReplyHandlers

namespace ProvableZdr.Gate.Proof.KernelFrame
open Spec Spec.Gate LinuxUser LinuxUserProofs Procs.TransferCall

theorem descriptor_transfer {s : KernelState} {tid answers r} (mi : MachineInv s)
    (call : KernelData.PendingSyscall s.external tid)
    (member : (Engine.syscallNumber call.entry.context).toNat ∈ [0,1,19,20])
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r) :
    DescriptorOps s.external r.kernel := by
  obtain ⟨child, procs⟩ := mi.procs
  have state : State s.external tid child r.kernel := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with n | n | n | n
    · rw [show Engine.syscallNumber call.entry.context = 0 from BitVec.eq_of_toNat_eq n] at ran
      exact readState mi procs call ran
    · rw [show Engine.syscallNumber call.entry.context = 1 from BitVec.eq_of_toNat_eq n] at ran
      exact writeState mi procs call ran
    · rw [show Engine.syscallNumber call.entry.context = 19 from BitVec.eq_of_toNat_eq n] at ran
      exact readvState mi procs call ran
    · rw [show Engine.syscallNumber call.entry.context = 20 from BitVec.eq_of_toNat_eq n] at ran
      exact writevState mi procs call ran
  exact ⟨state.descriptors.entries,
    state.descriptors.alive, state.descriptors.free, state.descriptors.tables⟩

/-- Scalar and vectored I/O preserve open descriptors through copies, file offsets, socket and
pipe updates, blocking, queued signals and fatal signal handling. -/
theorem engine_descriptor_transfer {s : KernelState} {tid answers r} (mi : MachineInv s)
    (call : KernelData.PendingSyscall s.external tid)
    (member : (Engine.syscallNumber call.entry.context).toNat ∈ [0,1,19,20])
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r) (exec : Tid → Prop) :
    EngineDescriptorFrame s r.kernel exec := by
  have ready := Files.DeliveryReady.of_process mi.pid1.pid1Process mi.defaultActions
  have subset : [0,1,19,20] ⊆ closedReplyNumbers := by decide
  have rows := (Handlers.closed ready mi.sockets (callerTargets mi call) (ioctlSite mi call) (subset member) ran).1
  exact (descriptor_transfer mi call member ran).engine rows.replied exec

end ProvableZdr.Gate.Proof.KernelFrame
