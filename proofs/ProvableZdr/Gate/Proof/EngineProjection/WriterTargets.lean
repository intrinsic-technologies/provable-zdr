import ProvableZdr.Gate.Proof.EngineProjection.WriterAlloc
import ProvableZdr.Gate.Proof.Machine.KernelFrame.Reply

namespace ProvableZdr.Gate.Proof.EngineProjectionCases
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs

/-- Duplication can release a description. Every surviving description retains its target. -/
private theorem device_files {k u : KernelData} {nr a} (net : OnlyVsockSockets k)
    (number : nr = 33 ∨ nr = 158) (device : KernelFrame.Device nr a k u) : FilesKept k u := by
  obtain ⟨before,after_,growth,body,tail⟩ := device
  have sockets : OnlyVsockSockets before := growth.induct_state net (by
    intro k id addr n region hit safe
    unfold StackGrowth.grow
    split <;> exact safe)
  refine growth.quiet.files.trans (FilesKept.trans ?_ tail.files)
  cases body with
  | dup edit =>
    rcases edit with rfl | ⟨table,caller,d,_,_,_,placed | ⟨fd,es,released⟩⟩
    · exact .refl _
    · subst after_
      exact .of_eq rfl
    · exact (FilesKept.of_eq (k := before) (u := before.modifyFileTable caller.fileTable _) rfl).trans
        (Quiet.releaseChecked (by exact fun id sock h => sockets id sock h) released).files
  | arch edit =>
    rcases edit with handled | ⟨tid,t,entry,_,_,rfl⟩
    · exact handled.replied.files
    · exact .of_eq rfl
  | socket _ => rcases number with h | h <;> contradiction
  | pipe _ => rcases number with h | h <;> contradiction

private theorem fork_openFiles {k u : KernelData} (frame : ForkRows.Frame k u) : u.openFiles = k.openFiles := by
  cases frame with
  | unchanged => rfl
  | allocated _ _ _ resources _ => exact resources.2.1

theorem handler_pipeTargets {s : KernelState} {actor answers r} (mi : MachineInv s)
    (call : KernelData.PendingSyscall s.external actor)
    (ran : Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r) :
    PipeTargets s.external r.kernel := by
  let nr := Engine.syscallNumber call.entry.context
  intro id f g p was target now
  have atNumber {i : BitVec 64} (eq : nr = i) : Syscalls.execute s.external i
      (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .ok r := by
    rw [← eq]
    exact ran
  have number : nr.toNat ∈ childReplyNumbers := KernelFrame.pending_census mi call
  rcases child_reply_census_split _ number with closed | device | special
  · have ready := Files.DeliveryReady.of_process mi.pid1.pid1Process mi.defaultActions
    exact pipeTargets_of_filesKept (Handlers.closed ready mi.sockets (KernelFrame.callerTargets mi call)
      (KernelFrame.ioctlSite mi call) closed ran).1.replied.files was target now
  · have frame := (KernelFrame.devices device ran).1
    simp only [fieldReplyNumbers, List.mem_cons, List.not_mem_nil, or_false] at device
    rcases device with dup | socket | arch | pipe
    · exact pipeTargets_of_filesKept (device_files mi.sockets (.inl (BitVec.eq_of_toNat_eq dup)) frame) was target now
    · exact socket_pipeTargets mi (atNumber (BitVec.eq_of_toNat_eq socket)) was target now
    · exact pipeTargets_of_filesKept (device_files mi.sockets (.inr (BitVec.eq_of_toNat_eq arch)) frame) was target now
    · exact pipe2_pipeTargets mi call (atNumber (BitVec.eq_of_toNat_eq pipe)) was target now
  · simp only [openReplyNumbers, List.mem_cons, List.not_mem_nil, or_false] at special
    rcases special with opened | fork | exec | exitGroup
    · exact open_pipeTargets mi (atNumber (BitVec.eq_of_toNat_eq opened)) was target now
    · rw [fork_openFiles (ForkRows.pending mi call (BitVec.eq_of_toNat_eq fork) ran).1, was] at now
      cases now
      exact target
    · exact pipeTargets_of_filesKept (KernelFrame.childExecveFiles mi call (BitVec.eq_of_toNat_eq exec) ran).1.2.2 was target now
    · exact pipeTargets_of_filesKept (KernelFrame.childExitGroupDeparts mi call (BitVec.eq_of_toNat_eq exitGroup) ran).1.files was target now

end ProvableZdr.Gate.Proof.EngineProjectionCases
