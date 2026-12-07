import ProvableZdr.Gate.Proof.EngineProjection.ReplyStops
import ProvableZdr.Gate.TraceProofs.MunmapReply
import ProvableZdr.Gate.LinuxLemmas.SyscallStops

namespace ProvableZdr.Gate.Proof.EngineProjectionCases
open Spec Spec.Gate ProvableZdr.Gate.FrameProofs LinuxUser LinuxUserProofs LinuxUserProofs.EngineProjection
open LinuxUser.Syscalls LinuxUser.Syscalls.Memory
open Extra.EngineReplay LinuxUserProofs.VM

theorem pendingSite {h s w tid} (inv : Invariant installed h s w) (image : EngineAt s tid)
    (call : KernelData.PendingSyscall s.external tid) :
    StartupCall.Pending s tid call.task call.entry := by
  have src := inv.sourceFacts
  obtain ⟨selected,row,phase⟩ := pendingSyscall_lookup call
  obtain ⟨_,procs⟩ := src.machine.procs
  exact ⟨selected,row,phase,src.machine.seccomp _ _ row,pendingSignalQuiet inv src image call,
    src.machine.childCalls.refresh procs.tasks row,src.machine.pid1.noKvm⟩

theorem pendingSpace {s tid} (image : EngineAt s tid) (call : KernelData.PendingSyscall s.external tid) :
    s.external.currentSpace? = some (LinuxUserProofs.Memory.space s.external) := by
  obtain ⟨sel,row,_⟩ := pendingSyscall_lookup call
  cases sp : s.external.space? call.task.space with
  | none => simp [EngineAt,row,sp] at image
  | some space => simp [LinuxUserProofs.Memory.space,KernelData.currentSpace?,KernelData.currentTask?,sel,row,sp]

theorem pendingResult {h s w tid} (inv : Invariant installed h s w)
    (call : KernelData.PendingSyscall s.external tid) (pending : s.external.pendingSyscall? tid = some call)
    (answers : List Answer) :
    Engine.step P s (.reply answers) =
      match Syscalls.execute s.external (Engine.syscallNumber call.entry.context)
        (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) with
      | .error err => .ofStop (.syscall (Engine.syscallNumber call.entry.context).toNat) err
      | .ok r => Engine.completeSyscall P s tid r := by
  obtain ⟨sel,row,_⟩ := pendingSyscall_lookup call
  simp [Engine.step,sel,pending,Engine.replySyscall,Engine.seccompVerdict,inv.sourceFacts.machine.seccomp _ _ row]
  cases Syscalls.execute s.external (Engine.syscallNumber call.entry.context) (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) <;> rfl

private theorem ordinaryUnmap {k sp args} (ch : Munmap.Choice sp args) :
    Errno.restartCode? (Munmap.effect k (LinuxUserProofs.Memory.spaceId k) args ch).value = none := by
  cases ch with
  | released => simp only [Munmap.effect]; split <;> rfl
  | failed err allowed =>
    simp only [Munmap.effect]
    split
    · next valid =>
      have accepted : Munmap.failureErrnos.contains err = true := by
        simp only [Munmap.mayFailWith,valid,Bool.not_true,Bool.false_or,Bool.and_eq_true] at allowed
        exact allowed.1
      have member := List.contains_iff_mem.mp accepted
      simp only [Munmap.failureErrnos,List.mem_cons,List.not_mem_nil,or_false] at member
      rcases member with rfl | rfl | rfl <;> rfl
    · rfl

/-- Every munmap packet is quiet, including an unrecognised or surplus answer.
The engine address space and the absence of KVM rule out the kernel's two state errors.
lean-x86 stops at a gap (`Munmap.taggedAddress`) before reading the packet when the
arguments are valid only without their tag bits; `untagged` excludes that call. -/
theorem munmapSafe {h s w tid answers} (inv : Invariant installed h s w)
    (image : EngineAt s tid) (call : KernelData.PendingSyscall s.external tid)
    (pending : s.external.pendingSyscall? tid = some call)
    (number : Engine.syscallNumber call.entry.context = Munmap.number)
    (untagged : Munmap.validOnlyUntagged (Munmap.Arguments.decode (Engine.syscallArguments call.entry.context)) = false) :
    Quiet.SafeResult (Engine.step P s (.reply answers)) := by
  let raw := Engine.syscallArguments call.entry.context
  let args := Munmap.Arguments.decode raw
  have site := pendingSite inv image call
  have vm := pendingSpace image call
  have apic := (privconst% ProvableZdr.Gate.TraceProofs.MunmapReply ProvableZdr.Gate.FrameProofs.unmap_apic) site.kvm args
  have dispatch := (privconst% ProvableZdr.Gate.TraceProofs.MunmapReply ProvableZdr.Gate.FrameProofs.unmap_dispatch) site raw answers
  rw [pendingResult inv call pending,number]
  change Quiet.SafeResult (match Syscalls.execute s.external Munmap.number raw answers profileCpu with
    | .error err => .ofStop (.syscall Munmap.number.toNat) err
    | .ok r => Engine.completeSyscall P s tid r)
  rw [dispatch]
  generalize hr : Syscalls.run s.external answers (Munmap.execute args) profileCpu = res
  cases res with
  | error err =>
    cases err with
    | input => trivial
    | environment => rfl
    | unsupported => exact (ProvableZdr.Gate.LinuxLemmas.SyscallStops.munmap_run_not_unsupported _ _ _ apic untagged hr).elim
    | gap why => exact (ProvableZdr.Gate.LinuxLemmas.SyscallStops.munmap_run_not_gap _ _ _ apic untagged why hr).elim
    | invariant why => exact (ProvableZdr.Gate.LinuxLemmas.SyscallStops.munmap_run_not_invariant _ _ _ apic untagged vm why hr).elim
  | ok r =>
    obtain ⟨ch,packet⟩ := LinuxUserProofs.Syscalls.munmap_run_success _ _ _ apic untagged r hr
    have run := LinuxUserProofs.Syscalls.munmap_run_answers (cpu := profileCpu) _ args ch apic untagged vm
    rw [packet] at hr
    cases Except.ok.inj (hr.symm.trans run)
    have outcome := (privconst% ProvableZdr.Gate.TraceProofs.MunmapReply ProvableZdr.Gate.FrameProofs.unmap_reply) site
      ((maskedSyscallNumber call.entry).trans number) rfl untagged ch packet vm
      (Quiet.areasKept_of_source inv.sourceFacts.machine.childCalls.rseq _)
    apply (privconst% ProvableZdr.Gate.Proof.Machine.Extra.ReplySafe ProvableZdr.Gate.Proof.replySafe.direct_safe)
      inv.sourceFacts.machine.childCalls.rseq
    obtain ⟨ref,atRef,task,_⟩ := pendingSyscall?_of outcome.current outcome.found outcome.pending
    exact ⟨ordinaryUnmap ch,ref,atRef,task ▸ outcome.quiet,task ▸ outcome.refresh⟩

end ProvableZdr.Gate.Proof.EngineProjectionCases
