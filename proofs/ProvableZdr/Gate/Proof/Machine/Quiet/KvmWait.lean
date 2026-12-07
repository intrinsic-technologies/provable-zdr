import ProvableZdr.Gate.Proof.Machine.Quiet.CounterWaits

namespace ProvableZdr.Gate.Proof.Quiet.Retry
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUser.Syscalls Files.WriteActions Counter
open scoped Counter

local macro "unfold_hidden " mod:ident decl:ident : tactic =>
  `(tactic| unfold $(Lean.mkIdent (Lean.mkPrivateNameCore mod.getId.eraseMacroScopes decl.getId.eraseMacroScopes)))

private theorem kvmResume (base : KernelData) (tid : Tid) (task : Task) (entry : SyscallEntry) (id : KvmVcpuId) :
    Keeps base (Kvm.resume tid task entry id) := by
  have hws (k sp addr bytes u)
      (ok : (privconst% LinuxUser.Kvm.Ioctl LinuxUser.Kvm.writeSpace) k sp addr bytes = some u) :
      u.ttys = k.ttys := by
    revert ok
    unfold_hidden LinuxUser.Kvm.Ioctl LinuxUser.Kvm.writeSpace
    intro ok
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at ok
    obtain ⟨_, _, _, _, rfl⟩ := ok
    change (k.copyFilePages sp addr bytes.length).ttys = k.ttys
    exact memory_ttys (Procs.MemoryFrame.pages k sp addr bytes.length)
  have hgs (vm addr bytes) : Keeps base (Kvm.applyGuestStore tid vm addr bytes) := by
    intro c last v old ran
    unfold Kvm.applyGuestStore at ran
    dsimp only at ran
    split at ran
    · obtain ⟨_,_,bad,_⟩ := run_bind_ok ran; cases bad
    · have next := Transfers.run_get_bind ran
      try dsimp only at next
      split at next
      · obtain ⟨_,_,bad,_⟩ := run_bind_ok next; cases bad
      · split at next
        · obtain ⟨_,_,set,modified⟩ := run_bind_ok next
          cases set; cases modified
          exact (hws _ _ _ _ _ (by assumption)).trans old
        · cases next
  have hsig (w) : Keeps base ((privconst% LinuxUser.Kvm.Ioctl LinuxUser.Kvm.applyIoeventfdSignal) w) := by
    unfold_hidden LinuxUser.Kvm.Ioctl LinuxUser.Kvm.applyIoeventfdSignal
    apply Counter.update
    intro k
    unfold KernelData.signalEventfd
    dsimp +zetaHave only
    repeat first | rfl | exact (privconst% ProvableZdr.Gate.Proof.Machine.Quiet.CounterWaits ProvableZdr.Gate.Proof.Quiet.Retry.Counter.raise) _ _ _ _ | split
  have hrem (vmId sp addr) : Keeps base ((privconst% LinuxUser.Kvm.Ioctl LinuxUser.Kvm.removeApicAccess) vmId sp addr) := by
    rintro _ _ _ h ⟨⟩; exact h
  have hrr (vcpu) : Keeps base ((privconst% LinuxUser.Kvm.Ioctl LinuxUser.Kvm.readRun) vcpu) := by
    unfold_hidden LinuxUser.Kvm.Ioctl LinuxUser.Kvm.readRun
    repeat' counter_step
  have hwr (vcpu bs) : Keeps base ((privconst% LinuxUser.Kvm.Ioctl LinuxUser.Kvm.writeRun) vcpu bs) := by
    unfold_hidden LinuxUser.Kvm.Ioctl LinuxUser.Kvm.writeRun
    rintro _ _ _ h ⟨⟩; exact h
  have hcomp (vcpu c) : Keeps base ((privconst% LinuxUser.Kvm.Ioctl LinuxUser.Kvm.complete) vcpu c) := by
    unfold_hidden LinuxUser.Kvm.Ioctl LinuxUser.Kvm.complete
    repeat' first | with_reducible apply hrr | with_reducible apply hwr | counter_step
  have hwake (vcpu w) : Keeps base ((privconst% LinuxUser.Kvm.Ioctl LinuxUser.Kvm.wakeFromInitWait) id vcpu w) := by
    unfold_hidden LinuxUser.Kvm.Ioctl LinuxUser.Kvm.wakeFromInitWait
    repeat' first | with_reducible apply hrr | with_reducible apply hwr | counter_step
  have himg (m f) : Keeps base ((privconst% LinuxUser.Kvm.Ioctl LinuxUser.Kvm.Run.readImage) m f) := by
    unfold_hidden LinuxUser.Kvm.Ioctl LinuxUser.Kvm.Run.readImage
    repeat' counter_step
  have hiw (s) : Keeps base (Kvm.Run.InitWake.read s) := by
    unfold Kvm.Run.InitWake.read
    repeat' first | with_reducible apply himg | counter_step
  have hcompl : Keeps base Kvm.Run.Completion.read := by
    unfold Kvm.Run.Completion.read
    repeat' first | with_reducible apply himg | counter_step
  have hgsr : Keeps base Kvm.Run.GuestStore.read := by
    unfold Kvm.Run.GuestStore.read; repeat' counter_step
  have hioev (vm) : Keeps base (Kvm.Run.IoeventfdSignal.read vm) := by
    unfold Kvm.Run.IoeventfdSignal.read; repeat' counter_step
  have hpeek (n) : Keeps base (LinuxUser.Syscalls.peekAnswers n) := by
    unfold LinuxUser.Syscalls.peekAnswers; repeat' counter_step
  have hrc (vm) : Keeps base (Kvm.Run.ResumeChoice.read vm) := by
    unfold Kvm.Run.ResumeChoice.read
    repeat' first
      | with_reducible apply hpeek
      | with_reducible apply himg
      | with_reducible exact hcompl
      | with_reducible exact hgsr
      | with_reducible apply hioev
      | counter_step
  have hapic : Keeps base Kvm.Run.ApicAccessChoice.read := by
    unfold Kvm.Run.ApicAccessChoice.read; repeat' counter_step
  unfold Kvm.resume
  repeat' first
    | with_reducible apply hgs
    | with_reducible apply hsig
    | with_reducible apply hrem
    | with_reducible apply hcomp
    | with_reducible apply hwake
    | with_reducible apply hiw
    | with_reducible apply hrc
    | with_reducible exact hapic
    | counter_step

/-- `KVM_RUN` is the only driver wait (`DriverWait.kvmRun`, `DriverWait.operations`). -/
theorem kvmFrames (tid t e w) : WaitFrames TtyKept tid t e (.driver w) := by
  cases w with
  | kvmRun id =>
  refine ⟨Counter.act (fun b => kvmResume b tid t e id), ?_, ?_⟩
  · intro op h; cases h
  · rintro out _ _ _ ⟨⟩; exact .refl _

end ProvableZdr.Gate.Proof.Quiet.Retry
