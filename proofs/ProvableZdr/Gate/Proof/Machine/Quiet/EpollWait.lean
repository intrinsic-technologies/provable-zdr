import ProvableZdr.Gate.Proof.Machine.Quiet.CounterWaits

namespace ProvableZdr.Gate.Proof.Quiet.Retry.Polling
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUser.Syscalls Files.WriteActions Counter
open scoped Counter

theorem expiry (base : KernelData) (d : Option Deadline) : Keeps base (Time.readExpiry d) := by
  unfold Time.readExpiry
  cases d <;> first | apply KernelKeeps.stop | apply Counter.drop
  unfold Time.readAtOrAfter
  repeat' counter_step

private theorem scalar (base : KernelData) (n addr value) :
    Keeps base ((privconst% LinuxUser.Syscalls.UserMemory LinuxUser.Syscalls.writeUserScalar) n addr value) :=
  fun h ran => (memory_ttys (Procs.MemoryFrame.of_stores (Procs.MemoryFrame.scalar_edits ran))).trans h

private theorem stateFor (base : KernelData) (id) :
    Keeps base ((privconst% LinuxUser.Syscalls.Epoll LinuxUser.Syscalls.Epoll.stateFor) id) := by
  expandWait LinuxUser.Syscalls.Epoll stateFor
  repeat' counter_step

private theorem setState (base : KernelData) (id st) :
    Keeps base ((privconst% LinuxUser.Syscalls.Epoll LinuxUser.Syscalls.Epoll.setState) id st) := by
  rintro _ _ _ h ⟨⟩
  exact h

private theorem ready (base : KernelData) (id ev) :
    Keeps base ((privconst% LinuxUser.Syscalls.Epoll LinuxUser.Syscalls.Epoll.readiness) id ev) := by
  have file (f ev) : Keeps base ((privconst% LinuxUser.Syscalls.Epoll LinuxUser.Syscalls.Epoll.fileReadiness) f ev) := by
    expandWait LinuxUser.Syscalls.Epoll fileReadiness
    repeat' counter_step
  expandWait LinuxUser.Syscalls.Epoll readiness
  repeat' first | with_reducible apply file | counter_step

private theorem scan (base : KernelData) (w p) :
    Keeps base ((privconst% LinuxUser.Syscalls.Epoll LinuxUser.Syscalls.Epoll.scanStep) w p) := by
  expandWait LinuxUser.Syscalls.Epoll scanStep
  unfold writeUser32 writeUser64
  repeat' first
    | with_reducible apply stateFor
    | with_reducible apply setState
    | with_reducible apply ready
    | with_reducible exact scalar base 4 _ _
    | with_reducible exact scalar base 8 _ _
    | counter_step

theorem epollFrames (tid t e w) : WaitFrames TtyKept tid t e (.epoll w) := by
  have resumeChoice (base : KernelData) : Keeps base Epoll.ResumeChoice.read := by
    unfold Epoll.ResumeChoice.read; repeat' counter_step
  have scanChoice (base : KernelData) : Keeps base Epoll.ScanChoice.read := by
    unfold Epoll.ScanChoice.read; repeat' counter_step
  refine ⟨?_, ?_, ?_⟩
  · apply Counter.act
    intro base
    unfold Epoll.resume
    repeat' first
      | with_reducible apply resumeChoice
      | with_reducible apply scanChoice
      | with_reducible apply scan
      | with_reducible apply stateFor
      | with_reducible apply setState
      | with_reducible apply expiry
      | counter_step
  · intro op h
    cases h
    apply Counter.act
    intro base
    unfold Epoll.interrupt
    repeat' first | with_reducible apply stateFor | counter_step
  · rintro out _ _ _ ⟨⟩; exact .refl _

end ProvableZdr.Gate.Proof.Quiet.Retry.Polling
