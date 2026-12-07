import ProvableZdr.Gate.Proof.Sub.Port.BootLedger.SocketConnect.ConnectVsock
import ProvableZdr.Gate.Proof.Machine.Extra.ReplySafeCases

namespace ProvableZdr.Gate.Proof.Extra.KernelStop.ReplyCases
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs Syscalls Syscalls.Socket Boot.K2c

private theorem answerQuiet {α : Type} {c : Context} {L : List Errno}
    {f : Option Errno → SysM α} {why : Stop}
    (bad : (readErrorAnswer? L >>= f).run c = .error why)
    (next : ∀ a rest, (f a).run {c with answers := rest} = .error why → Boot.QuietStop why) :
    Boot.QuietStop why := by
  rw [StateT.run_bind] at bad
  rcases Contracts.Wire.error_answer_cases c L with ⟨rest, _, step⟩ | ⟨e, rest, _, _, step⟩ | ⟨e, _, step⟩
  · rw [step] at bad; exact next _ _ bad
  · rw [step] at bad; exact next _ _ bad
  · rw [step] at bad; cases bad; exact .input _

/-- Every stop of `readErrorAnswerOrGap?` is quiet: a rejected reply or the environment gap. -/
private theorem errGapQuiet {E U : List Errno} {g : String} {c : Context} {why : Stop}
    (bad : (readErrorAnswerOrGap? E U g).run c = .error why) : Boot.QuietStop why := by
  unfold readErrorAnswerOrGap? at bad
  rcases connect_bind_error bad with h | ⟨a, c1, -, bad⟩
  · obtain ⟨k, answers, events, failed, cpu⟩ := c
    cases answers <;> cases h <;> exact .input _
  repeat' first
    | (cases bad <;> first | exact .input _ | exact .environment _)
    | (rcases connect_bind_error bad with h | ⟨_, _, _, bad⟩ <;> try cases h)
    | split at bad

theorem freshVsockConnectQuiet {c : Context} {file id sock bytes nb task entry why}
    (cur : c.kernel.current = some pid1) (row : c.kernel.task? pid1 = some task)
    (ph : task.phase = .syscall entry) (quiet : task.signalPending = false)
    (free : (c.kernel.tasks.toList.any fun t =>
      t.2.heldWait == some (.socket (.vsock (.connect file)))) = false)
    (bad : (Vsock.connect file id sock .unconnected bytes nb).run c = .error why) :
    Boot.QuietStop why := by
  have free' : (privconst% LinuxUser.Syscalls.Socket.Vsock LinuxUser.Syscalls.Socket.Vsock.connectWaits)
      c.kernel file = false := free
  unfold Vsock.connect at bad
  try dsimp only at bad
  try simp only [Bool.false_eq_true, ite_false, ↓reduceIte] at bad
  split at bad
  · cases bad
  rcases connect_bind_error bad with h | ⟨g, c0, hg, bad⟩
  · cases h
  cases hg
  rw [free'] at bad
  try simp only [Bool.false_eq_true, ite_false, ↓reduceIte] at bad
  try dsimp only at bad
  split at bad
  case h_2 => cases bad
  rcases connect_bind_error bad with h | ⟨g, c1, hg, bad⟩
  · cases h
  cases hg
  rcases connect_bind_error bad with h | ⟨a, c2, ha, bad⟩
  · exact errGapQuiet h
  rw [errGap_ctx ha] at bad
  split at bad
  · cases bad
  rcases connect_bind_error bad with h | ⟨u, c3, h3, bad⟩
  · rw [setVsock_run] at h; cases h
  rw [setVsock_run] at h3; cases h3
  rcases connect_bind_error bad with h | ⟨u, c4, h4, bad⟩
  · rw [emit_run] at h; cases h
  rw [emit_run] at h4; cases h4
  split at bad
  · cases bad
  rw [await_run (by exact cur) (by exact row) ph quiet] at bad
  cases bad

end ProvableZdr.Gate.Proof.Extra.KernelStop.ReplyCases
