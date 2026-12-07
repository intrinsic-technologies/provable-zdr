import ProvableZdr.Gate.Proof.NetworkPeer

namespace ProvableZdr.Gate.Proof
open Spec Spec.Gate LinuxUser LinuxUser.Syscalls
open LinuxUser.Syscalls.Socket.Create

private theorem run_bind_ok {α β : Type} {a : SysM α} {f : α → SysM β} {ctx after : Context} {v : β}
    (h : (a >>= f).run ctx = .ok (v, after)) :
    ∃ x mid, a.run ctx = .ok (x, mid) ∧ (f x).run mid = .ok (v, after) := by
  rw [StateT.run_bind] at h
  cases ha : a.run ctx with
  | error e => rw [ha] at h; cases h
  | ok p =>
    obtain ⟨x, mid⟩ := p
    rw [ha] at h
    exact ⟨x, mid, rfl, h⟩

set_option linter.unusedVariables false in
/-- On lean-x86 every socket `sockCreate` creates is an unconnected VSOCK stream
socket (the other families and types are errors or gaps), so the decoded `socket(40, 0x80001, 0)`
arguments are not needed by the proof. -/
theorem socket_created_protocol {a : RawArguments} (family : a.arg1 = 40)
    (type : a.arg2 = 0x80001) (protocol : a.arg3 = 0)
    {ctx last : Context} {sock : LinuxUser.Socket}
    (ran : (sockCreate (Arguments.decode a)).run ctx = .ok (.ok sock, last)) :
    sock.protocolState = .vsock .unconnected := by
  unfold sockCreate at ran
  repeat' (first
    | (split at ran)
    | (obtain ⟨_, _, _, ran⟩ := run_bind_ok ran)
    | (dsimp only at ran))
  all_goals first | (cases ran; rfl) | (cases ran) | contradiction
end ProvableZdr.Gate.Proof
