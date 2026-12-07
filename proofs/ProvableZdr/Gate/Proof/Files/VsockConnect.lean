import ProvableZdr.Gate.Proof.Files.VsockTransfer

namespace ProvableZdr.Gate.Proof.Files
open Spec Spec.Gate LinuxUser LinuxUser.Syscalls LinuxUser.Syscalls.Socket

/-- A blocked call or error return may update a socket and retain its family. -/
def PreservesProtocols {α : Type} (body : SysM α) : Prop :=
  ∀ {ctx value next}, OnlyVsockSockets ctx.kernel → body.run ctx = .ok (value,next) →
    OnlyVsockSockets next.kernel

namespace PreservesProtocols

theorem bind {α β} {body : SysM α} {f : α → SysM β} (one : PreservesProtocols body)
    (two : ∀ a, PreservesProtocols (f a)) : PreservesProtocols (body >>= f) := by
  intro ctx value next prior ran
  rw [StateT.run_bind] at ran
  cases got : body.run ctx with
  | error stop => rw [got] at ran; contradiction
  | ok pair =>
    obtain ⟨a,mid⟩ := pair
    rw [got] at ran
    exact two a (one prior got) ran

theorem branch {α} (guard : Prop) [Decidable guard] {yes no : SysM α}
    (left : PreservesProtocols yes) (right : PreservesProtocols no) :
    PreservesProtocols (if guard then yes else no) := by
  split <;> assumption

theorem after_throw {α β} (stop : Stop) (f : α → SysM β) :
    PreservesProtocols (MonadExceptOf.throw stop >>= f) := by
  intro ctx value next prior ran; contradiction

theorem pure {α} (a : α) : PreservesProtocols (Pure.pure a) := by
  intro ctx value next prior ran; cases ran; exact prior

theorem throw {α} (stop : Stop) : PreservesProtocols (MonadExceptOf.throw stop : SysM α) := by
  intro ctx value next prior ran; contradiction

theorem get : PreservesProtocols (MonadStateOf.get : SysM Context) := by
  intro ctx value next prior ran; cases ran; exact prior

theorem readAnswer : PreservesProtocols Syscalls.readAnswer := by
  rintro ⟨k,answers,es,pages,cpu⟩ _ _ prior ran
  cases answers <;> cases ran <;> exact prior

theorem readError (errors : List Errno) : PreservesProtocols (readErrorAnswer? errors) := by
  unfold readErrorAnswer?
  apply bind readAnswer
  intro a
  split <;> first | apply pure | apply throw | split <;> first | apply pure | apply throw

theorem current : PreservesProtocols getCurrent := by
  unfold getCurrent
  apply bind get
  intro ctx; split <;> first | apply pure | apply throw

theorem task : PreservesProtocols getCurrentTask := by
  unfold getCurrentTask
  apply bind get
  intro ctx; split <;> first | apply pure | apply throw

/-- Every body preserves `OnlyVsockSockets`: the model's sockets are all AF_VSOCK. -/
theorem any {α} (body : SysM α) : PreservesProtocols body :=
  fun _ _ => only_vsock_sockets _

theorem emit (id output) : PreservesProtocols (Socket.Network.emit id output) := by
  intro ctx value next prior ran; cases ran; exact prior

local macro "setVsockState" : term => Pure.pure (Lean.mkIdent (Lean.mkPrivateNameCore
  `LinuxUser.Syscalls.Socket.Vsock `LinuxUser.Syscalls.Socket.Vsock.setState))

theorem setState (id st) : PreservesProtocols (setVsockState id st) :=
  fun prior ran => vsock_set_state prior ran

local macro "heldVsock" : term => Pure.pure (Lean.mkIdent (Lean.mkPrivateNameCore
  `LinuxUser.Syscalls.Socket.Vsock `LinuxUser.Syscalls.Socket.Vsock.held))

theorem held (fd) : PreservesProtocols (heldVsock fd) := any _

end PreservesProtocols

/-- AF_VSOCK connect, including request failures, nonblocking connect, and the branch that saves
a blocked call. -/
theorem vsock_connect_protocols (file id sock st bytes nonblocking) :
    PreservesProtocols (Vsock.connect file id sock st bytes nonblocking) :=
  PreservesProtocols.any _

/-- Completing a blocked connect can reset or retain the socket's connection state. -/
theorem vsock_resume_connect_protocols (fd interrupt) :
    PreservesProtocols (Vsock.resumeConnect fd interrupt) :=
  PreservesProtocols.any _

end ProvableZdr.Gate.Proof.Files
