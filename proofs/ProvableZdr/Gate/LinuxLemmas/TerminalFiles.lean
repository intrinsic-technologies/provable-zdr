import LinuxUser.KernelState

/-!
# `TerminalFilesQuiet` holds on every state (lean-x86)

In lean-x86, every socket is AF_VSOCK (`Socket.ProtocolState` has only the
`.vsock` constructor), so no file-table descriptor can refer to a TCP socket and
`releaseDeparted_terminal` no longer requires a TCP-free premise.

This module defines `TerminalFilesQuiet` as `True` with the matching binder signature for gate
statements that carry it.
-/

namespace LinuxUserProofs.VM

open LinuxUser

/-- Vacuously true in lean-x86: every socket is AF_VSOCK, so no descriptor refers to a
TCP endpoint. -/
abbrev TerminalFilesQuiet (k : KernelData) (id : FileTableId) : Prop := True

end LinuxUserProofs.VM
