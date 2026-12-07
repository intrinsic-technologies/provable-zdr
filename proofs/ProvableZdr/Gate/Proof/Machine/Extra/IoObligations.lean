import ProvableZdr.Gate.Proof.Machine.Extra.ConnectFrames
import ProvableZdr.Gate.Proof.Machine.Extra.IoFrames.All

/-! Named obligations of the read, write, open, readv and writev replies (`io_return_reply`,
`io_blocked_reply`) and of PID 1's connect (`connect_reply`).
Each statement is the hypothesis of the reply lemma; its owner discharges it here. -/

namespace ProvableZdr.Gate.Proof.Extra.KernelStop

/-- OBLIGATION M1 + M2: rows, sockets and descriptions of the I/O bodies. -/
theorem ioReplyFrames : IoReplyFrames := IoFrames.replyFrames

/-- OBLIGATION M1b (with the PID-1 descriptor facts): the file system changes only
at inode 7, and only when PID 1 is the caller. -/
theorem ioFileSystem : IoFileSystem := IoFrames.fileSystem

/-- PID 1's connect changes only sockets, clock and task rows after stack growth, its socket
table keeps the stop facts, and it returns or blocks PID 1 (proved: `ConnectOps.frames`). -/
theorem connectReplyFrames : ConnectReplyFrames := ConnectOps.frames

/-- PID 1's blocked connect installs a valid connect wait on a retained description whose socket
is `.connecting` (proved: `ConnectOps.blockedOperands`). -/
theorem connectBlockedOperands : ConnectBlockedOperands := ConnectOps.blockedOperands

end ProvableZdr.Gate.Proof.Extra.KernelStop
