import ProvableZdr.Gate.Proof.Machine.Quiet.TtyWaits

/-! The AF_UNIX and AF_INET wait families and the message-batch continuation
(`Socket.Msghdr.afterResume`/`runBatch`) are gone on lean-x86, and with them this module's
stream, record and batch frames. `Quiet.ttyOutputFrame_of_handlers` now lives in `TtyWaits`; this
module only re-exports it for its importers. -/
