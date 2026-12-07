import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.ReplyOutput
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Premises.RecordedSite
import ProvableZdr.Gate.Proof.EngineSafety

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay.Premises

/-- The engine's other allowed calls (read, open, close, lseek, mmap, mprotect, munmap, brk, ioctl,
readv, arch_prctl, set_tid_address) keep the stdout pipe relation: from the H0 site, each kernel
keeps its stdout row. -/
theorem replyOutputKept : Src.ReplyOutputKeptSrc :=
  Src.replyOutputKeptOfH0 Engine.prefixConfined recordedSite

end ProvableZdr.Gate.Proof.Extra.EngineReplay.Premises
