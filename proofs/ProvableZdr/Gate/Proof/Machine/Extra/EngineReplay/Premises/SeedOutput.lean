import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.WriteSeedBeforeFork

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay.Premises

/-- PID 1's `pipe2` allocates the stdout pipe with no chunk and no cached page. Nothing writes it or
reads it before the child's exec: the child's setup calls and PID 1's fork-to-exec calls leave the
pipe's queue alone. -/
theorem seedOutput : Src.SeedOutputSrc := Src.seedOutput

end ProvableZdr.Gate.Proof.Extra.EngineReplay.Premises
