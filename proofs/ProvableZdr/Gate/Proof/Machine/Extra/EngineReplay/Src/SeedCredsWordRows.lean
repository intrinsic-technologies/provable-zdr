import ProvableZdr.Gate.Proof.Sub.Kept.ConfigRows

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay.Src.SeedCreds.CredentialConfig
open Sub.Kept

/-- After the indicated CONFIG store, PID 1 follows the same spans to the fork as
for CONFIG.engine. Its first live boot instruction is the one after this store. -/
def row (store next addr : Nat) : Row where
  anchors := [⟨store,store,[]⟩]
  live := ⟨next,0x400b56,[]⟩ :: engineRow.live.tail
  bytes := [(addr,addr+8)]

end ProvableZdr.Gate.Proof.Extra.EngineReplay.Src.SeedCreds.CredentialConfig
