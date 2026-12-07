/- Provenance: vendored with the crypto proofs (see gateway/crypto/). The crypto proofs took it
from the `X86Proofs/` library of lean-x86-proofs (November 2026); it was then ported to the
pinned lean-x86. It differs from the pinned lean-x86-proofs, so it is
kept here, under namespace `AesGcm.CFG` (renamed from the source's `X86Proofs`). Neither source
repository had a licence file. -/
import Lean

register_simp_attr aes_cfg_eval

namespace AesGcm.CFG.CFG

initialize cfgBlockAttr : Lean.TagAttribute ←
  Lean.registerTagAttribute `aes_cfg_block "a definition aes_cfg_eval unfolds to look up and run a block"

end AesGcm.CFG.CFG
