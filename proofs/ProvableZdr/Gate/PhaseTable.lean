import ProvableZdr.Gate.Frozen
import ProvableZdr.Gate.Img.PhaseTargets

namespace ProvableZdr.Gate


def rodataWord (va : Nat) := releaseElf.readLE (0x2a000 + (va - 0x407000)) 8

end ProvableZdr.Gate
