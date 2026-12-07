import ProvableZdr.Gate.CryptoBridge.CheckSites

namespace ProvableZdr.Gate.CryptoBridge

set_option maxRecDepth 16384
set_option maxHeartbeats 0

verify_sites aesText 1024 43 as aesGcm_eligible

end ProvableZdr.Gate.CryptoBridge
