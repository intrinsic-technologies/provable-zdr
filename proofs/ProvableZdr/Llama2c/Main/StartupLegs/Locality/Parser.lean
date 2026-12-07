import ProvableZdr.Llama2c.Main.StartupLegs.Locality.Check

namespace ProvableZdr.Llama2c.Composition.Startup.Locality

set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

startup_local main as mainBlocks
startup_local strlen as strlen
startup_local atoi as atoi
startup_local atof as atof
startup_local strtod as strtod
startup_local strtox as strtox
startup_local __shlim as shlim

end ProvableZdr.Llama2c.Composition.Startup.Locality
