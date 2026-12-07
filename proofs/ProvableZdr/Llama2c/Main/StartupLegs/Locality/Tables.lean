import ProvableZdr.Llama2c.Main.StartupLegs.Locality.Boot
import ProvableZdr.Llama2c.Main.StartupLegs.Locality.Init
import ProvableZdr.Llama2c.Main.StartupLegs.Locality.Parser
import ProvableZdr.Llama2c.Main.StartupLegs.Locality.Floatscan
import ProvableZdr.Llama2c.Main.StartupLegs.Locality.Decfloat
import ProvableZdr.Llama2c.Main.StartupLegs.Locality.Walk
import ProvableZdr.Llama2c.Main.StartupLegs.Sites

namespace ProvableZdr.Llama2c.Composition.Startup.Locality

open X86Proofs.VM LinuxUser LinuxUserProofs.VM Llama2c ProvableZdr.Llama2c.Main

theorem parserTable : Table parserFns :=
  Table.cons rfl mainBlocks (Table.cons rfl strlen (Table.cons rfl atoi (Table.cons rfl atof (Table.cons rfl strtod
    (Table.cons rfl strtox (Table.cons rfl shlim (Table.cons rfl floatscan (Table.cons rfl decfloat Table.nil))))))))

end ProvableZdr.Llama2c.Composition.Startup.Locality
