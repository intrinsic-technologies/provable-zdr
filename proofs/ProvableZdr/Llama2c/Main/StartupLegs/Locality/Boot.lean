import ProvableZdr.Llama2c.Main.StartupLegs.Locality.Check
import ProvableZdr.Llama2c.Main.StartupLegs.Locality.Walk
import ProvableZdr.Llama2c.Main.Boot
import ProvableZdr.Llama2c.Main.Startup.ConstructorCallback

namespace ProvableZdr.Llama2c.Composition.Startup.Locality

set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

startup_local _start as start
startup_local _start_c as startC
startup_local __libc_start_main as startMain
startup_local libc_start_main_stage2 as stage2
startup_local __libc_start_init as startInit
startup_local _init as initStub
startup_local frame_dummy as dummy
startup_local register_tm_clones as clones

open X86Proofs.VM LinuxUser LinuxUserProofs.VM Llama2c ProvableZdr.Llama2c.Main

theorem bootTable : Table Boot.prefixNames :=
  Table.cons rfl start (Table.cons rfl startC (Table.cons rfl startMain Table.nil))

theorem constructorTable : Table ProvableZdr.Llama2c.Main.Startup.Constructor.names :=
  Table.cons rfl stage2 (Table.cons rfl startInit (Table.cons rfl initStub (Table.cons rfl dummy (Table.cons rfl clones Table.nil))))

end ProvableZdr.Llama2c.Composition.Startup.Locality
