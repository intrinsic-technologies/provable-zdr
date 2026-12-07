import ProvableZdr.Llama2c.Main.StartupLegs.Locality.Walk
import ProvableZdr.Llama2c.Main.Startup.StatusScope
import ProvableZdr.Llama2c.Main.StartupLegs.Locality.Check

namespace ProvableZdr.Llama2c.Composition.Startup.Locality

set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

startup_local __init_libc as initLibc
startup_local __init_tls as initTls
startup_local __init_ssp as initSsp
startup_local __copy_tls as copyTls
startup_local memcpy as copy
startup_local __set_thread_area as setThreadArea

theorem initTable : Table ProvableZdr.Llama2c.Main.Startup.Status.Scope.names :=
  Table.cons rfl initLibc (Table.cons rfl initTls (Table.cons rfl initSsp (Table.cons rfl copyTls
    (Table.cons rfl copy (Table.cons rfl setThreadArea Table.nil)))))

end ProvableZdr.Llama2c.Composition.Startup.Locality
