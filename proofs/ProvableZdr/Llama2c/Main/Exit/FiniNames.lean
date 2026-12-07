import ProvableZdr.Llama2c.Main.Exit.FunctionCheck

namespace ProvableZdr.Llama2c.Main.Exit.FiniRegion
open X86Proofs.VM

/-- fn_0 is the weak null target. It has no lifted image entry. -/
def count : Sym → Nat
  | "__libc_exit_fini" => 4
  | "__do_global_dtors_aux" => 6
  | "deregister_tm_clones" => 4
  | "_fini" => 1
  | "fn_0" => 1
  | _ => 0

end ProvableZdr.Llama2c.Main.Exit.FiniRegion
