import Crypto.Compat.Frame

namespace Crypto.Compat
open X86 X86.Machine X86.UserProcess X86Proofs

/-- A component agreement on a RAM range preserves each byte lookup in that range. -/
theorem ram_agrees_byte {s t : RamState} {p : BitVec 64} {n : Nat}
    (frame : (Component.mem p n).Agrees s t) (i : Nat) (hi : i < n) :
    t.external[p + BitVec.ofNat 64 i]? = s.external[p + BitVec.ofNat 64 i]? := by
  simpa only [physical_read_ram] using frame i hi

end Crypto.Compat
