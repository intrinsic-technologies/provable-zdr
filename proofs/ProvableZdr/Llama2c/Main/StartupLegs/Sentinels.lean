import ProvableZdr.Llama2c.Main.StartupLegs.StackFrame
import ProvableZdr.Llama2c.Main.StartupLegs.ParserStack
import ProvableZdr.Llama2c.Main.StartupLegs.StackZero

namespace ProvableZdr.Llama2c.Composition.Startup

open X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.VM LinuxUserProofs.Musl
open Llama2c ProvableZdr.Llama2c.Main ProvableZdr.Llama2c.Main.Startup

/-- Carry the two main-entry bytes through the argv prefix, using the stack
    geometry in the main cut's activation. -/
theorem sentinelsFromMain {d raw ptr i m} (g : Argv.Geometry d raw ptr) (writes : Argv.Writes d i m)
    (rsp : d.rsp = raw-56)
    (zero : memLoad d.mem (raw-2753) 8 = 0 ∧ memLoad d.mem (raw-2241) 8 = 0) :
    memLoad m (Argv.sp d - 1729) 8 = 0 ∧ memLoad m (Argv.sp d - 1217) 8 = 0 := by
  have addresses (r : BitVec 64) : (r-56-968-1729 = r-2753) ∧ (r-56-968-1217 = r-2241) := by
    constructor <;> bv_omega
  have sysAddr : Argv.sp d - 1729 = raw - 2753 := by
    rw [Argv.sp, rsp]; exact (addresses _).1
  have userAddr : Argv.sp d - 1217 = raw - 2241 := by
    rw [Argv.sp, rsp]; exact (addresses _).2
  constructor
  · apply (Argv.Writes.promptByte g writes (d := 1729) (Or.inl rfl)).trans
    rw [sysAddr]
    exact zero.1
  · apply (Argv.Writes.promptByte g writes (d := 1217) (Or.inr rfl)).trans
    rw [userAddr]
    exact zero.2

/-- The launch image and both startup write histories establish the final
    byte of each prompt buffer at the parsed cut. -/
theorem parsedSentinels {l : Launch} {c o rs d v m}
    (h : Input l.initial c) (init : Initialized l.initial c o rs) (main : MainInput l.initial o d)
    (parsed : Argv.At d 5 v m) :
    memLoad m (Argv.sp d - 1729) 8 = 0 ∧ memLoad m (Argv.sp d - 1217) 8 = 0 := by
  obtain ⟨ptr,g⟩ := main.geometry
  obtain ⟨sys,user⟩ := MainInput.promptEnds h init main
  obtain ⟨sysZero,userZero⟩ := Concrete.stackSentinelsAtLaunch l
  exact sentinelsFromMain g parsed.writes main.rsp ⟨sys.trans sysZero,user.trans userZero⟩

end ProvableZdr.Llama2c.Composition.Startup
