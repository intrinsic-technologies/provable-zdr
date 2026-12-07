import Hkdf.Proofs.ExpandFromPrk.SaveRegisters
import Hkdf.Proofs.Common.CallFrame.Stack
import Hkdf.Proofs.Common.Machine.Boundary
import Hkdf.Proofs.Common.Inputs
import Hkdf.Proofs.Key.State

set_option autoImplicit false

namespace Hkdf.Proofs.ExpandFromPrk

open Hkdf.Spec Hkdf.Spec.Program Hkdf.Proofs.Program Hkdf.Proofs.Common
open Hkdf.Proofs.Common.Machine Hkdf.Proofs.Common.CallFrame
open Prelude X86 X86.Machine X86.UserProcess X86Proofs

/-- The CALL at 0x2000125e pushes a return word below the 376-byte frame.
Its 64-byte destination starts 184 bytes above the calling stack pointer. -/
def keyLayout : StackCallLayout hkdfSha256ExpandMinStackBytes 0 64 Key.stackBytes :=
  ⟨384, 0, 192, by decide, by decide +kernel, by decide, by decide, by decide, by decide, by decide⟩

theorem keyContext [bindings : Bindings] {initial s : RamState} {prk : ByteArray}
    {info : Array Input} {length : Nat}
    (env : MachineRamUnitStrideDecodable bindings initial)
    (call : ValidExpandCall Extracted.hkdfSha256ExpandAddress hkdfSha256ExpandMinStackBytes initial prk info length)
    (enough : 32 ≤ prk.size) (run : Running initial s)
    (outside : ¬ InProgram (returnBoundary initial).rip)
    (entry : s.RIP = Key.entryAddress) (sp : stackPtr s = stackPtr initial - 384)
    (dst : s.regValue .rdi = stackPtr initial - 192) (src : s.regValue .rsi = initial.regValue .rdi)
    (len : s.regValue .rdx = initial.regValue .rsi) (ret : (returnBoundary s).rip = 0x20001263) :
    Key.Context s (returnBoundary initial) prk := by
  have member : inputRegion initial prk ∈ (if 32 ≤ prk.size then [inputRegion initial prk] else []) := by simp [enough]
  have valid := validInput_of_frame call.stackSeparation run.frame member (call.prkInMemoryIfAccepted enough)
  have sep := call.stackSeparation.2 _ (Vector.mem_singleton_self _)
  have region : registerRegion s .rsi prk.size = inputRegion initial prk := by simp [registerRegion, inputRegion, src]
  have nested : InProgram (returnBoundary s).rip := ret ▸ inProgram_of_textOffset 0x1263 (by decide)
  refine ⟨callee_pre_of_stack_output env.stringStride call.stack sep.2 outside run.machine run.directionFlag
    run.loaded run.allocated keyLayout entry sp dst nested ?_ ?_ ?_, len ▸ call.prkLengthArgumentMatchesPrk, ?_⟩
  · exact region ▸ valid.1
  · exact region ▸ allocated_of_hasBytes valid.2
  · exact region ▸ sep.1 _ member
  · exact region ▸ valid.2

end Hkdf.Proofs.ExpandFromPrk
