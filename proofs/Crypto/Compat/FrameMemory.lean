import Crypto.Compat.Frame

namespace Crypto.Compat

open X86 X86.Machine X86Proofs

/-- Read an unchanged byte from bare RAM under the original component frame. -/
theorem ram_byte_of_agrees {components : List Component} {s t : RamState}
    (frame : AgreesExcept components s t) (a : BitVec 64)
    (outside : ∀ c ∈ components, ¬ c.Covers a) :
    t.external[a]? = s.external[a]? :=
  frame.memory a outside

/-- The bare machine fetches the byte stored at the virtual address. -/
theorem ram_code_byte (mem : Ram) (a : BitVec 64) (b : UInt8) :
    MemoryLayout.CodeByte mem a b ↔ mem[a]? = some b := Iff.rfl

end Crypto.Compat
