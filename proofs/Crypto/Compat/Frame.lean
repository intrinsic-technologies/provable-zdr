import X86Proofs.Program.Agrees

namespace Crypto.Compat

open X86 X86.Machine X86.UserProcess X86Proofs

/-- Make the concrete RAM projection explicit in proofs carried from the old memory interface. -/
theorem physical_read_ram (m : Ram) (a : BitVec 64) : PhysicalMemory.read m a = m[a]? := rfl

/-- On RAM, a storage cell is its address. This specializes the generic
frame to the byte lookup used in the extracted programs' memory assertions. -/
theorem ram_byte_unchanged {s t : RamState} {components : List Component}
    (frame : AgreesExcept components s t) (address : BitVec 64)
    (outside : ∀ c ∈ components, ¬ c.Covers address) :
    t.external[address]? = s.external[address]? :=
  frame.memory address outside

end Crypto.Compat
