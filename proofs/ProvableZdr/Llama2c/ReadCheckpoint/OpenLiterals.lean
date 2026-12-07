import ProvableZdr.Llama2c.Musl.Stdio.ModeSearch
import ProvableZdr.Llama2c.Musl.Stdio.FdopenHeader

namespace ProvableZdr.Llama2c.ReadCheckpoint
open X86Proofs LinuxUser LinuxUserProofs Musl.Stdio

abbrev readMode : BitVec 64 := 0x413010

structure OpenLiterals (m : KernelData) : Prop where
  mode : ModeSearch.Literals m readMode
  reader : memLoad m Fdopen.readPtr 64 = 0x40ef2c

/-- The reader tests four byte literals and loads the read callback through the GOT. -/
theorem OpenLiterals.of_kept {m z writes} (h : OpenLiterals m) (frame : KeptBytes m z writes)
    (got : Readable m Fdopen.readPtr 8)
    (away : ∀ a n, (a,n) ∈ [(ModeSearch.allowed,1),(readMode,1),(readMode+1,1),
      (readMode+2,1),(Fdopen.readPtr,8)] →
      ∀ w ∈ writes, Apart m a n w.1 w.2) : OpenLiterals z := by
  have rd := h.mode.modeRead.1
  refine ⟨⟨frame.readable h.mode.tableRead, ?_, frame.readable h.mode.modeRead, ?_, ?_, ?_⟩, ?_⟩
  · exact (frame.load (by have := h.mode.tableRead.1; omega) (away _ _ (by decide))).trans h.mode.tableHead
  · exact (frame.load (by omega) (away _ _ (by decide))).trans h.mode.readMode
  · exact (frame.load (by decide) (away _ _ (by decide))).trans h.mode.binary
  · exact (frame.load (by decide) (away _ _ (by decide))).trans h.mode.nul
  · exact (frame.load got.1 (away _ _ (by decide))).trans h.reader

end ProvableZdr.Llama2c.ReadCheckpoint
