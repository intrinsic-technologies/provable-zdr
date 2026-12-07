import ProvableZdr.Llama2c.Musl.Stdio.FileRepWords
import ProvableZdr.Llama2c.Calls.FcloseStart

namespace ProvableZdr.Llama2c.ReadCheckpoint
open X86 X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.VM Img Musl.Stdio Calls

/-- Unbuffered stderr has no pending bytes and no remaining buffer space. -/
theorem stderrBounds {m p} (rep : FileRep m p .stderr) :
    field m p 40 64=field m p 56 64 ∧ field m p 32 64=field m p 40 64 := by
  rcases rep.writeBounds with ⟨base,pos,last⟩|⟨buf,base,pos,last⟩
  · exact ⟨pos.trans base.symm,last.trans pos.symm⟩
  · change _ ≤ (FileKind.stderr.buffer p).toNat+0 at last
    constructor <;> apply BitVec.eq_of_toNat_eq <;> omega

/-- The FILE fields survive writes in disjoint stack slots. -/
theorem diagnosticKeepFile {m k p kind W} (rep : FileRep m p kind) (file : FileAccess m p)
    (frame : KeptBytes m k W) (apart : ∀ r∈W, Apart m r.1 r.2 p fileBytes) : FileRep k p kind := by
  apply rep.words (frame.readable rep.readable) (frame.writable rep.writable)
    (frame.readable rep.bufRead) (frame.writable rep.bufWrite)
  intro off bits member
  have bounds := repWordsFit _ member
  apply frame.load (file.readAt off _ bounds.2 bounds.1).1
  intro r hr
  exact (file.apartFrame (apart r hr) off _ bounds.2 bounds.1).symm

end ProvableZdr.Llama2c.ReadCheckpoint
