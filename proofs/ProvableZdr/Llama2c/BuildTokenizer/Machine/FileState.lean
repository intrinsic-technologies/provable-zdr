import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.MainLocals
import ProvableZdr.Llama2c.BuildTokenizer.FileCursor
import ProvableZdr.Llama2c.BuildTokenizer.Records
import ProvableZdr.Llama2c.Musl.Stdio.PipeInv

namespace ProvableZdr.Llama2c.BuildTokenizer.Machine
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Musl.Stdio Composition Mallocng

/-- The live tokenizer stream at a logical byte position. Its fd has already
    advanced past any bytes buffered by musl for a later fread. -/
structure FileStateAt (l : Launch) (J : HeapState) (s : KernelState) (fp : Ptr) (pos : Nat) : Prop where
  stdio : PipeStdioInv l (FileHeap.owns J) [⟨fp,.tokenizer⟩] s
  cursor : ∃ unread, File.Cursor s.external fp l.ports.tokenizer Spec.Llama2c.tokBytes.toList pos unread
  pristine : Llama2c.Main.BuildTokenizerSampler.Pristine l s

/-- File state at the start of record i in the prefix-indexed tokenizer loop. The
    caller supplies the reached state s at that prefix. -/
abbrev FileState (l : Launch) (_ds : List Decision) (J : HeapState) (s : KernelState) (fp : Ptr) (i : Nat) :=
  FileStateAt l J s fp (Build.filePos i)

/-- The successful four-byte header read leaves the first record at byte 4. -/
theorem FileStateAt.afterHeader {l J s fp} (h : FileStateAt l J s fp 4) (ds : List Decision) :
    FileState l ds J s fp 0 := h

end ProvableZdr.Llama2c.BuildTokenizer.Machine
