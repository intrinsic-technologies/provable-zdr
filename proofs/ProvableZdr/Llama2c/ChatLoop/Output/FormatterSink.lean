import ProvableZdr.Llama2c.ChatLoop.Loop.PipeState
import ProvableZdr.Llama2c.Musl.Fmt.Print.EmitTimers
import ProvableZdr.Llama2c.Musl.Stdio.WriteSource

namespace ProvableZdr.Llama2c.ChatLoop.Output

open X86 X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.VM Composition Musl.Stdio Musl.Fmt

/-- A flush moves buffered bytes into the same logical stream. -/
def pipeContents (l : Launch) (p : Ptr) (m : KernelData) : List UInt8 :=
  Spec.Llama2c.pipeBytes {l.initial with external:=m} l.ports.sink ++
    WriteRequest.chunk m ⟨(field m p 56 64).toNat,Musl.Stdio.pending m p⟩

def formatterSink (l : Launch) : FileSink where
  Emits p bytes first last := pipeContents l p last = pipeContents l p first ++ bytes
  nil _ _ := (List.append_nil _).symm
  append first next := by rw [next,first,List.append_assoc]

theorem contentsAfterTimers (l : Launch) (p : Ptr) {k m} (elapsed : TimersExpired k m) :
    pipeContents l p m = pipeContents l p k := by
  induction elapsed with
  | refl => rfl
  | expire _ _ _ _ _ ih => exact ih

/-- A successful formatter return on stdout charges exactly its rendered bytes
    when stderr's Musl.Stdio.pending window is preserved. -/
theorem formattedPipeCost {l t args c o}
    (result : FileFormatResult (formatterSink l) t args stdout c o)
    (other : Musl.Stdio.pending o.store stderr=Musl.Stdio.pending c.mem stderr) :
    Loop.pipeSpent l o.store = Loop.pipeSpent l c.mem + (renderTemplate t args).length := by
  have contents := congrArg List.length result.2.1
  change (pipeContents l stdout o.store).length = (pipeContents l stdout c.mem ++ renderTemplate t args).length at contents
  simp only [pipeContents,List.length_append,WriteRequest.chunk,List.length_ofFn] at contents
  let count (m : KernelData) := (Spec.Llama2c.pipeBytes {l.initial with external:=m} l.ports.sink).length
  change count o.store + Musl.Stdio.pending o.store stdout =
    count c.mem + Musl.Stdio.pending c.mem stdout + (renderTemplate t args).length at contents
  change count o.store + Musl.Stdio.pending o.store stdout + Musl.Stdio.pending o.store stderr =
    count c.mem + Musl.Stdio.pending c.mem stdout + Musl.Stdio.pending c.mem stderr + (renderTemplate t args).length
  rw [contents,other]
  omega

end ProvableZdr.Llama2c.ChatLoop.Output
