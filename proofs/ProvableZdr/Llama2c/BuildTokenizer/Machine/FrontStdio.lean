import ProvableZdr.Llama2c.Main.Cleanup.ReleaseStdio
import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.MainLocals

namespace ProvableZdr.Llama2c.BuildTokenizer.Machine
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Spec Composition Concrete Musl.Stdio Mallocng
open Llama2c.Main.Cleanup Llama2c.Main.BuildTokenizerSampler

/-- A table malloc preserves the unopened FILE list, the input and output
    queues, and the stdin/stderr fields needed at chat. -/
theorem tableStdio {l s z c o J} (files : Concrete.StdioInv l s c.H)
    (pristine : Pristine l s) (before : BeforeChat s.external)
    (inv : HeapInv c.E c.call.mem c.H) (post : HeapPost c o J)
    (env : c.E = heapEnv l) (tp : c.tp = 0x418078)
    (input : c.call.mem = s.external) (out : o.store = z.external)
    (floor : 0x416fe0 ≤ (scratchBase c).toNat)
    (kept : ∀ r ∈ FileHeap.staticRanges, r ∈ c.keep) (pipe : PipeFrame l z) :
    Concrete.StdioInv l z J ∧ Pristine l z ∧ BeforeChat z.external := by
  have old := env ▸ (Llama2c.MapWeights.Permissions.heap inv post)
  have access : Llama2c.MapWeights.Permissions (heapEnv l) s.external z.external := input ▸ out ▸ old
  have img := ReleaseImage.ofHeap env tp inv post floor
  have columns : ReleaseImage s.external z.external := input ▸ out ▸ img
  have statics : BytesKept s.external z.external FileHeap.staticRanges := by
    rw [←input,←out]; exact fun r h => post.keep r (kept r h)
  have queues (id) : Llama2c.pipeBytes z id = Llama2c.pipeBytes s id := by
    unfold Llama2c.pipeBytes KernelData.pipe?
    rw [←out,post.frame.pipes,input]
  have unchanged := stdioAfterRelease (J:=J) files access statics columns pipe (fun id _ => queues id)
  have stdinAt : (stdin,Musl.Stdio.fileBytes) ∈ FileHeap.staticRanges := by decide
  have stderrAt : (stderr,Musl.Stdio.fileBytes) ∈ FileHeap.staticRanges := by decide
  have bc := before.ofHeapKeep statics stdinAt stderrAt
  refine ⟨unchanged,pristine.ofFields (queues _) (queues _) bc.empty ?_,bc⟩
  intro f ok off pos
  have member : (f,Musl.Stdio.fileBytes) ∈ FileHeap.staticRanges := by
    rcases List.mem_cons.mp ok with rfl | tail
    · decide
    · obtain rfl := List.mem_singleton.mp tail; exact stderrAt
  apply FileHeap.fieldKept statics member
  rcases List.mem_cons.mp pos with rfl|tail
  · decide
  · obtain rfl := List.mem_singleton.mp tail; decide

end ProvableZdr.Llama2c.BuildTokenizer.Machine
