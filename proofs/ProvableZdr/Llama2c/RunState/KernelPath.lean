import ProvableZdr.Llama2c.MapWeights.KernelFrame

namespace ProvableZdr.Llama2c.RunState
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Mallocng

/-- The caller's stores and the exact sequence of public allocator returns. -/
inductive KernelPath : KernelData → KernelData → Prop where
  | refl (m) : KernelPath m m
  | stores {a b c writes} : KernelPath a b → KeptBytes b c writes → KernelPath a c
  | returned {a} {call : HeapCall} {out H depth request} :
    KernelPath a call.call.mem → HeapPost call out H depth request → KernelPath a out.store

theorem KernelPath.readerKernel {a b} (h : KernelPath a b) (idle : NoArmedTimer a) :
    MapWeights.ReaderKernel a b := by
  induction h with
  | refl => exact MapWeights.ReaderKernel.kept (KeptBytes.refl _ [])
  | stores _ edit ih => exact ih.trans (MapWeights.ReaderKernel.kept edit)
  | returned _ post ih => exact ih.trans (MapWeights.ReaderKernel.heap post)

theorem KernelPath.quiet {a b} (h : KernelPath a b) (idle : NoArmedTimer a) : NoArmedTimer b :=
  (h.readerKernel idle).quiet idle

end ProvableZdr.Llama2c.RunState
