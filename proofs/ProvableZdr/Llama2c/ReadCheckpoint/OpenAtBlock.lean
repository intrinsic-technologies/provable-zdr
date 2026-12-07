import ProvableZdr.Llama2c.ReadCheckpoint.OpenPrologue
import ProvableZdr.Llama2c.ReadCheckpoint.Lift
import ProvableZdr.Llama2c.ReadCheckpoint.OpenRequestRoom

namespace ProvableZdr.Llama2c.ReadCheckpoint
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img Musl.Stdio Llama2c.Calls Mallocng
open LinuxUserProofs.Memory

/-- Entry facts at read_checkpoint, before the six pushes, spill and return
word in block zero. The path, heap, image bytes and FILE list all refer to
the reader's entry store. -/
structure AtEntry (c : Call) (initial : KernelState) (entryTid : Tid) (body : List UInt8) (s : Session)
    (E : HeapEnv) (H : HeapState) (tp : Ptr) (above : Nat) (phase : InputPhase) (tid : Tid) : Prop where
  layout : StdioLayout E tp c.rsp 1216 above
  heap : HeapHere E H tp (openKeep (atFopen c) (above+96)) c.mem c.rsp 1216 above
  mallocRoom : DataRoom c.mem H (Budget.need allocationBytes)
  literals : OpenLiterals c.mem
  stdio : StdioInv s (FileHeap.owns H) [] phase c.mem
  align : c.rsp.toNat % 16 = 8
  fs : word c.args 53 = tp
  df : c.args[22].get 1 = 0
  files : Spec.Llama2c.FilesAre initial entryTid body s.ckpt s.tok
  sameFS : c.mem.fileSystem = initial.external.fileSystem
  resources : Nonempty (OpenEntry.KernelRoom c.mem (word c.args 7) false)
  pathAbove : c.rsp.toNat ≤ (word c.args 7).toNat
  current : c.mem.current = some tid
  timer : NoArmedTimer c.mem

theorem AtEntry.fopen {c initial entryTid body s E H tp above phase tid}
    (h : AtEntry c initial entryTid body s E H tp above phase tid) :
    (Fopen.invariantSpec tid).pre (openContext c initial entryTid body s E H tp (above+96) phase)
      (fopenArgs c.args) (entryStore c) := by
  have w := h.heap.window
  obtain ⟨b,memory⟩ := (entryFrame c).eq
  exact checkpointOpenSite (openLayout h.layout w) (openHeap h.heap) (by rw [memory]; exact h.mallocRoom) (openLiterals h.layout w h.literals)
    (openStdio h.layout w h.stdio) (by omega) (openReturn w).1 h.align h.fs h.df h.files
    (by rw [memory]; exact h.sameFS) (h.resources.elim (fun r => checkpointKernelRoom w r h.pathAbove))
    (by rw [memory]; exact h.current) (by rw [memory]; exact h.timer)

end ProvableZdr.Llama2c.ReadCheckpoint
