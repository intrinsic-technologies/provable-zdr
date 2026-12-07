import ProvableZdr.Llama2c.Musl.Stdio.VfprintfFreshRoute

namespace ProvableZdr.Llama2c.Musl.Stdio.Vfprintf
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img StackWords

def beforeRender (first : Bool) (c : Call) (m : KernelData) :=
  if first then enabled .buffered c m else flagsSaved c m

abbrev renderMem (first : Bool) (c : Call) (m : KernelData) := linked .buffered c (beforeRender first c m)

def BufferRoom (first : Bool) (c : Call) (m : KernelData) : Prop :=
  if first then FreshRoom .buffered c m else BufferedRoom c m

set_option maxRecDepth 8192 in
theorem BufferRoom.link {first c m} (h : BufferRoom first c m) : Writable code (beforeRender first c m) (coreSlot c) 8 := by
  cases first
  · change BufferedRoom c m at h
    change Writable code (flagsSaved c m) (coreSlot c) 8
    exact h.link
  · change FreshRoom .buffered c m at h
    change Writable code (enabled .buffered c m) (coreSlot c) 8
    exact h.link

theorem outputFrame (c : Call) (m : KernelData) :
    KeptBytes m (outputMem c m) [(stream c,4),(errSlot c,4),(coreSlot c,8)] :=
  ((KeptBytes.store m (stream c) (memLoad m (stream c) 32 &&& 0xffffffdf)).trans
    (KeptBytes.store (cleared c m) (errSlot c) (oldError c m))).trans
    (KeptBytes.store (flagsSaved c m) (coreSlot c) OutputSite.buffered.pc)

theorem renderFrame (first : Bool) (c : Call) (m : KernelData) : ∃ ws, KeptBytes m (renderMem first c m) ws := by
  cases first
  · exact ⟨_,outputFrame c m⟩
  · exact freshFrame .buffered c m

theorem renderRoute {first c m v} (r : Live c v) (h : BufferRoom first c m) (s : List (Frame KernelData)) :
    ∃ inner u, CoreChild c inner (stream c) ∧ word inner.args 5=0 ∧ inner.mem=renderMem first c m ∧
      Thread.enterFn image "printf_core" inner.args inner.mem (frame 19 OutputSite.buffered.pc::s)=some u ∧
      StepsLe image (if first then 58 else 22) (block 3 Fn.vfprintf.b3 v m s) u := by
  cases first
  · exact bufferedRoute r h s
  · exact freshRoute .buffered r h s

end ProvableZdr.Llama2c.Musl.Stdio.Vfprintf
