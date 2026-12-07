import ProvableZdr.Llama2c.Launch.HeapCarry
import ProvableZdr.Llama2c.Pipe.Site
import ProvableZdr.Llama2c.Calls.SlotLayout
import ProvableZdr.Llama2c.Main.Mode.Memory

namespace ProvableZdr.Llama2c.Main.BuildTokenizerSampler
open X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.VM Spec Composition Concrete Mallocng Musl.Stdio

/-- Bytes read after the sampler's allocation, including main's saved register
slots and return word. The mode pointer is the one parsed into main's frame. -/
def samplerKeep (m : KernelData) (base : BitVec 64) : List Range :=
  [(base,976),(memLoad m (base+8) 64,5),(Mode.Test.generate.literal,9),(Mode.Test.chat.literal,5)] ++
    [(base-1729,1),(base-1217,1)] ++ FileHeap.staticRanges

/-- No stdin or stderr operations occur before the call to chat. These two
static FILE fields are read by the stdio contract. -/
structure BeforeChat (m : KernelData) : Prop where
  empty : field m stdin 8 64 = field m stdin 16 64
  lineBuffer : field m stderr 144 32 = 0xffffffff

theorem BeforeChat.ofFields {m n : KernelData} (before : BeforeChat m)
    (pos : field n stdin 8 64 = field m stdin 8 64)
    (last : field n stdin 16 64 = field m stdin 16 64)
    (line : field n stderr 144 32 = field m stderr 144 32) :
    BeforeChat n := ⟨pos.trans (before.empty.trans last.symm), line.trans before.lineBuffer⟩

/-- Heap calls keep both static FILEs in the caller's keep list. -/
theorem BeforeChat.ofHeapKeep {m z : KernelData} {ranges : List Range} (before : BeforeChat m)
    (keep : BytesKept m z ranges) (input : (stdin, Musl.Stdio.fileBytes) ∈ ranges)
    (err : (stderr, Musl.Stdio.fileBytes) ∈ ranges) : BeforeChat z :=
  before.ofFields (FileHeap.fieldKept keep input (by decide))
    (FileHeap.fieldKept keep input (by decide)) (FileHeap.fieldKept keep err (by decide))

theorem BeforeChat.ofSamplerKeep {m z : KernelData} {base} (before : BeforeChat m)
    (keep : BytesKept m z (samplerKeep m base)) : BeforeChat z :=
  before.ofHeapKeep keep (by simp [samplerKeep, FileHeap.staticRanges])
    (by simp [samplerKeep, FileHeap.staticRanges])

/-- The pre-chat FILE and pipe state before the first prompt is issued. -/
structure Pristine (l : Launch) (s : KernelState) : Prop where
  source : Llama2c.pipeBytes s l.ports.source = Llama2c.stdin l.sys l.user
  empty : field s.external stdin 8 64 = field s.external stdin 16 64
  output : (Llama2c.pipeBytes s l.ports.sink).length + stdoutPending s + stderrPending s = 0

theorem Pristine.ofFields {l s z} (old : Pristine l s)
    (source : Llama2c.pipeBytes z l.ports.source = Llama2c.pipeBytes s l.ports.source)
    (sink : Llama2c.pipeBytes z l.ports.sink = Llama2c.pipeBytes s l.ports.sink)
    (empty : field z.external stdin 8 64 = field z.external stdin 16 64)
    (cursors : ∀ f ∈ ([stdout,stderr] : List (BitVec 64)), ∀ off ∈ ([40,56] : List Nat),
      field z.external f off 64 = field s.external f off 64) : Pristine l z := by
  refine ⟨source.trans old.source,empty,?_⟩
  change (Llama2c.pipeBytes z l.ports.sink).length +
    ((field z.external stdout 40 64).toNat - (field z.external stdout 56 64).toNat) +
    ((field z.external stderr 40 64).toNat - (field z.external stderr 56 64).toNat) = 0
  rw [sink,cursors stdout (by decide) 40 (by decide),cursors stdout (by decide) 56 (by decide),
    cursors stderr (by decide) 40 (by decide),cursors stderr (by decide) 56 (by decide)]
  exact old.output

/-- An allocator frame keeps the queues and retains all three static FILEs. -/
theorem Pristine.ofSamplerKeep {l s z base} (old : Pristine l s)
    (pipes : z.external.pipes = s.external.pipes)
    (keep : BytesKept s.external z.external (samplerKeep s.external base)) : Pristine l z := by
  have bytes (id) : Llama2c.pipeBytes z id = Llama2c.pipeBytes s id := by
    simp only [Llama2c.pipeBytes, KernelData.pipe?, pipes]
  have input : (stdin,Musl.Stdio.fileBytes) ∈ samplerKeep s.external base := by simp [samplerKeep,FileHeap.staticRanges]
  have empty := (FileHeap.fieldKept keep input (by decide : 8+64/8≤Musl.Stdio.fileBytes)).trans
    (old.empty.trans (FileHeap.fieldKept keep input (by decide : 16+64/8≤Musl.Stdio.fileBytes)).symm)
  apply old.ofFields (bytes _) (bytes _) empty
  intro f hf off ho
  have member : (f,Musl.Stdio.fileBytes) ∈ samplerKeep s.external base := by
    rcases List.mem_cons.mp hf with rfl|tail
    · simp [samplerKeep,FileHeap.staticRanges]
    · obtain rfl := List.mem_singleton.mp tail
      simp [samplerKeep,FileHeap.staticRanges]
  apply FileHeap.fieldKept keep member
  rcases List.mem_cons.mp ho with rfl|tail
  · decide
  · obtain rfl := List.mem_singleton.mp tail
    decide

set_option maxRecDepth 8192 in
/-- The main frame's physical values, shared by both builders and the sampler.
`base` is main's RSP after its prologue. At a callee entry it is RSP+8. -/
structure MainLocalsMem (l : Launch) (H : HeapState) (s : KernelState) (base : BitVec 64) : Prop where
  mode : Mode.Inputs s.external base (memLoad s.external (base+8) 64)
  argvHigh : (base+968).toNat ≤ (memLoad s.external (base+8) 64).toNat
  user : memLoad s.external (base+24) 64 = 0
  system : memLoad s.external (base+32) 64 = 0
  fs : ProvableZdr.Llama2c.word (argsOf (Machine.ThreadContext.capture s)) 53 = 0x418078
  df : (argsOf (Machine.ThreadContext.capture s))[22].get 1 = 0
  abi : (base+968).toNat % 16 = 8
  top : (base+968).toNat+56 ≤ AddressSpace.userAddressLimit
  heap : Llama2c.Calls.HeapHere (heapEnv l) H 0x418078 (samplerKeep s.external base) s.external (base+968) 32712 56
  layout : Llama2c.ReadCheckpoint.StdioLayout (heapEnv l) 0x418078 (base+968) 32712 56
  noFiles : memLoad s.external 0x4177c0 64 = 0
  /-- Byte 511 of chat's system and user prompt arrays, in main's coordinates. -/
  sentinels : memLoad s.external (base-1729) 8 = 0 ∧ memLoad s.external (base-1217) 8 = 0
  beforeChat : BeforeChat s.external
  pristine : Pristine l s

/-- Main’s memory view together with its live callee-saved registers. -/
structure MainLocals (l : Launch) (H : HeapState) (s : KernelState) (base : BitVec 64) : Prop
    extends MainLocalsMem l H s base where
  steps : reg s .r12 = 512
  seed : reg s .r13 = 1
  options : reg s .r14 = 0x3f66666600000000
  transformer : reg s .rbx = base+80

end ProvableZdr.Llama2c.Main.BuildTokenizerSampler
