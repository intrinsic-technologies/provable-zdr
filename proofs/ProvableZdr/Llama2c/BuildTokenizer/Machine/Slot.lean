import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.Slots
import ProvableZdr.Llama2c.Main.Cleanup.Slots

namespace ProvableZdr.Llama2c.BuildTokenizer.Machine
open X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.VM Spec Composition Concrete Mallocng Musl.Stdio
open ProvableZdr.Llama2c.Main.BuildTokenizerSampler

/-- **B4's slot at build_tokenizer entry (0x4041e0).** This is main's frame from
    `TransformerBackSlot` in callee coordinates, with base = RSP+8, plus the CALL's
    return word 0x401220, EDX = 32000 and RBP = RDI = base+368 (`LEA RBP,[RSP+0x170]`
    at 0x401210). `MainLocals` fixes main's original 32,768-byte stack window:
    readable `[RSP−31,736, RSP+1,032)`, writable below RSP+976. M's
    `tokenizerEnter` leg establishes this slot. -/
structure TokenizerSlot (l : Launch) (H : HeapState) (s : KernelState) : Prop
    extends MainLocals l H s (reg s .rsp+8) where
  ret : Word s (reg s .rsp) 8 0x401220
  vocab : (reg s .rdx).setWidth 32 = 32000
  object : reg s .rbp = reg s .rsp+8+368
  /-- The pathname argument is the readable word holding "/t" and its NUL,
      above main's frame and outside the allocator. -/
  path : ParsedPath H s.external (reg s .rsp+8) (reg s .rsi) 116
  /-- The raw checkpoint descriptor 3 still names the model and 4 is the next free descriptor. -/
  modelFd : DescriptorIs s.external 3 (.file l.ports.model)
  freeFd : ∃ t, s.external.currentFileTable? = some t ∧ t.descriptors.get? 4 = none ∧
    ∀ fd, 4 < fd → t.descriptors.get? fd = none
  /-- No mapping shows a tokenizer page, and page zero is unmapped. -/
  unmapped : ∀ x mp pg, (LinuxUserProofs.Memory.space s.external).mappingAt? x = some mp →
    mp.kind.filePage? = some pg → pg.file ≠ l.ports.tokenizer
  zero : (LinuxUserProofs.Memory.space s.external).mappingAt? 0 = none
  /-- The transformer objects, returned unchanged to the tokenizer-back cut. -/
  built : ProvableZdr.Llama2c.Main.Cleanup.Transformer l H s (reg s .rsp+8)
  control : MxcsrDefault s
  compute : TransformerCompute H s.external (reg s .rsp+8)

end ProvableZdr.Llama2c.BuildTokenizer.Machine
