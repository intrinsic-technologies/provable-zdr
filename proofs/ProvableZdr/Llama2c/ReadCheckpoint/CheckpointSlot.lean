import ProvableZdr.Llama2c.ReadCheckpoint.OpenLiteralsLaunch
import ProvableZdr.Llama2c.ReadCheckpoint.SingleSpace
import ProvableZdr.Llama2c.ReadCheckpoint.LaunchPages
import ProvableZdr.Llama2c.Launch.NoOutputYet
import ProvableZdr.Llama2c.Launch.ParsedSlot
import ProvableZdr.Llama2c.CallLegs.OrdinaryTravel

namespace ProvableZdr.Llama2c.ReadCheckpoint

open X86Proofs LinuxUser LinuxUserProofs Composition Mallocng Musl.Stdio Llama2c.Main.BuildTokenizerSampler

/-- Reader entry after build_transformer's push and call. The raw model fd
    and the reader's six saved-register slots are created after this cut. -/
structure CheckpointSlot (l : Launch) (ds : List Decision) (H : HeapState) (s : KernelState) : Prop where
  locals : MainLocalsMem l H s (reg s .rsp + 24)
  transformer : reg s .rbx = reg s .rsp + 104
  steps : reg s .r12 = 512
  seed : reg s .r13 = 1
  options : reg s .r14 = 0x3f66666600000000
  mx : Musl.Fmt.MxDefault ((LinuxUserProofs.VM.argsOf (Machine.ThreadContext.capture s))[39].get 32)
  gs : Writable Img.code s.external 0x417324 4
  noOutput : NoOutputYet l s
  settings : s.external.hostFacts.settings = l.initial.external.hostFacts.settings
  noHeapSinceLaunch : CallLegs.OrdinaryTravel.NoEntry l [] ds
  rodata : RodataAtLaunch s.external
  gotFdopen : memLoad s.external 0x416fd8 64 = 0x40ef2c
  singleSpace : SingleSpaceId s.external
  space : Memory.space s.external = Memory.space l.initial.external
  modelPath : Concrete.ParsedPath H s.external (reg s .rsp + 24) (reg s .rdi) 109
  path : Concrete.ParsedPath H s.external (reg s .rsp + 24)
    (memLoad s.external ((reg s .rsp + 24) + 16) 64) 116
  freeFd : ∃ t, s.external.currentFileTable? = some t ∧
    ∀ fd, 3 ≤ fd → t.descriptors.get? fd = none
  unmapped : ∀ x mp pg, (LinuxUserProofs.Memory.space s.external).mappingAt? x = some mp →
    mp.kind.filePage? = some pg → pg.file ≠ l.ports.tokenizer
  inodesUnmapped : InodesUnmapped s.external
  modelUnmapped : ∀ x mp pg, (LinuxUserProofs.Memory.space s.external).mappingAt? x = some mp →
    mp.kind.filePage? = some pg → pg.file ≠ l.ports.model
  zero : (LinuxUserProofs.Memory.space s.external).mappingAt? 0 = none

theorem CheckpointSlot.openLiterals {l ds H s} (slot : CheckpointSlot l ds H s) :
    OpenLiterals s.external := .of_rodata slot.rodata slot.gotFdopen

end ProvableZdr.Llama2c.ReadCheckpoint
