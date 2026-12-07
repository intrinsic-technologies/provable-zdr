import ProvableZdr.Llama2c.ReadCheckpoint.LaunchPages
import ProvableZdr.Llama2c.ReadCheckpoint.SingleSpace
import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.MainLocals
import ProvableZdr.Llama2c.Musl.Fmt.X87State
import ProvableZdr.Llama2c.Launch.NoOutputYet
import ProvableZdr.Llama2c.CallLegs.OrdinaryTravel

namespace ProvableZdr.Llama2c.Composition.Concrete

open X86Proofs LinuxUser LinuxUser.Machine LinuxUserProofs LinuxUserProofs.VM Llama2c Mallocng ProvableZdr.Llama2c.Main.BuildTokenizerSampler

/-- One of the two release paths, "/m" or "/t", above main's complete stack frame. -/
def ParsedPath (H : HeapState) (m : KernelData) (base ptr : BitVec 64) (name : BitVec 8) : Prop :=
  Readable m ptr 8 ∧ memLoad m ptr 8 = 47 ∧ memLoad m (ptr + 1) 8 = name ∧
    memLoad m (ptr + 2) 8 = 0 ∧ (base + 968).toNat ≤ ptr.toNat ∧
    ptr.toNat + 8 ≤ AddressSpace.userAddressLimit ∧
    ∀ r ∈ (ctxAddr, ctxSize) :: H.regions.map Region.range, NumDisjoint (ptr, 8) r

theorem ParsedPath.pathHigh {H m base ptr name} (path : ParsedPath H m base ptr name) :
    ptr.toNat + 8 ≤ AddressSpace.userAddressLimit :=
  path.2.2.2.2.2.1

set_option maxRecDepth 8192 in
/-- At the end of flag parsing the main frame is in memory. The builder address
    and packed options are assigned to RBX and R14 later, at 0x4011e2 and 0x4011ed. -/
structure ParsedSlot (l : Launch) (ds : List Decision) (H : HeapState) (s : KernelState) : Prop
    extends MainLocalsMem l H s (reg s .rsp) where
  steps : reg s .r12 = 512
  mx : Musl.Fmt.MxDefault ((argsOf (ThreadContext.capture s))[39].get 32)
  checkpoint : ParsedPath H s.external (reg s .rsp) (memLoad s.external (reg s .rsp + 40) 64) 109
  tokenizer : ParsedPath H s.external (reg s .rsp) (memLoad s.external (reg s .rsp + 16) 64) 116
  freeFd : ∃ t, s.external.currentFileTable? = some t ∧ ∀ fd, 3 ≤ fd → t.descriptors.get? fd = none
  unmapped : ∀ x mp pg, (Memory.space s.external).mappingAt? x = some mp →
    mp.kind.filePage? = some pg → pg.file ≠ l.ports.tokenizer
  modelUnmapped : ∀ x mp pg, (Memory.space s.external).mappingAt? x = some mp →
    mp.kind.filePage? = some pg → pg.file ≠ l.ports.model
  zero : (Memory.space s.external).mappingAt? 0 = none
  noHeapSinceLaunch : CallLegs.OrdinaryTravel.NoEntry l [] ds
  noOutput : NoOutputYet l s
  settings : s.external.hostFacts.settings = l.initial.external.hostFacts.settings
  unit : Readable s.external 0x4137a0 4 ∧ memLoad s.external 0x4137a0 32 = 0x3f800000
  inodesUnmapped : Llama2c.ReadCheckpoint.InodesUnmapped s.external
  singleSpace : Llama2c.ReadCheckpoint.SingleSpaceId s.external
  space : Memory.space s.external = Memory.space l.initial.external

end ProvableZdr.Llama2c.Composition.Concrete
