import ProvableZdr.Llama2c.Main.Argv.Geometry
import ProvableZdr.Llama2c.Launch.ParsedSlot

namespace ProvableZdr.Llama2c.Composition.Concrete

open X86Proofs X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Llama2c ProvableZdr.Llama2c.Main ProvableZdr.Llama2c.Main.BuildTokenizerSampler

/-- The CRT's main-entry handoff. The argv parser uses the actual register
    bank, stack, argument strings and control words passed by libc. -/
structure MainSlot (l : Launch) (ds : List Decision) (H : Mallocng.HeapState)
    (s : KernelState) : Prop where
  activation : ∃ (d : Call) (x : State Img.image) (t : Thread KernelData) (ptr : Fin 12 → BitVec 64), x.machine = s ∧
    Agrees Img.instrs.lifting x ∧ Running x l.tid t ∧
    Thread.enterFn Img.image "main" d.args d.mem t.stack = some t ∧
    Argv.Geometry d (reg l.initial .rsp) ptr ∧ word d.args 7 = 12 ∧
    d.rsp = reg l.initial .rsp - 56 ∧ d.rsp.toNat % 16 = 8 ∧
    d.args[22].get 1 = 0 ∧ word d.args 53 = 0x418078 ∧ Temperature.Controls d.args
  heapHere : Llama2c.Calls.HeapHere (heapEnv l) H 0x418078 [] s.external (reg l.initial .rsp) 32768 0
  noHeapSinceLaunch : CallLegs.OrdinaryTravel.NoEntry l [] ds
  space : Memory.space s.external = Memory.space l.initial.external
  singleSpace : Llama2c.ReadCheckpoint.SingleSpaceId s.external
  freeFd : ∃ t, s.external.currentFileTable? = some t ∧ ∀ fd, 3 ≤ fd → t.descriptors.get? fd = none
  settings : s.external.hostFacts.settings = l.initial.external.hostFacts.settings
  beforeChat : BeforeChat s.external
  pristine : Pristine l s
  noOutput : NoOutputYet l s
  sentinels : memLoad s.external (reg l.initial .rsp - 2753) 8 = 0 ∧
    memLoad s.external (reg l.initial .rsp - 2241) 8 = 0

end ProvableZdr.Llama2c.Composition.Concrete
