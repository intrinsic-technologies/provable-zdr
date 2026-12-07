import ProvableZdr.Llama2c.Launch.HeapImage
import ProvableZdr.Llama2c.RunState.Machine.Stack

namespace ProvableZdr.Llama2c.RunState.Machine
open X86Proofs LinuxUser LinuxUserProofs Composition Composition.Concrete Mallocng

theorem stateWindowFloor {l ds H} (cut : CutState l .state ds H) :
    0x416fe0 ≤ ((callAt (atPrefix l ds)).rsp - 1184).toNat := by
  let s := atPrefix l ds
  let top := (reg s .rsp + 8) + 968
  have slot : StateSlot l ds H s := cut.extra
  have floor : 0x419000 ≤ top.toNat - 32712 := slot.layout.stackBase
  have addr : (callAt s).rsp - 1184 = top - 2160 := by
    rw [show (callAt s).rsp = reg s .rsp from (entryArgs cut.saved).1]
    dsimp [top]
    bv_omega
  have pos := slot.heap.window.at_ (k := 2160) (by decide)
  change (top-2160).toNat = top.toNat-2160 at pos
  rw [addr,pos]
  omega

/-- The lowest byte used by the nested calloc is also the lowest byte
    of the constructor's 1184-byte native stack window. -/
theorem fieldScratchFloor {l ds H J keep m} (cut : CutState l .state ds H)
    {f : Field} {v w : Regs} (sp : word v 4 = (callAt (atPrefix l ds)).rsp - 120)
    (args : f.Args v w) :
    0x416fe0 ≤ (scratchBase ⟨f.child v w m,heapEnv l,J,0x418078,keep⟩ callocScratch).toNat := by
  change 0x416fe0 ≤ (word w 4 - 1056).toNat
  rw [args.sp,sp]
  simp only [BitVec.sub_sub,show (120 : BitVec 64)+8+1056 = 1184 by decide]
  exact stateWindowFloor cut

/-- Each of the sixteen native posts preserves both universal image fields
    for the actual field call and its allocated heap. -/
theorem imageAfterField {l ds H J J' m o keep request} (cut : CutState l .state ds H)
    {f : Field} {v w : Regs} (sp : word v 4 = (callAt (atPrefix l ds)).rsp - 120)
    (args : f.Args v w) (old : HeapInv (heapEnv l) (f.pushed v m) J)
    (post : HeapPost ⟨f.child v w m,heapEnv l,J,0x418078,keep⟩ o J' callocScratch request)
    (image : RodataAtLaunch (f.pushed v m)) (got : memLoad (f.pushed v m) 0x416fd8 64 = 0x40ef2c) :
    RodataAtLaunch o.store ∧ memLoad o.store 0x416fd8 64 = 0x40ef2c :=
  Concrete.imageAfterHeap old post (fieldScratchFloor cut sp args) image got

end ProvableZdr.Llama2c.RunState.Machine
