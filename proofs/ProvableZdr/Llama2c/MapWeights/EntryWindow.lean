import ProvableZdr.Llama2c.MapWeights.Room
import ProvableZdr.Llama2c.MapWeights.CallerKeep

namespace ProvableZdr.Llama2c.MapWeights
open X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.VM Mallocng Composition Concrete Musl.Stdio Llama2c.Calls

set_option maxRecDepth 8192 in
/-- The mapper ends its stack window where main's original caller window
    ends. Entry auxv separation therefore follows even on a fresh heap. -/
theorem entryHeapWindow {l ds H} (cut : CutState l .weights ds H) :
    let s := atPrefix l ds
    let sp := reg s .rsp
    HeapHere (heapEnv l) H 0x418078 (Llama2c.Main.BuildTokenizerSampler.samplerKeep s.external (sp+120))
      s.external sp 1168 1144 := by
  dsimp only
  let sp := reg (atPrefix l ds) .rsp
  have slot : WeightsSlot l ds H (atPrefix l ds) := cut.extra.2.2
  have old := slot.heap
  have win := old.window
  have low := win.low
  have high := win.high
  change 32712 ≤ (sp+120+968).toNat at low
  change (sp+120+968).toNat+56 ≤ Memory.userLimit at high
  have sum : (sp+120+968).toNat=sp.toNat+1088 := by bv_omega
  have lo : 1168≤sp.toNat := by omega
  have bot := rsp_sub_toNat (a:=sp) lo
  have base := win.base
  change (sp+120+968-BitVec.ofNat 64 32712).toNat=(sp+120+968).toNat-32712 at base
  have sub : Within (windowRange sp 1168 1144) (windowRange (sp+120+968) 32712 56) := by
    unfold Within; dsimp only [windowRange]; rw [bot,base,sum]; omega
  have small : Window (atPrefix l ds).external sp 1168 1144 := by
    refine ⟨lo,by omega,win.read.sub sub.1 sub.2,win.write.sub sub.1 ?_,win.injective⟩
    change (sp-BitVec.ofNat 64 1168).toNat+1168 ≤ (sp+120+968-BitVec.ofNat 64 32712).toNat+32712
    rw [bot,base,sum]; omega
  have narrower {x : Range} (gap : NumDisjoint x (windowRange (sp+120+968) 32712 56)) :=
    NumDisjoint.within ⟨Nat.le_refl _,Nat.le_refl _⟩ sub gap
  refine ⟨small,old.inv,old.sys,old.errno,?_,⟨Nat.le_trans sub.2 old.stackOff.low,
    fun _ hr => narrower (old.stackOff.regions _ hr),narrower old.stackOff.ctx,
    fun _ hf => narrower (old.stackOff.statics _ hf)⟩,old.tpOff,old.errnoOff,
    fun zero => (old.auxv zero).window sub,old.keepOff,old.keepMapped⟩
  obtain ⟨limit,side⟩ := old.tpOut
  refine ⟨limit,?_⟩
  change _ ≤ (sp+120+968).toNat-32712 ∨ (sp+120+968).toNat+56 ≤ _ at side
  change _ ≤ sp.toNat-1168 ∨ sp.toNat+1144 ≤ _
  omega

end ProvableZdr.Llama2c.MapWeights
