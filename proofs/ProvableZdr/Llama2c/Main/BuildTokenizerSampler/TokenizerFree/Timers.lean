import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.TokenizerFree.Admission
import ProvableZdr.Llama2c.Main.BuildTransformer.ReturnMemory
import ProvableZdr.Llama2c.Main.BuildTransformer.Expiry

namespace ProvableZdr.Llama2c.Main.BuildTokenizerSampler.TokenizerFree
open X86 X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.VM Spec Composition Composition.Concrete Mallocng
open Llama2c.Calls Llama2c.BuildTokenizer Llama2c.BuildTokenizer.Machine
open Composition.CallLegs

theorem retimeState {l c I t sorted i m m' H}
    (h : Free.State (freePlan l c I t sorted) i m H) (times : ReturnStores m m') :
    Free.State (freePlan l c I t sorted) i m' H := by
  induction times with
  | start => exact h
  | expire _ found target armed tm ih =>
    obtain ⟨memory,allocs,frame⟩ := ih
    obtain ⟨rd,table,score,index,count,bank,bx,bp,ret,vocab,cells⟩ := memory
    refine ⟨⟨rd,table,score,index,count,bank,bx,bp,ret,vocab,cells⟩,allocs,?_⟩
    obtain ⟨here,kept,owns,image⟩ := frame
    exact ⟨heapHereAfterExpiry here _ _ _ tm,kept,owns,image⟩

end ProvableZdr.Llama2c.Main.BuildTokenizerSampler.TokenizerFree
