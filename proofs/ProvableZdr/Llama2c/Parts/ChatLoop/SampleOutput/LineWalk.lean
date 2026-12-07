import ProvableZdr.Llama2c.Parts.ChatLoop.SampleOutput.Block
import ProvableZdr.Llama2c.ChatLoop.Output.NewlineSites

namespace ProvableZdr.Llama2c.Parts.ChatLoop.SampleOutput
open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Llama2c.ChatLoop Llama2c.ChatLoop.Output Llama2c.ChatLoop.Output.Newline Llama2c.Main.BuildTokenizerSampler
open Img.Fn.chat
open ForwardSite (lookup)
open Compute.Greedy (Site)
set_option maxRecDepth 16000

private theorem keeps21 : BodyKeeps (b21 Img.place_chat) := by check_file_body b21
private theorem keeps44 : BodyKeeps (b44 Img.place_chat) := by check_file_body b44
theorem pushLine (s : Site) (v : Regs) (m : KernelData)
    (slot : Musl.Fmt.Region m (word v 4-8) 8) :
    ∃ c, WalkLe 3 (start (.eos s) v m []) (called (.eos s) c []) ∧ Args (.eos s) v m c := by
  have wr : Writable Img.image.code m (v[4].get 64-8) 8 := slot.write
  let n := memStore m (word v 4-8) (pc (.eos s))
  have move : ∃ a, (start (.eos s) v m []).blockStep Img.image=.next (called (.eos s) ⟨a,n⟩ []) ∧ word a 7=10 ∧ word a 4=word v 4-8 ∧
      a[3]=v[3] ∧ a[5]=v[5] ∧ a[12]=v[12] ∧ a[13]=v[13] ∧ a[14]=v[14] ∧ word a 15=nextToken (.eos s) v ∧
      savedControls a=savedControls v ∧ a[22]=v[22] := by
    cases s
    all_goals simp only [start,atAction,newlineLabel,newlineBody,Thread.blockStep_enter lookup]
    all_goals first | rw [b21_eval] | rw [b44_eval] | rw [b46_eval]
    all_goals dsimp only
    all_goals rw [ite_eq_left wr,Thread.transfer_call_fn,Thread.enterFn_of_func Musl.Stdio.Putchar.lookup,Thread.enter_of_func Musl.Stdio.Putchar.lookup]
    all_goals exact ⟨_,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  obtain ⟨a,path,arg,sp,bx,bp,count,sampler,eot,token,ctrl,df⟩ := move
  have tag : (Call.ret ⟨a,n⟩)=pc (.eos s) := by
    change memLoad n (word a 4) 64=_; rw [sp]; exact memLoad_memStore_kernel Img.code _ _ (by decide) (by decide) _ slot.write
  have low : (pc (.eos s)).toNat<Memory.userLimit := by cases s <;> decide
  have readable : Readable n (word a 4) 8 := by rw [sp]; exact (slot.store _ _).read
  refine ⟨⟨a,n⟩,?_,arg,sp,tag,⟨readable,tag ▸ low⟩,rfl,bx,bp,count,sampler,eot,token,ctrl,df⟩
  exact chatBlockRun rfl rfl rfl path (by cases s <;> first | exact keeps21 | exact keeps44)
    (by cases s <;> exact of_decide_eq_true rfl) (by cases s <;> exact of_decide_eq_true rfl)

end ProvableZdr.Llama2c.Parts.ChatLoop.SampleOutput
