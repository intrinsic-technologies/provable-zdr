import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.Interior
import ProvableZdr.Llama2c.Main.BuildTransformer.ReturnBlock
import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.LocalPrefix
import ProvableZdr.Llama2c.CallLegs.LocalExpiry
import ProvableZdr.Llama2c.Main.BuildTransformer.TransformerLocal

namespace ProvableZdr.Llama2c.Composition.TransformerEnter
open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open ProvableZdr.Llama2c Llama2c.Main

/-- A counted sequence on the two linked functions with the file backing
    and expiry rule at each instruction, including the last CALL's source. -/
structure Path (n : Nat) (t u : Thread KernelData) : Prop where
  steps : StepsN Img.image n t u
  finish : ∀ {origin}, BuildTokenizerSampler.Files origin t.cursor.store → BuildTokenizerSampler.Files origin u.cursor.store
  proper : ∀ {j v}, j<n → StepsN Img.image j t v →
    v.fn ∈ ["main","build_transformer"] ∧ ExpiryLocal Img.code v.cursor.body ∧
      ∀ {origin}, BuildTokenizerSampler.Files origin t.cursor.store → BuildTokenizerSampler.Files origin v.cursor.store

theorem Path.trans {n k t u v} (left : Path n t u) (right : Path k u v) : Path (n+k) t v := by
  refine ⟨left.steps.trans right.steps,fun h => right.finish (left.finish h),?_⟩
  intro j w before walk
  by_cases first : j<n
  · exact left.proper first walk
  · obtain ⟨name,local_,files⟩ := right.proper (by omega) (ReturnBlock.tail left.steps (by omega) walk)
    exact ⟨name,local_,fun h => files (left.finish h)⟩

theorem Path.localWalk {t u n} (path : Path n t u) :
    CallLegs.LocalExpiry.Walk Img.image n t u :=
  CallLegs.LocalExpiry.Walk.ofSteps path.steps fun run h => (path.proper h run).2.1

private theorem evalFiles {n} {body : Body KernelData n} (ok : BuildTokenizerSampler.BodyKeeps body)
    {scope m k} (finish : transferStore (body.eval (dialect Img.code) scope m)=some k)
    {origin} (files : BuildTokenizerSampler.Files origin m) : BuildTokenizerSampler.Files origin k := by
  induction body generalizing m with
  | terminate t =>
    rw [terminator_store _ _ _ _ _ finish]
    exact files
  | letOp op args tail ih =>
    simp only [Block.eval,dialect_eval] at finish
    split at finish
    · rename_i v m' ev
      exact ih ok.2 finish (ok.1 _ _ _ _ ev _ files)
    · cases finish

theorem Path.ofBlock {t u : Thread KernelData} {F n}
    (registered : Img.image.func t.fn=some F) (name : t.fn ∈ ["main","build_transformer"])
    (entry : t.index=0) (count : (F.counts t.label).length=n) (positive : 0<n)
    (files : BuildTokenizerSampler.BodyKeeps t.cursor.body) (loc : ExpiryLocal Img.code t.cursor.body)
    (go : t.blockStep Img.image = .next u) : Path n t u := by
  have walked := StepsN.of_blockStep registered go
  rw [entry,count,Nat.sub_zero,Nat.max_eq_right (by omega)] at walked
  rw [Thread.blockStep_of_func registered] at go
  refine ⟨walked,fun h => evalFiles files (transfer_store go) h,?_⟩
  intro j v proper path
  have short : t.index+j < (F.counts t.label).length := by omega
  obtain ⟨fn,_,_,local_⟩ := BuildTokenizerSampler.localInsideBlock path registered short loc
  exact ⟨by rwa [fn],local_,fun h => (BuildTokenizerSampler.insideBlock path registered short files h).2⟩

end ProvableZdr.Llama2c.Composition.TransformerEnter
