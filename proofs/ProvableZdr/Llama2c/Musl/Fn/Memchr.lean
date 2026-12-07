import ProvableZdr.Llama2c.Img.Evals340
import ProvableZdr.Llama2c.Img.Evals341
import ProvableZdr.Llama2c.Img.Evals342
import ProvableZdr.Llama2c.Basic.Common
import ProvableZdr.Llama2c.Musl.Fn.WordScan

namespace ProvableZdr.Llama2c.Memchr
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img

set_option maxRecDepth 8192 in
theorem lookup : image.func "memchr" = some (Fn.memchr.ir place_memchr) :=
  Image.ofList_func (code := code) namesNodup (e := ⟨Fn.memchr.fn, place_memchr⟩)
    (i := entries.findIdx (fun e => e.fn.name == "memchr")) rfl

noncomputable abbrev block (b : Nat) (f : Placement → Body KernelData) (v : Regs)
    (m : KernelData) : Thread KernelData := ⟨"memchr",b,0,⟨v,f place_memchr,m⟩,[]⟩

/-- A zero search length returns null at every address, even when the start
pointer is unmapped. Only the caller's return slot must be readable. -/
def emptySpec : FnSpec KernelData where
  Ctx := Call
  pre c v m := c.Holds v m ∧ c.Returnable ∧ word v 2 = 0
  post c o := c.Returns o ∧ o.store = c.mem ∧ word o.values 0 = 0

theorem aligned_nil (c : Call) (v : Regs) (ret : c.Returnable)
    (keep : Keep c.args v) (len : word v 2 = 0) :
    ∃ o, ExecWithin image 4 (block 7 Fn.memchr.b7 v c.mem) o ∧ emptySpec.post c o := by
  have jump : ∃ w, (block 7 Fn.memchr.b7 v c.mem).blockStep image =
      .next (block 8 Fn.memchr.b8 w c.mem) ∧ Keep v w ∧ word w 0 = 0 := by
    rw [Thread.blockStep_enter lookup,Fn.memchr.b7_eval]
    unfold word at len
    rw [len]
    change ∃ w, Thread.transfer _ _ _ _ (.jump _) = _ ∧ _
    simp only [Thread.transfer_jump_local,Thread.enter_of_func lookup,Fn.memchr.ir,Table.reduceGet?,
      Option.map_some,Thread.Outcome.ofOption_some]
    exact ⟨_,rfl,Keep.refl _,rfl⟩
  obtain ⟨w,step,same,value⟩ := jump
  have k := keep.trans same
  have read : Readable c.mem (Value.get 64 w[4]) 8 := k.2.1 ▸ ret.1
  have low : (memLoad c.mem (Value.get 64 w[4]) 64).toNat < Memory.userLimit := k.2.1 ▸ ret.2
  refine ⟨?_,(StepsLe.blockAt lookup step (by decide : max 1 (Fn.memchr.counts 7).length ≤ 3)).exec
    (ExecWithin.doneAt lookup ?done (by decide : (Fn.memchr.counts 8).length ≤ 1)),?_⟩
  case done =>
    rw [Thread.blockStep_enter lookup,Fn.memchr.b8_eval]
    simp only [read,low,and_self,↓reduceIte,Thread.transfer_returned,Thread.ret_nil]
    rfl
  exact ⟨(leaf_returns k rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl).1,rfl,value⟩

theorem unaligned_nil (c : Call) (v : Regs) (ret : c.Returnable)
    (keep : Keep c.args v) (len : word v 2 = 0) :
    ∃ o, ExecWithin image 4 (block 3 Fn.memchr.b3 v c.mem) o ∧ emptySpec.post c o := by
  have jump : ∃ w, (block 3 Fn.memchr.b3 v c.mem).blockStep image =
      .next (block 23 Fn.memchr.b23 w c.mem) ∧ Keep v w := by
    rw [Thread.blockStep_enter lookup,Fn.memchr.b3_eval]
    unfold word at len
    rw [len]
    change ∃ w, Thread.transfer _ _ _ _ (.jump _) = _ ∧ _
    simp only [Thread.transfer_jump_local,Thread.enter_of_func lookup,Fn.memchr.ir,Table.reduceGet?,
      Option.map_some,Thread.Outcome.ofOption_some]
    exact ⟨_,rfl,Keep.refl _⟩
  obtain ⟨w,step,same⟩ := jump
  have k := keep.trans same
  have read : Readable c.mem (Value.get 64 w[4]) 8 := k.2.1 ▸ ret.1
  have low : (memLoad c.mem (Value.get 64 w[4]) 64).toNat < Memory.userLimit := k.2.1 ▸ ret.2
  refine ⟨?_,(StepsLe.blockAt lookup step (by decide : max 1 (Fn.memchr.counts 3).length ≤ 2)).exec
    (ExecWithin.doneAt lookup ?done (by decide : (Fn.memchr.counts 23).length ≤ 2)),?_⟩
  case done =>
    rw [Thread.blockStep_enter lookup,Fn.memchr.b23_eval]
    simp only [read,low,and_self,↓reduceIte,Thread.transfer_returned,Thread.ret_nil]
    rfl
  exact ⟨(leaf_returns k rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl).1,rfl,rfl⟩

theorem empty_within : SatisfiesWithin image "memchr" emptySpec (fun _ => 9) := by
  rintro c _ _ ⟨⟨rfl,rfl⟩,ret,len⟩
  let entry := block 0 Fn.memchr.b0 c.args c.mem
  have entered : Thread.enterFn image "memchr" c.args c.mem [] = some entry := by
    rw [Thread.enterFn_of_func lookup]; rfl
  have start : ∃ u, entry.blockStep image = .next (block 2 Fn.memchr.b2 u c.mem) ∧
      Keep c.args u ∧ word u 2 = 0 := by
    rw [Thread.blockStep_enter lookup,Fn.memchr.b0_eval]
    simp only [Thread.transfer_jump_local,Thread.enter_of_func lookup,Fn.memchr.ir,
      Table.reduceGet?,Option.map_some,Thread.Outcome.ofOption_some]
    exact ⟨_,rfl,Keep.refl _,len⟩
  obtain ⟨u,start,ku,zero⟩ := start
  have branch : ∃ w, (block 2 Fn.memchr.b2 u c.mem).blockStep image = .next
      (if (word u 1).setWidth 8 &&& 7 = 0 then block 7 Fn.memchr.b7 w c.mem else block 3 Fn.memchr.b3 w c.mem) ∧
      Keep u w ∧ word w 2 = 0 := by
    rw [Thread.blockStep_enter lookup,Fn.memchr.b2_eval]
    simp only [word,testFlags,Option.getD_some,beq_iff_eq]
    by_cases z : (Value.get 64 u[1]).setWidth 8 &&& 7 = 0 <;> simp only [z,↓reduceIte,Thread.transfer_jump_local,Thread.enter_of_func lookup,Fn.memchr.ir,
      Table.reduceGet?,Option.map_some,Thread.Outcome.ofOption_some] <;> exact ⟨_,rfl,Keep.refl _,zero⟩
  obtain ⟨w,path,kw,zw⟩ := branch
  have p := (StepsLe.blockAt lookup start (by decide : max 1 (Fn.memchr.counts 0).length ≤ 3)).trans
    (StepsLe.blockAt lookup path (by decide : max 1 (Fn.memchr.counts 2).length ≤ 2))
  split at p
  · obtain ⟨o,end_,post⟩ := aligned_nil c w ret (ku.trans kw) zw
    exact ⟨entry,o,entered,p.exec end_,post⟩
  · obtain ⟨o,end_,post⟩ := unaligned_nil c w ret (ku.trans kw) zw
    exact ⟨entry,o,entered,p.exec end_,post⟩

end ProvableZdr.Llama2c.Memchr
