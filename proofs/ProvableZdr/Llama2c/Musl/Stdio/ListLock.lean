import ProvableZdr.Llama2c.Img.Evals248
import ProvableZdr.Llama2c.Img.Evals349
import ProvableZdr.Llama2c.Img.Evals351
import ProvableZdr.Llama2c.Musl.Fn.Tail
import ProvableZdr.Llama2c.Musl.Stdio.Inv
namespace ProvableZdr.Llama2c
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img


namespace Musl.Stdio.ListLock

def idleSpec (ready : Regs → KernelData → Prop) : FnSpec KernelData where
  Ctx := Call
  pre c v k := c.Holds v k ∧ c.Returnable ∧ ready v k
  post c o := c.Returns o ∧ o.store = c.mem

def lockSpec := idleSpec fun _ k => Readable k 0x417363 1 ∧ memLoad k 0x417363 8 = 0
def unlockSpec := idleSpec fun v k => Readable k (word v 7) 4 ∧ memLoad k (word v 7) 32 = 0
def listUnlockSpec := idleSpec fun _ k => Readable k 0x4177b8 4 ∧ memLoad k 0x4177b8 32 = 0

set_option maxRecDepth 8192 in
private theorem lookup___lock : image.func "__lock" = some (Fn.__lock.ir place___lock) :=
  Image.ofList_func (code := code) namesNodup (e := ⟨Fn.__lock.fn, place___lock⟩)
    (i := entries.findIdx (fun e => e.fn.name == "__lock")) rfl

set_option maxRecDepth 8192 in
private theorem lookup___unlock : image.func "__unlock" = some (Fn.__unlock.ir place___unlock) :=
  Image.ofList_func (code := code) namesNodup (e := ⟨Fn.__unlock.fn, place___unlock⟩)
    (i := entries.findIdx (fun e => e.fn.name == "__unlock")) rfl

set_option maxRecDepth 8192 in
private theorem lookup___ofl_unlock : image.func "__ofl_unlock" = some (Fn.__ofl_unlock.ir place___ofl_unlock) :=
  Image.ofList_func (code := code) namesNodup (e := ⟨Fn.__ofl_unlock.fn, place___ofl_unlock⟩)
    (i := entries.findIdx (fun e => e.fn.name == "__ofl_unlock")) rfl

theorem lock_within : SatisfiesWithin image "__lock" lockSpec (fun _ => 4) := by
  rintro c _ _ ⟨⟨rfl, rfl⟩, ret, read, zero⟩
  change Call at c
  let t : Thread KernelData := ⟨"__lock", 0, 0, ⟨c.args, Fn.__lock.b0 place___lock, c.mem⟩, []⟩
  have entry : Thread.enterFn image "__lock" c.args c.mem [] = some t := by
    rw [Thread.enterFn_of_func lookup___lock]; rfl
  have idle : ∃ v, t.blockStep image = .next ⟨"__lock", 3, 0, ⟨v, Fn.__lock.b3 place___lock, c.mem⟩, []⟩ ∧ Keep c.args v := by
    refine ⟨?_, ?step, ?_⟩
    case step =>
      rw [Thread.blockStep_enter lookup___lock, Fn.__lock.b0_eval]
      have address : place___lock.pc Fn.__lock.code 0 + 7 + (place___lock.rel32 Fn.__lock.code 0).signExtend 64 = 0x417363 := rfl
      rw [address]
      simp only [read, zero, ↓reduceIte]
      change Thread.transfer _ _ _ _ (.jump _) = _
      simp only [Thread.transfer_jump_local, Thread.enter_of_func lookup___lock, Fn.__lock.ir,
        Table.reduceGet?, Option.map_some, Thread.Outcome.ofOption_some]
      rfl
    exact Keep.refl _
  obtain ⟨v, step, keep⟩ := idle
  have rr : Readable c.mem (Value.get 64 v[4]) 8 := by rw [keep.2.1]; exact ret.1
  have low : (memLoad c.mem (Value.get 64 v[4]) 64).toNat < Memory.userLimit := by rw [keep.2.1]; exact ret.2
  refine ⟨t, ?_, entry, ExecWithin.step lookup___lock (N := 3) (by decide) (by decide) step
    (ExecWithin.doneAt lookup___lock ?finish (by decide : (Fn.__lock.counts 3).length ≤ 1)), ?_⟩
  case finish =>
    rw [Thread.blockStep_enter lookup___lock, Fn.__lock.b3_eval]
    simp only [rr, low, and_self, ↓reduceIte, Thread.transfer_returned, Thread.ret_nil]
    rfl
  exact leaf_returns keep rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

theorem unlock_within : SatisfiesWithin image "__unlock" unlockSpec (fun _ => 4) := by
  rintro c _ _ ⟨⟨rfl, rfl⟩, ret, read, zero⟩
  change Call at c
  let t : Thread KernelData := ⟨"__unlock", 0, 0, ⟨c.args, Fn.__unlock.b0 place___unlock, c.mem⟩, []⟩
  have entry : Thread.enterFn image "__unlock" c.args c.mem [] = some t := by
    rw [Thread.enterFn_of_func lookup___unlock]; rfl
  have idle : ∃ v, t.blockStep image = .next ⟨"__unlock", 1, 0, ⟨v, Fn.__unlock.b1 place___unlock, c.mem⟩, []⟩ ∧ Keep c.args v := by
    refine ⟨?_, ?step, ?_⟩
    case step =>
      rw [Thread.blockStep_enter lookup___unlock, Fn.__unlock.b0_eval]
      unfold word at read zero
      simp only [read, zero, ↓reduceIte]
      change Thread.transfer _ _ _ _ (.jump _) = _
      simp only [Thread.transfer_jump_local, Thread.enter_of_func lookup___unlock, Fn.__unlock.ir,
        Table.reduceGet?, Option.map_some, Thread.Outcome.ofOption_some]
      rfl
    exact Keep.refl _
  obtain ⟨v, step, keep⟩ := idle
  have rr : Readable c.mem (Value.get 64 v[4]) 8 := by rw [keep.2.1]; exact ret.1
  have low : (memLoad c.mem (Value.get 64 v[4]) 64).toNat < Memory.userLimit := by rw [keep.2.1]; exact ret.2
  refine ⟨t, ?_, entry, ExecWithin.step lookup___unlock (N := 3) (by decide) (by decide) step
    (ExecWithin.doneAt lookup___unlock ?finish (by decide : (Fn.__unlock.counts 1).length ≤ 1)), ?_⟩
  case finish =>
    rw [Thread.blockStep_enter lookup___unlock, Fn.__unlock.b1_eval]
    simp only [rr, low, and_self, ↓reduceIte, Thread.transfer_returned, Thread.ret_nil]
    rfl
  exact leaf_returns keep rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

theorem list_unlock_within : SatisfiesWithin image "__ofl_unlock" listUnlockSpec (fun _ => 6) := by
  rintro c _ _ ⟨⟨rfl, rfl⟩, ret, ready⟩
  change Call at c
  let t : Thread KernelData := ⟨"__ofl_unlock", 0, 0, ⟨c.args, Fn.__ofl_unlock.b0 place___ofl_unlock, c.mem⟩, []⟩
  have entry : Thread.enterFn image "__ofl_unlock" c.args c.mem [] = some t := by
    rw [Thread.enterFn_of_func lookup___ofl_unlock]; rfl
  have turn : ∃ v, t.blockStep image = .ofOption (Thread.enterFn image "__unlock" v c.mem []) ∧
      Keep c.args v ∧ word v 7 = 0x4177b8 := by
    refine ⟨?_, ?step, ?_⟩
    case step => rw [Thread.blockStep_enter lookup___ofl_unlock, Fn.__ofl_unlock.b0_eval, Thread.transfer_jump_fn]
    exact ⟨Keep.refl _, rfl⟩
  obtain ⟨v, step, keep, arg⟩ := turn
  obtain ⟨u, o, ent, run, post, mem⟩ := unlock_within ⟨v, c.mem⟩ v c.mem
    ⟨⟨rfl,rfl⟩, keep.tail_returnable ret, by change Readable c.mem (word v 7) 4 ∧ memLoad c.mem (word v 7) 32 = 0; rw [arg]; exact ready⟩
  rw [ent] at step
  exact ⟨t, o, entry, ExecWithin.step lookup___ofl_unlock (N := 2) (by decide) (by decide) step run,
    keep.tail_returns post, mem⟩

theorem list_unlock_ready {session owns files phase k} (h : StdioInv session owns files phase k)
    (c : Call) (mem : c.mem = k) (ret : c.Returnable) : listUnlockSpec.pre c c.args k :=
  ⟨⟨rfl, mem.symm⟩, ret, h.listLock⟩

end Musl.Stdio.ListLock
end ProvableZdr.Llama2c
