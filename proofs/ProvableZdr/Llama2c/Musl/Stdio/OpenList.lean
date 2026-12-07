import ProvableZdr.Llama2c.Img.Evals247
import ProvableZdr.Llama2c.Musl.Stdio.ListLock

namespace ProvableZdr.Llama2c.Musl.Stdio.OpenList
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img

set_option maxRecDepth 8192 in
private theorem lookup : image.func "__ofl_lock" = some (Fn.__ofl_lock.ir place___ofl_lock) :=
  Image.ofList_func (code := code) namesNodup (e := ⟨Fn.__ofl_lock.fn, place___ofl_lock⟩)
    (i := entries.findIdx (fun e => e.fn.name == "__ofl_lock")) rfl

private noncomputable abbrev block (b : Nat) (f : Placement → Body KernelData) (v : Regs) (m : KernelData) :
    Thread KernelData := ⟨"__ofl_lock",b,0,⟨v,f place___ofl_lock,m⟩,[]⟩

def saved (c : Call) := memStore c.mem (c.rsp-16) (0x408d79 : BitVec 64)

def spec : FnSpec KernelData where
  Ctx := Call
  pre c v m := c.Holds v m ∧ c.Returnable ∧ Readable m (c.rsp-16) 8 ∧ Writable code m (c.rsp-16) 8 ∧
    Apart m c.rsp 8 (c.rsp-16) 8 ∧ Readable m 0x417363 1 ∧ memLoad m 0x417363 8 = 0 ∧
    Apart m 0x417363 1 (c.rsp-16) 8
  post c o := c.Returns o ∧ o.store = saved c ∧ word o.values 0 = 0x4177c0

/-- Return the address of the open-file list head. Only the return-address
word pushed for __lock can change. The callee fast path executes no store. -/
theorem within : SatisfiesWithin image "__ofl_lock" spec (fun _ => 11) := by
  rintro c _ _ ⟨⟨rfl,rfl⟩, ret, rd, wr, sep, flagR, flag, apart⟩
  change Call at c
  let pc : BitVec 64 := 0x408d79
  have k : KeptBytes c.mem (saved c) [(c.rsp-16,8)] := KeptBytes.store _ _ _
  have entered : Thread.enterFn image "__ofl_lock" c.args c.mem [] = some (block 0 Fn.__ofl_lock.b0 c.args c.mem) := by
    rw [Thread.enterFn_of_func lookup]; rfl
  have call_ : ∃ u, (block 0 Fn.__ofl_lock.b0 c.args c.mem).blockStep image =
      .ofOption (Thread.enterFn image "__lock" u (saved c) [.call "__ofl_lock" 1 (some ⟨64,pc⟩)]) ∧
      word u 4 = c.rsp-16 ∧ CalleeSavedKept c.args u := by
    rw [Thread.blockStep_enter lookup, Fn.__ofl_lock.b0_eval]
    erw [ite_eq_left wr]
    exact ⟨_, rfl, rfl, CalleeSavedKept.refl _⟩
  obtain ⟨u, call_, sp, callee⟩ := call_
  let inner : Call := ⟨u,saved c⟩
  have pcIn : inner.ret = pc := by
    change memLoad (saved c) (word u 4) 64 = pc
    rw [sp]
    exact memLoad_memStore_kernel code c.mem _ (by decide) (by decide) _ wr
  have pre : ListLock.lockSpec.pre inner u (saved c) := by
    refine ⟨⟨rfl,rfl⟩, ⟨?_,by rw [pcIn]; decide⟩, k.readable flagR, ?_⟩
    · change Readable (saved c) (word u 4) 8
      rw [sp]; exact k.readable rd
    · rw [k.load (n := 8) flagR.1 (by simpa using apart), flag]
  obtain ⟨o, ⟨returns, mem⟩, resume⟩ := StepsLe.call ListLock.lock_within lookup call_ pre
  have accept : Frame.accepts (some ⟨64,pc⟩) o.tag = true := by rw [returns.1,pcIn]; rfl
  have ent : Thread.enter image "__ofl_lock" 1 o.values o.store [] = some (block 1 Fn.__ofl_lock.b1 o.values o.store) := by
    simp [Thread.enter_of_func lookup, Fn.__ofl_lock.ir]
  have called := resume _ accept ent
  have origin : word o.values 4 + 8 = c.rsp := by
    rw [returns.2.1]; change word u 4+8+8 = c.rsp; rw [sp]; bv_omega
  have old : memLoad o.store c.rsp 64 = c.ret := by
    rw [mem]; exact k.load ret.1.1 (by simpa using sep)
  have finish : ∃ z, (block 1 Fn.__ofl_lock.b1 o.values o.store).blockStep image = .done z ∧ spec.post c z := by
    rw [Thread.blockStep_enter lookup, Fn.__ofl_lock.b1_eval]
    have rd' : Readable o.store c.rsp 8 := by rw [mem]; exact k.readable ret.1
    have low := ret.2
    unfold word at origin
    erw [origin]
    simp only [rd', old, low, and_self, ↓reduceIte, Thread.transfer_returned, Thread.ret_nil]
    refine ⟨_, rfl, ⟨rfl, ?_, callee.trans returns.2.2⟩, mem, rfl⟩
    change Value.get 64 o.values[4] + 16 = c.rsp+8
    bv_omega
  obtain ⟨z, step, post⟩ := finish
  refine ⟨_,z,entered,(called.exec (ExecWithin.doneAt lookup step (by decide : (Fn.__ofl_lock.counts 1).length ≤ 3))).mono ?_, post⟩
  change 3 + (4+1) + 3 ≤ 11
  decide

/-- The actual list-lock word is framed when its four bytes are physically
apart from the caller's return-address spill. -/
theorem lock_preserved {c : Call} {o} (post : spec.post c o)
    (apart : Apart c.mem 0x4177b8 4 (c.rsp-16) 8) :
    memLoad o.store 0x4177b8 32 = memLoad c.mem 0x4177b8 32 := by
  rw [post.2.1]
  exact memLoad_memStore_apart_kernel c.mem _ (by decide) apart

end ProvableZdr.Llama2c.Musl.Stdio.OpenList
