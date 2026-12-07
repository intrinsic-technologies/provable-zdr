import X86Proofs.Refine.Lemma.Norm
import ProvableZdr.Mallocng.Common
import ProvableZdr.Llama2c.Img.Evals162
import ProvableZdr.Llama2c.Img.Evals166

/-! Entry dispatch and the immediate return of `__libc_free`. -/

namespace ProvableZdr.Mallocng.Free

open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs ProvableZdr.Llama2c.Img
open ProvableZdr.Llama2c (Regs word Call CalleeSavedKept ExecWithin)

set_option maxRecDepth 8192

theorem func_free : image.func "__libc_free" = some (Fn.__libc_free.ir place___libc_free) :=
  Image.ofList_func (code := code) namesNodup (e := ⟨Fn.__libc_free.fn, place___libc_free⟩)
    (i := entries.findIdx (fun e => e.fn.name == "__libc_free")) rfl

noncomputable abbrev blk (b : Nat) (body : Placement → Body KernelData) (v : Regs)
    (m : KernelData) (s : List (Frame KernelData)) : Thread KernelData :=
  ⟨"__libc_free", b, 0, ⟨v, body place___libc_free, m⟩, s⟩

macro "free_jump" : tactic => `(tactic|
  (simp only [Thread.transfer_jump_local, Thread.enter_of_func func_free,
    Fn.__libc_free.ir, Table.reduceGet?, Option.map_some, Thread.Outcome.ofOption_some]; rfl))

theorem enter0 (v : Regs) (m : KernelData) (s : List (Frame KernelData)) :
    Thread.enterFn image "__libc_free" v m s = some (blk 0 Fn.__libc_free.b0 v m s) := by
  rw [Thread.enterFn_of_func func_free]; rfl

/-- `test rdi,rdi` sends a null pointer straight to the return. -/
theorem b0_step (v : Regs) (m : KernelData) (s : List (Frame KernelData)) :
    ∃ w, (blk 0 Fn.__libc_free.b0 v m s).blockStep image = .next
        (if word v 7 = 0 then blk 38 Fn.__libc_free.b38 w m s else blk 1 Fn.__libc_free.b1 w m s) ∧
      word w 7 = word v 7 ∧ word w 4 = word v 4 ∧ CalleeSavedKept v w ∧ w[22] = v[22] := by
  rw [Thread.blockStep_enter func_free, Fn.__libc_free.b0_eval]
  simp only [word, X86Proofs.Refine.testFlags_ZF, BitVec.and_self]
  by_cases h : Value.get 64 v[7] = 0
  · simp only [h, beq_self_eq_true, ↓reduceIte]
    refine ⟨?_, ?step, ?_⟩
    case step => free_jump
    exact ⟨h, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl⟩
  · simp only [beq_eq_false_iff_ne.mpr h, Bool.false_eq_true, h, ↓reduceIte]
    refine ⟨?_, ?step, ?_⟩
    case step => free_jump
    exact ⟨rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl⟩

theorem b38_return (c : Call) (ret : c.Returnable) :
    ∃ o, (blk 38 Fn.__libc_free.b38 c.args c.mem []).blockStep image = .done o ∧
      c.Returns o ∧ o.store = c.mem ∧ o.values[22] = c.args[22] := by
  have rd : Readable c.mem (Value.get 64 c.args[4]) 8 := ret.1
  have low : (memLoad c.mem (Value.get 64 c.args[4]) 64).toNat < Memory.userLimit := ret.2
  rw [Thread.blockStep_enter func_free, Fn.__libc_free.b38_eval]
  simp only [rd, low, and_self, ↓reduceIte, Thread.transfer_returned, Thread.ret_nil]
  exact ⟨_, rfl, ⟨rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩, rfl, rfl⟩

theorem null_run (c : Call) (nil : word c.args 7 = 0) (ret : c.Returnable) :
    ∃ o, ExecWithin image 3 (blk 0 Fn.__libc_free.b0 c.args c.mem []) o ∧
      c.Returns o ∧ o.store = c.mem ∧ o.values[22] = c.args[22] := by
  obtain ⟨w, step, _, sp, saved, df⟩ := b0_step c.args c.mem []
  rw [ite_eq_left nil] at step
  let d : Call := ⟨w, c.mem⟩
  have rsp : d.rsp = c.rsp := sp
  have pc : d.ret = c.ret := congrArg (fun a => memLoad c.mem a 64) rsp
  obtain ⟨o, doneStep, back, mem, pass⟩ := b38_return d
    ⟨by change Readable c.mem d.rsp 8; rw [rsp]; exact ret.1, pc ▸ ret.2⟩
  exact ⟨o, ExecWithin.step func_free (N := 2) (B := 1) (by decide) (by decide) step
    (ExecWithin.doneAt func_free doneStep (by decide)),
    ⟨back.1.trans (by rw [pc]), back.2.1.trans (by rw [rsp]), saved.trans back.2.2⟩, mem, pass.trans df⟩

end ProvableZdr.Mallocng.Free
