import ProvableZdr.Mallocng.Free.Calls
import ProvableZdr.Mallocng.NtfNested
import ProvableZdr.Mallocng.AllocMeta.Frame
import ProvableZdr.Llama2c.Img.Evals165

/-! The entry frame, pure call to `get_meta`, and the common restoring epilogue. -/

namespace ProvableZdr.Mallocng.Free

open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM ProvableZdr.Llama2c.Img
open ProvableZdr.Llama2c (Regs word Call StepsLe ExecWithin KeptBytes Range AllInjective NumDisjoint savedControls)

set_option maxRecDepth 8192

noncomputable abbrev save4 (v : Regs) (m : KernelData) := memStore (memStore (memStore
  (memStore m (word v 4 - 8) (word v 13)) (word v 4 - 16) (word v 12))
  (word v 4 - 24) (word v 5)) (word v 4 - 32) (word v 3)

noncomputable abbrev getMetaPC := place___libc_free.pc Fn.__libc_free.code 9
noncomputable abbrev pushed (v : Regs) (m : KernelData) := memStore (save4 v m) (word v 4 - 48) getMetaPC

def saveWrites (sp : BitVec 64) : List Range :=
  [(sp - 8, 8), (sp - 16, 8), (sp - 24, 8), (sp - 32, 8), (sp - 48, 8)]

theorem push_footprint (v : Regs) (m : KernelData) :
    KeptBytes m (pushed v m) (saveWrites (word v 4)) :=
  ((((KeptBytes.store m _ _).trans (KeptBytes.store _ _ _)).trans
    (KeptBytes.store _ _ _)).trans (KeptBytes.store _ _ _)).trans (KeptBytes.store _ _ _)

theorem stack_within {c : HeapCall} {v m} (pre : HeapPre c v m freeScratch none)
    {k n : Nat} (depth : k ≤ freeScratch) (fits : n ≤ k) :
    Within (c.call.rsp - BitVec.ofNat 64 k, n) (scratchBase c freeScratch, freeScratch) := by
  have low := pre.stack.1
  have base := ProvableZdr.Llama2c.rsp_sub_toNat low
  have addr := ProvableZdr.Llama2c.rsp_sub_toNat (Nat.le_trans depth low)
  simp only [Within, scratchBase, base, addr]
  omega

theorem stack_keeps_heap {c : HeapCall} {v m m' W} (pre : HeapPre c v m freeScratch none)
    (kb : KeptBytes m m' W) (inside : ∀ w ∈ W, Within w (scratchBase c freeScratch, freeScratch)) :
    HeapInv c.E m' c.H := by
  have apart := pre.scratchApart (scratchBase c freeScratch, freeScratch) (by simp [scratch])
  have fields := pre.inv.1.layout.apart_fields apart.2.2 apart.1.symm apart.2.1
  refine ⟨pre.inv.1, pre.inv.2.1.frame pre.inj kb (fun w hw => ?_), pre.inv.2.2.of_kept kb⟩
  have sub := inside w hw
  exact ⟨Nat.le_trans sub.2 pre.stack.2.1.1, fun f hf => NumDisjoint.within
    ⟨Nat.le_refl _, Nat.le_refl _⟩ sub (fields f hf)⟩

theorem pushed_heap {c : HeapCall} {v m} (pre : HeapPre c c.call.args m freeScratch none)
    (rsp : word v 4 = c.call.rsp) : HeapInv c.E (pushed v m) c.H := by
  apply stack_keeps_heap pre (push_footprint v m)
  intro w hw
  rw [rsp] at hw
  simp only [saveWrites, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl <;>
    exact stack_within pre (by decide) (by decide)

theorem b1_get_meta (v : Regs) (m : KernelData) (s : List (Frame KernelData))
    (write : ∀ k ∈ [8,16,24,32,48], Writable image.code m (word v 4 - BitVec.ofNat 64 k) 8) :
    ∃ u, (blk 1 Fn.__libc_free.b1 v m s).blockStep image =
      .ofOption (Thread.enterFn image "get_meta" u (pushed v m) (.call "__libc_free" 2 (some ⟨64, getMetaPC⟩) :: s)) ∧
      word u 7 = word v 7 ∧ word u 9 = word v 7 ∧ word u 4 = word v 4 - 48 ∧
      ReturnRegs u = ReturnRegs v := by
  have w8 : Writable image.code _ (word v 4 - 8) 8 := write 8 (by simp)
  have w16 : Writable image.code _ (word v 4 - 16) 8 := (write 16 (by simp)).memStore (word v 4 - 8) (word v 13)
  have w24 : Writable image.code _ (word v 4 - 24) 8 := ((write 24 (by simp)).memStore (word v 4 - 8) (word v 13)).memStore (word v 4 - 16) (word v 12)
  have w32 : Writable image.code _ (word v 4 - 32) 8 := (((write 32 (by simp)).memStore (word v 4 - 8) (word v 13)).memStore
    (word v 4 - 16) (word v 12)).memStore (word v 4 - 24) (word v 5)
  have w48 : Writable image.code _ (word v 4 - 48) 8 := ((((write 48 (by simp)).memStore (word v 4 - 8) (word v 13)).memStore
    (word v 4 - 16) (word v 12)).memStore (word v 4 - 24) (word v 5)).memStore (word v 4 - 32) (word v 3)
  simp only [word] at w8 w16 w24 w32 w48
  rw [Thread.blockStep_enter func_free, Fn.__libc_free.b1_eval]
  simp only [w8, w16, w24, w32, w48, ↓reduceIte]
  refine ⟨?_, ?step, ?_⟩
  case step => rfl
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem b21_return (v : Regs) (m : KernelData)
    (read : ∀ k ∈ [8,16,24,32,40], Readable m (word v 4 + BitVec.ofNat 64 k) 8)
    (low : (memLoad m (word v 4 + 40) 64).toNat < Memory.userLimit) :
    ∃ o, (blk 21 Fn.__libc_free.b21 v m []).blockStep image = .done o ∧ o.store = m ∧
      o.tag = some ⟨64, memLoad m (word v 4 + 40) 64⟩ ∧ word o.values 4 = word v 4 + 48 ∧
      word o.values 3 = memLoad m (word v 4 + 8) 64 ∧ word o.values 5 = memLoad m (word v 4 + 16) 64 ∧
      word o.values 12 = memLoad m (word v 4 + 24) 64 ∧ word o.values 13 = memLoad m (word v 4 + 32) 64 ∧
      ReturnRegs o.values = ReturnRegs v := by
  have r8 : Readable m (word v 4 + 8) 8 := read 8 (by simp)
  have r16 : Readable m (word v 4 + 16) 8 := read 16 (by simp)
  have r24 : Readable m (word v 4 + 24) 8 := read 24 (by simp)
  have r32 : Readable m (word v 4 + 32) 8 := read 32 (by simp)
  have r40 : Readable m (word v 4 + 40) 8 := read 40 (by simp)
  simp only [word] at r8 r16 r24 r32 r40 low
  rw [Thread.blockStep_enter func_free, Fn.__libc_free.b21_eval]
  simp only [r8, r16, r24, r32, r40, low, and_self, ↓reduceIte, Thread.transfer_returned, Thread.ret_nil]
  exact ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end ProvableZdr.Mallocng.Free
