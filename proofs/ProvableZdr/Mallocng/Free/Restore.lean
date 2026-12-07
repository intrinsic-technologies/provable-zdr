import ProvableZdr.Mallocng.Free.Stack

/-! The five saved words consumed by the free epilogue. -/

namespace ProvableZdr.Mallocng.Free

open X86 X86.Machine X86Proofs X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs ProvableZdr.Llama2c.Img
open ProvableZdr.Llama2c (Regs word Call StepsLe ExecWithin KeptBytes AllInjective NumDisjoint Range savedControls)

set_option maxRecDepth 8192

def stackWord (c : Call) (k : Nat) := c.rsp - BitVec.ofNat 64 k

def saveValue (c : Call) (k : Nat) :=
  if k = 8 then word c.args 13 else if k = 16 then word c.args 12 else if k = 24 then word c.args 5
  else if k = 32 then word c.args 3 else c.ret

def Restorable (c : Call) (m : KernelData) : Prop :=
  ∀ k ∈ [0,8,16,24,32], Readable m (stackWord c k) 8 ∧ memLoad m (stackWord c k) 64 = saveValue c k

theorem stackWord_low {c : HeapCall} (pre : HeapPre c c.call.args c.call.mem freeScratch none)
    {k : Nat} (hk : k ≤ freeScratch) :
    (stackWord c.call k).toNat + 8 ≤ Memory.userLimit := by
  rw [stackWord, ProvableZdr.Llama2c.rsp_sub_toNat (Nat.le_trans hk pre.stack.1)]
  have := pre.ret.1.1; omega

theorem stackWord_apart {c : HeapCall} (pre : HeapPre c c.call.args c.call.mem freeScratch none)
    {i j : Nat} (hi : i ≤ freeScratch) (hj : j ≤ freeScratch) (gap : i + 8 ≤ j ∨ j + 8 ≤ i) :
    NumDisjoint (stackWord c.call i,8) (stackWord c.call j,8) := by
  unfold NumDisjoint stackWord
  simp only [ProvableZdr.Llama2c.rsp_sub_toNat (Nat.le_trans hi pre.stack.1), ProvableZdr.Llama2c.rsp_sub_toNat (Nat.le_trans hj pre.stack.1)]
  have a := pre.stack.1; omega

theorem pushed_restorable {c : HeapCall} (pre : HeapPre c c.call.args c.call.mem freeScratch none) :
    Restorable c.call (pushed c.call.args c.call.mem) := by
  have read (k : Nat) (hn : k ∈ [0,8,16,24,32]) : Readable c.call.mem (stackWord c.call k) 8 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
    rcases hn with rfl | hk
    · simpa [stackWord] using pre.ret.1
    have b : k ≤ freeScratch ∧ 8 ≤ k := by rcases hk with rfl | rfl | rfl | rfl <;> decide
    have sub := stack_within pre b.1 b.2
    exact pre.stack.2.1.sub sub.1 sub.2
  have write (k : Nat) (le : k ≤ freeScratch) (ge : 8 ≤ k) :
      Writable c.E.code c.call.mem (stackWord c.call k) 8 := by
    have sub := stack_within pre le ge
    exact pre.stack.2.2.sub sub.1 sub.2
  have probe (m : KernelData) (hm : Memory.space m = Memory.space c.call.mem)
      (k j : Nat) (kl : k ≤ freeScratch) (jl : j ≤ freeScratch) (jg : 8 ≤ j)
      (gap : k = j ∨ k + 8 ≤ j ∨ j + 8 ≤ k) (x : BitVec 64) :
      memLoad (memStore m (stackWord c.call j) x) (stackWord c.call k) 64 =
        if k = j then x else memLoad m (stackWord c.call k) 64 := by
    by_cases eq : k = j
    · subst k; rw [ite_eq_left rfl]
      apply memLoad_memStore_kernel c.E.code _ _ (by decide) (by decide)
      obtain ⟨lo, acc, apart⟩ := write j jl jg
      exact ⟨lo, ProvableZdr.Llama2c.Accessible.of_space' hm acc, fun x hx => ProvableZdr.Llama2c.Apart.of_space' hm (apart x hx)⟩
    · rw [ite_eq_right eq]
      exact ProvableZdr.Llama2c.load_store_apart pre.inj hm (stackWord_low pre kl) (stackWord_low pre jl)
        (stackWord_apart pre kl jl (gap.resolve_left eq))
  intro k hk
  refine ⟨(push_footprint _ _).readable (read k hk), ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  unfold pushed save4
  change memLoad (memStore (memStore (memStore (memStore (memStore _ (stackWord c.call 8) _)
    (stackWord c.call 16) _) (stackWord c.call 24) _) (stackWord c.call 32) _) (stackWord c.call 48) _) (stackWord c.call k) 64 = _
  rcases hk with rfl | rfl | rfl | rfl | rfl <;>
    simp (disch := first | decide | simp only [space_memStore]) only [probe] <;> simp [saveValue, stackWord, Call.ret]

theorem Restorable.of_kept {c : Call} {m m' W} (h : Restorable c m) (kb : KeptBytes m m' W)
    (inj : AllInjective m) (apart : ∀ k ∈ [0,8,16,24,32], ∀ w ∈ W,
      w.1.toNat + w.2 ≤ Memory.userLimit ∧ NumDisjoint (stackWord c k,8) w) : Restorable c m' := by
  intro k hk
  have old := h k hk
  exact ⟨kb.readable old.1, (kb.load_disj inj old.1.1 (apart k hk)).trans old.2⟩

theorem restored_return {c : Call} {v : Regs} {m} (h : Restorable c m) (ret : c.Returnable)
    (sp : word v 4 = c.rsp - 40) (frame : ReturnRegs v = ReturnRegs c.args) :
    ∃ o, ExecWithin image 6 (blk 21 Fn.__libc_free.b21 v m []) o ∧ c.Returns o ∧
      o.store = m ∧ o.values[22] = c.args[22] := by
  have atSlot (j k : Nat) (sum : j + k = 40) : word v 4 + BitVec.ofNat 64 j = stackWord c k := by
    rw [sp,stackWord]; have he : BitVec.ofNat 64 j + BitVec.ofNat 64 k = 40 := by rw [← BitVec.ofNat_add, sum]; rfl
    bv_omega
  have eight := atSlot 8 32 rfl
  have sixteen := atSlot 16 24 rfl
  have twentyFour := atSlot 24 16 rfl
  have thirtyTwo := atSlot 32 8 rfl
  have forty : word v 4 + 40 = stackWord c 0 := atSlot 40 0 rfl
  have retWord := h 0 (by simp)
  obtain ⟨o, done_, mem, tag, osp, three, five, twelve, thirteen, kept⟩ := b21_return v m (by
    intro j hj; simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl | rfl | rfl | rfl
    · exact eight ▸ (h 32 (by simp)).1
    · exact sixteen ▸ (h 24 (by simp)).1
    · exact twentyFour ▸ (h 16 (by simp)).1
    · exact thirtyTwo ▸ (h 8 (by simp)).1
    · exact forty ▸ retWord.1)
    (by rw [forty, retWord.2]; exact ret.2)
  have f := kept.trans frame
  refine ⟨o, ExecWithin.doneAt func_free done_ (by decide), ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩, mem, congrArg (fun x => x.2.2.2) f⟩
  · rw [tag, forty, retWord.2]; rfl
  · rw [osp, sp]; bv_omega
  · exact three.trans (eight ▸ (h 32 (by simp)).2)
  · exact five.trans (sixteen ▸ (h 24 (by simp)).2)
  · exact twelve.trans (twentyFour ▸ (h 16 (by simp)).2)
  · exact thirteen.trans (thirtyTwo ▸ (h 8 (by simp)).2)
  · exact congrArg Prod.fst f
  · exact congrArg (fun x => x.2.1) f
  · exact congrArg (fun x => x.2.2.1) f

end ProvableZdr.Mallocng.Free
