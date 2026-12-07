import ProvableZdr.Mallocng.Calloc.Stack

/-! The return address, RBX, RBP and R12 saved by calloc's prologue. -/

namespace ProvableZdr.Mallocng.Calloc

open X86 X86.Machine X86Proofs X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs ProvableZdr.Llama2c.Img
open ProvableZdr.Llama2c (word Call Regs Range ExecWithin KeptBytes)
open ProvableZdr.Llama2c.StackWords

def Footer (c : Call) (m : KernelData) : Prop :=
  ∀ i : SlotId, i.val ≤ 3 → Readable m (slot c i) 8 ∧
    memLoad m (slot c i) 64 = readSaved i (saveList c) (memLoad c.mem (slot c i) 64)

theorem pushed_footer {c : HeapCall} (hp : HeapPre c c.call.args c.call.mem callocScratch (some (count c.call))) (pc : BitVec 64) :
    Footer c.call (pushed c.call pc) := by
  intro i hi
  have kb := save_kept c.call (entrySaves c.call pc) c.call.mem
  refine ⟨kb.readable ((stack_room hp).read i),?_⟩
  rw [pushed,save_load c.call (stack_room hp) i _ _ rfl (by
    intro x hx; simp only [entrySaves,saveList,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with ((rfl | rfl | rfl) | rfl) <;> dsimp only <;> decide)]
  have ne : i ≠ 4 := fun eq => by subst i; contradiction
  simp [entrySaves,saveList,readSaved,ne]

theorem footer_back {c : Call} {m v} (h : Footer c m) (ret : c.Returnable)
    (rsp : word v 4 = c.rsp - 24) (ctrl : controls v = controls c.args) :
    ∃ o, ExecWithin image 5 (blk 10 Fn.calloc.b10 v m []) o ∧ c.Returns o ∧ word o.values 0 = word v 3 ∧
      o.store = m ∧ o.values[22] = v[22] := by
  have off0 : word v 4 + 24 = slot c (0 : SlotId) := by rw [rsp,slot]; dsimp; bv_omega
  have off1 : word v 4 + 16 = slot c (1 : SlotId) := by rw [rsp,slot]; dsimp; bv_omega
  have off2 : word v 4 + 8 = slot c (2 : SlotId) := by rw [rsp,slot]; dsimp; bv_omega
  have off3 : word v 4 = slot c (3 : SlotId) := rsp
  have r0 := h 0 (by decide); have r1 := h 1 (by decide); have r2 := h 2 (by decide); have r3 := h 3 (by decide)
  have pc : memLoad m (slot c (0 : SlotId)) 64 = c.ret := r0.2.trans (by simp [slot,Call.ret,saveList,readSaved])
  have step : ∃ o, (blk 10 Fn.calloc.b10 v m []).blockStep image = .done o ∧ c.Returns o ∧ word o.values 0 = word v 3 ∧
      o.store = m ∧ o.values[22] = v[22] := by
    rw [Thread.blockStep_enter lookup,Fn.calloc.b10_eval]
    unfold word at off0 off1 off2 off3
    rw [off0,off1,off2,off3,pc]; simp only [r0.1,r1.1,r2.1,r3.1,ret.2,and_self,↓reduceIte,Thread.transfer_returned,Thread.ret_nil]
    refine ⟨_,rfl,⟨rfl,?_,r3.2,r2.2,r1.2,congrArg Prod.fst ctrl,congrArg (fun q => q.2.1) ctrl,
        congrArg (fun q => q.2.2.1) ctrl,congrArg (fun q => q.2.2.2) ctrl⟩,rfl,rfl,rfl⟩
    change slot c (3 : SlotId) + 32 = c.rsp + 8; unfold slot; dsimp; bv_omega
  obtain ⟨o,done_,rest⟩ := step
  exact ⟨o,ExecWithin.doneAt lookup done_ (by decide),rest⟩

theorem clear_rax (v : Regs) (m : KernelData) :
    ∃ w, (blk 9 Fn.calloc.b9 v m []).blockStep image = .next (blk 10 Fn.calloc.b10 w m []) ∧
      word w 3 = 0 ∧ word w 4 = word v 4 ∧ controls w = controls v ∧ w[22] = v[22] := by
  rw [Thread.blockStep_enter lookup,Fn.calloc.b9_eval]
  refine ⟨?_,?jump,?_⟩
  case jump => calloc_jump
  exact ⟨rfl,rfl,rfl,rfl⟩

end ProvableZdr.Mallocng.Calloc
