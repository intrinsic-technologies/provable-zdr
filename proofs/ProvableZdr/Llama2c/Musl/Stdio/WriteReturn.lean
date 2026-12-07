import ProvableZdr.Llama2c.Musl.Stdio.WriteFrame

namespace ProvableZdr.Llama2c.Musl.Stdio.WriteRequest
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs Img StackWords

/-- The six saved GPRs, the caller's return PC and original byte count.
These slots are outside the retry cursor and the mutable iovec words. -/
structure Restore (c : Call) (m : KernelData) : Prop where
  read : ∀ i : Slot, Readable m (slot c i) 8
  slots : ∀ i : Slot, i.val≤6 → memLoad m (slot c i) 64=readSaved i (saved c) (memLoad c.mem (slot c i) 64)
  length : memLoad m (c.rsp-96) 64=count c
  low : c.ret.toNat<Memory.userLimit

theorem Restore.prepared {c fd} (h : Input c fd) (low : c.ret.toNat<Memory.userLimit) : Restore c (prepared c) := by
  refine ⟨fun i => (frame c).readable (h.room.read i),?_,h.load 12,low⟩
  intro i hi
  have cases_ : ∀ j : Slot, j.val≤6 → j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 := by decide
  rcases cases_ i hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact h.load _

theorem Restore.keep {c m out W} (h : Restore c m) (frame : KeptBytes m out W)
    (apart : ∀ i : Slot, i.val≤6 ∨ i=12 → ∀ r∈W, Apart m (slot c i) 8 r.1 r.2) : Restore c out := by
  have same (i : Slot) (ok : i.val≤6 ∨ i=12) := frame.load (n:=64) (h.read i).1 (apart i ok)
  exact ⟨fun i => frame.readable (h.read i),fun i hi => (same i (.inl hi)).trans (h.slots i hi),
    (same 12 (.inr rfl)).trans h.length,h.low⟩

theorem epilogue {c v m} (sp : word v 4=c.rsp-104) (controls : savedControls v=savedControls c.args)
    (h : Restore c m) : ∃ o, ExecWithin image 8 (block 6 Fn.__stdio_write.b6 v m []) o ∧ c.Returns o ∧
      word o.values 0=word v 0 ∧ o.store=m := by
  have a : c.rsp-104+56=c.rsp-48 := by bv_omega
  have b : c.rsp-104+64=c.rsp-40 := by bv_omega
  have d : c.rsp-104+72=c.rsp-32 := by bv_omega
  have e : c.rsp-104+80=c.rsp-24 := by bv_omega
  have f : c.rsp-104+88=c.rsp-16 := by bv_omega
  have g : c.rsp-104+96=c.rsp-8 := by bv_omega
  have j : c.rsp-104+104=c.rsp := by bv_omega
  have k : c.rsp-104+112=c.rsp+8 := by bv_omega
  have zero : slot c (0 : Slot)=c.rsp := by simp [slot]
  have tag := h.slots 0 (by decide)
  change memLoad m (slot c (0 : Slot)) 64=memLoad c.mem (slot c (0 : Slot)) 64 at tag
  rw [zero] at tag
  change memLoad m c.rsp 64=c.ret at tag
  have rd : Readable m c.rsp 8 := by simpa [slot] using h.read 0
  have done_ : ∃ o, (block 6 Fn.__stdio_write.b6 v m []).blockStep image=.done o ∧ c.Returns o ∧
      word o.values 0=word v 0 ∧ o.store=m := by
    rw [Thread.blockStep_enter lookup,Fn.__stdio_write.b6_eval]
    unfold word at sp
    simp only [sp,a,b,d,e,f,g,j,k]
    erw [ite_eq_left (h.read 6),ite_eq_left (h.read 5),ite_eq_left (h.read 4),
      ite_eq_left (h.read 3),ite_eq_left (h.read 2),ite_eq_left (h.read 1)]
    simp only [tag,rd,h.low,and_self,↓reduceIte,Thread.transfer_returned,Thread.ret_nil]
    exact ⟨_,rfl,⟨rfl,rfl,h.slots 6 (by decide),h.slots 5 (by decide),h.slots 4 (by decide),
      h.slots 3 (by decide),h.slots 2 (by decide),h.slots 1 (by decide),controls⟩,rfl,rfl⟩
  obtain ⟨o,step,ret,result,mem⟩ := done_
  exact ⟨o,ExecWithin.doneAt lookup step (by decide : (Fn.__stdio_write.counts 6).length≤8),ret,result,mem⟩

end ProvableZdr.Llama2c.Musl.Stdio.WriteRequest
