import ProvableZdr.Llama2c.Musl.Stdio.FflushWindow

namespace ProvableZdr.Llama2c.Musl.Stdio.Fflush
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img StackWords

structure ExitFrame (c : Call) (m : KernelData) : Prop where
  read : ∀ i : Slot, i.val≤3 → Readable m (slot c i) 8
  saved : ∀ i : Slot, i.val≤3 → memLoad m (slot c i) 64=readSaved i (spills c) (memLoad c.mem (slot c i) 64)
  low : c.ret.toNat<Memory.userLimit

theorem ExitFrame.pushed {c} (h : Entry c) (ret : c.Returnable) : ExitFrame c (pushed c) := by
  refine ⟨fun i _ => (pushFrame c).readable (h.room.read i),?_,ret.2⟩
  intro i _
  apply save_load c h.room i _ _ rfl
  intro x hx; simp only [spills,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl <;> dsimp <;> decide

theorem ExitFrame.kept {c m k ws} (e : ExitFrame c m) (f : KeptBytes m k ws)
    (apart : ∀ i : Slot, i.val≤3 → ∀ w∈ws, Apart m (slot c i) 8 w.1 w.2) : ExitFrame c k :=
  ⟨fun i hi => f.readable (e.read i hi),fun i hi => (f.load (e.read i hi).1 (apart i hi)).trans (e.saved i hi),e.low⟩

theorem ExitFrame.clear {c m} (e : ExitFrame c m) (h : Entry c) (view : Memory.space m=Memory.space c.mem) :
    ExitFrame c (cleared m (fp c)) := by
  apply e.kept (clearFrame m _)
  intro i _ w hw; apply Apart.of_space' view
  simp only [clearWrites,List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl|rfl|rfl
  · exact h.file.apartFrame (h.apart i) 56 8 (by decide) (by decide)
  · exact h.file.apartFrame (h.apart i) 32 16 (by decide) (by decide)
  · exact h.file.apartFrame (h.apart i) 8 16 (by decide) (by decide)

abbrev Out := CFG.Output Value KernelData Reg.count

theorem finish {c v m} (k : Kept c v) (e : ExitFrame c m) :
    ∃ o, ExecWithin image 5 (block 9 Fn.fflush.b9 v m) o ∧ c.Returns o ∧
      word o.values 0=((word v 5).setWidth 32).setWidth 64 ∧ o.store=m := by
  have a3 : Value.get 64 v[4]=slot c (3 : Slot) := k.sp
  have a2 : Value.get 64 v[4]+8=slot c (2 : Slot) := by rw [a3]; unfold slot; dsimp; bv_omega
  have a1 : Value.get 64 v[4]+16=slot c (1 : Slot) := by rw [a3]; unfold slot; dsimp; bv_omega
  have a0 : Value.get 64 v[4]+24=slot c (0 : Slot) := by rw [a3]; unfold slot; dsimp; bv_omega
  have ret : memLoad m (slot c (0 : Slot)) 64=c.ret := by simpa [readSaved,spills,slot,Call.ret] using e.saved 0 (by decide)
  have step : ∃ o, (block 9 Fn.fflush.b9 v m).blockStep image=.done o ∧ c.Returns o ∧
      word o.values 0=((word v 5).setWidth 32).setWidth 64 ∧ o.store=m := by
    rw [Thread.blockStep_enter lookup,Fn.fflush.b9_eval,a2,a1,a0]
    simp only [a3,e.read 3 (by decide),e.read 2 (by decide),e.read 1 (by decide),e.read 0 (by decide),ret,
      e.low,and_self,↓reduceIte,Thread.transfer_returned,Thread.ret_nil]
    refine ⟨?_,?done,?_⟩
    case done => rfl
    refine ⟨⟨rfl,?_,e.saved 3 (by decide),e.saved 2 (by decide),e.saved 1 (by decide),k.r13,k.r14,k.r15,k.ctrl⟩,rfl,rfl⟩
    change slot c (3 : Slot)+32=c.rsp+8; unfold slot; dsimp; bv_omega
  obtain ⟨o,done_,post⟩ := step
  exact ⟨o,ExecWithin.doneAt lookup done_ (by decide),post⟩

/-- On a represented output FILE the read window is empty. A successful
flush therefore clears the windows, restores three saved registers, and
returns zero without attempting the seek callback. -/
theorem clearReturn {c v m} (h : Entry c) (e : ExitFrame c m) (view : Memory.space m=Memory.space c.mem)
    (r : Registers c v) (empty : consumed m (fp c)) :
    ∃ o, ExecWithin image 16 (block 5 Fn.fflush.b5 v m) o ∧ c.Returns o ∧ word o.values 0=0 ∧ o.store=cleared m (fp c) := by
  have file := WriteRequest.fileAccessOfSpace h.file view
  obtain ⟨w,test,wr,_,_⟩ := readTest r file []
  rw [ite_eq_left empty] at test
  obtain ⟨x,update,xk,zero⟩ := clear wr file []
  obtain ⟨o,ep,abi,result,store⟩ := finish xk (e.clear h view)
  have path := ((StepsLe.blockAt lookup test (by decide : max 1 (Fn.fflush.counts 5).length≤4)).trans update).exec ep
  exact ⟨o,path,abi,by rw [result,zero]; rfl,store⟩

end ProvableZdr.Llama2c.Musl.Stdio.Fflush
