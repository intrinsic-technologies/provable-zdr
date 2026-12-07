import ProvableZdr.Llama2c.Musl.Stdio.OverflowMode

namespace ProvableZdr.Llama2c.Musl.Stdio.Overflow
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM Img StackWords

structure ExitFrame (c : Call) (m : KernelData) : Prop where
  read : ∀ i : Slot, i.val≤1 → Readable m (slot c i) 8
  word : ∀ i : Slot, i.val≤1 → memLoad m (slot c i) 64=if i=0 then c.ret else ProvableZdr.Llama2c.word c.args 3
  low : c.ret.toNat<Memory.userLimit
  byteRead : Readable m (byteSlot c) 1
  byteVal : memLoad m (byteSlot c) 8=byte c

theorem Entry.exitStaged {c} (h : Entry c) : ExitFrame c (staged c) := by
  have fr := stageFrame c
  have push := KeptBytes.store c.mem (slot c (1 : Slot)) (word c.args 3)
  have wr := push.writable h.byteWrite
  refine ⟨fun i _ => fr.readable (h.room.read i),?_,h.ret.2,fr.readable h.byteRead,memLoad_memStore_kernel code _ _ (by decide) (by decide) _ wr⟩
  intro i hi
  have after : memLoad (staged c) (slot c i) 64=memLoad (pushed c) (slot c i) 64 := by
    apply (KeptBytes.store (pushed c) (byteSlot c) (byte c)).load (h.room.read i).1
    intro w hw; obtain rfl := List.mem_singleton.mp hw
    exact Apart.of_space' push.space (h.slotByte i (by intro eq; subst i; contradiction))
  rw [after]
  by_cases zero : i=0
  · subst i; rw [ite_eq_left rfl]
    have keep := push.load (a:=slot c (0 : Slot)) (n:=64) (h.room.read 0).1 (by
      intro w hw; obtain rfl := List.mem_singleton.mp hw; exact h.room.apart 0 1 (by decide))
    simpa [pushed,slot,Call.ret] using keep
  · have index : i=1 := Fin.ext (by have ne : i.val≠0 := fun eq => zero (Fin.ext eq); omega)
    subst i; rw [ite_eq_right zero]
    exact memLoad_memStore_kernel code _ _ (by decide) (by decide) _ (h.room.write 1 (by decide))

theorem ExitFrame.kept {c m k ws} (e : ExitFrame c m) (fr : KeptBytes m k ws)
    (slotAway : ∀ i : Slot, i.val≤1 → ∀ w∈ws, Apart m (slot c i) 8 w.1 w.2)
    (byteAway : ∀ w∈ws, Apart m (byteSlot c) 1 w.1 w.2) : ExitFrame c k :=
  ⟨fun i hi => fr.readable (e.read i hi),fun i hi => (fr.load (e.read i hi).1 (slotAway i hi)).trans (e.word i hi),
    e.low,fr.readable e.byteRead,(fr.load e.byteRead.1 byteAway).trans e.byteVal⟩

theorem Entry.modeAway {c} (h : Entry c) {p n} (file : Apart c.mem p n (fp c) fileBytes)
    (stack : Apart c.mem p n (childSlot c) 8) (w) (hw : w∈modeWrites c) : Apart (staged c) p n w.1 w.2 := by
  apply Apart.of_space' (stageFrame c).space
  simp only [modeWrites,List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl
  · exact stack
  · exact h.file.apartFrame file 136 4 (by decide) (by decide)
  · exact h.file.apartFrame file 8 16 (by decide) (by decide)
  · exact h.file.apartFrame file 56 8 (by decide) (by decide)
  · exact h.file.apartFrame file 32 16 (by decide) (by decide)

theorem Entry.exitSetup {c} (h : Entry c) : ExitFrame c (setup c) := by
  unfold setup; split
  · apply h.exitStaged.kept (modeFrame c)
    · intro i hi; exact h.modeAway (h.separate i) (h.room.apart i 4 (by intro eq; subst i; contradiction))
    · exact h.modeAway h.byteApart (h.slotByte 4 (by decide)).symm
  · exact h.exitStaged

theorem finish {c v m} (r : Live c v) (frame : ExitFrame c m) :
    ∃ o, ExecWithin image 3 (block 11 Fn.__overflow.b11 v m) o ∧ c.Returns o ∧ word o.values 0=word v 0 ∧ o.store=m := by
  have save : Value.get 64 v[4]+16=slot c (1 : Slot) := by change word v 4+16=_; rw [r.sp]; unfold slot; dsimp; bv_omega
  have ret : Value.get 64 v[4]+24=slot c (0 : Slot) := by change word v 4+24=_; rw [r.sp]; unfold slot; dsimp; bv_omega
  have val : memLoad m (slot c (0 : Slot)) 64=c.ret := frame.word 0 (by decide)
  have step : ∃ o, (block 11 Fn.__overflow.b11 v m).blockStep image=.done o ∧ c.Returns o ∧ word o.values 0=word v 0 ∧ o.store=m := by
    rw [Thread.blockStep_enter lookup,Fn.__overflow.b11_eval,save,ret]
    simp only [frame.read 1 (by decide),frame.read 0 (by decide),val,frame.low,and_self,↓reduceIte,Thread.transfer_returned,Thread.ret_nil]
    refine ⟨?_,?done,?_⟩
    case done => rfl
    refine ⟨⟨rfl,?_,frame.word 1 (by decide),r.bp,r.r12,r.r13,r.r14,r.r15,r.ctrl⟩,rfl,rfl⟩
    change Value.get 64 v[4]+32=c.rsp+8
    change word v 4+32=c.rsp+8; rw [r.sp]; bv_omega
  obtain ⟨o,go,post⟩ := step
  exact ⟨o,ExecWithin.doneAt lookup go (by decide),post⟩

end ProvableZdr.Llama2c.Musl.Stdio.Overflow
