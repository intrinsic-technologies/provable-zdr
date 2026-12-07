import ProvableZdr.Llama2c.Musl.Stdio.FgetsEntry
import ProvableZdr.Llama2c.Musl.Stdio.UflowFrame

namespace ProvableZdr.Llama2c.Musl.Stdio.Fgets
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img StackWords

def allSpills (c : Call) : List (Slot × Ptr) := spills c ++ [(10,0x408786)]

theorem called_save (c : Call) : called c = save c (allSpills c) c.mem := by
  rw [allSpills,save_append]; rfl

theorem called_frame (c : Call) : KeptBytes c.mem (called c) (ranges c (allSpills c)) :=
  called_save c ▸ save_kept c (allSpills c) c.mem

theorem Child.guard {c inner} (child : Child c inner) (e : Entry c) : inner.ret = 0x408786 := by
  change memLoad inner.mem inner.rsp 64 = _
  rw [child.sp,child.mem]
  exact memLoad_memStore_kernel code (pushed c) _ (by decide) (by decide) _ ((pushed_frame c).writable (e.room.write 10 (by decide)))

theorem hardwareReturn (o : Uflow.Out) (s : List (Frame KernelData)) (tag : o.tag = some ⟨64,0x408786⟩) :
    Thread.ret image (frames s) o = .next (block 29 Fn.fgets.b29 o.values o.store s) := by
  unfold frames
  rw [Thread.ret_call,tag,ite_eq_left (by decide),Thread.enter_of_func lookup]; rfl

structure ExitFrame (c : Call) (m : KernelData) : Prop where
  read : ∀ i : Slot, i.val ≤ 6 → Readable m (slot c i) 8
  saved : ∀ i : Slot, i.val ≤ 6 → memLoad m (slot c i) 64 =
    readSaved i (allSpills c) (memLoad c.mem (slot c i) 64)
  low : c.ret.toNat < Memory.userLimit

structure Resume (c : Call) (op : Uflow.Input) (inner : Call) : Prop where
  ready : Uflow.Ready ⟨inner,op⟩
  keeps : ∀ i : Slot, i.val ≤ 6 → Uflow.Keeps ⟨inner,op⟩ (slot c i) 8

theorem Child.restore {c op inner out rs} (child : Child c inner) (e : Entry c) (ret : c.Returnable)
    (resume : Resume c op inner) (post : Uflow.Post ⟨inner,op⟩ out rs) :
    ExitFrame c out.store ∧ Registers c out.values ∧ word out.values 12 = Fgets.dest c ∧ word out.values 15 = 511 := by
  obtain ⟨view,_,load⟩ := post.boundary resume.ready
  have before : Memory.space inner.mem = Memory.space c.mem := child.mem ▸ (called_frame c).space
  have all := view.trans before
  have nz : ∀ x ∈ allSpills c, x.1 ≠ 0 := by
    intro x hx
    simp only [allSpills,spills,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> dsimp only <;> decide
  have saved (i : Slot) (hi : i.val ≤ 6) := load (slot c i) 64 (e.room.read i).1 (resume.keeps i hi)
  obtain ⟨_,sp,bx,_,r12,r13,r14,r15,control⟩ := post.1
  refine ⟨⟨fun i _ => ⟨(e.room.read i).1,Accessible.of_space' all (e.room.read i).2⟩,?_,ret.2⟩,
    ⟨bx.trans child.bx,?_,r13.trans child.dest,r14.trans child.lock,control.trans child.ctrl⟩,r12.trans child.pos,r15.trans child.left⟩
  · intro i hi
    rw [saved i hi,child.mem,called_save]
    exact save_load c e.room i _ _ rfl nz
  · rw [sp,child.sp]; unfold slot; dsimp; bv_omega

theorem epilogue_step {c v m} (frame : ExitFrame c m) (sp : word v 4 = c.rsp-72)
    (control : savedControls v = savedControls c.args) :
    ∃ o, (block 26 Fn.fgets.b26 v m).blockStep image = .done o ∧ c.Returns o ∧ word o.values 0 = word v 0 ∧ o.store = m := by
  rw [Thread.blockStep_enter lookup,Fn.fgets.b26_eval]
  have loc (i : Slot) (n : Nat) (h : n + 8*i.val = 72) :
      Value.get 64 v[4] + BitVec.ofNat 64 n = slot c i := by
    change word v 4 + _ = _; rw [sp]; unfold slot
    have eq := congrArg (BitVec.ofNat 64) h
    rw [BitVec.ofNat_add] at eq; bv_omega
  have a6 : Value.get 64 v[4] + 24 = slot c (6 : Slot) := loc 6 24 (by decide)
  have a5 : Value.get 64 v[4] + 32 = slot c (5 : Slot) := loc 5 32 (by decide)
  have a4 : Value.get 64 v[4] + 40 = slot c (4 : Slot) := loc 4 40 (by decide)
  have a3 : Value.get 64 v[4] + 48 = slot c (3 : Slot) := loc 3 48 (by decide)
  have a2 : Value.get 64 v[4] + 56 = slot c (2 : Slot) := loc 2 56 (by decide)
  have a1 : Value.get 64 v[4] + 64 = slot c (1 : Slot) := loc 1 64 (by decide)
  have a0 : Value.get 64 v[4] + 72 = slot c (0 : Slot) := loc 0 72 (by decide)
  have target : memLoad m (slot c (0 : Slot)) 64 = c.ret := by
    simpa [allSpills,spills,readSaved,slot,Call.ret] using frame.saved 0 (by decide)
  simp only [a6,a5,a4,a3,a2,a1,a0,frame.read 6 (by decide),frame.read 5 (by decide),frame.read 4 (by decide),
    frame.read 3 (by decide),frame.read 2 (by decide),frame.read 1 (by decide),frame.read 0 (by decide),target,
    frame.low,and_self,↓reduceIte,Thread.transfer_returned,Thread.ret_nil]
  refine ⟨?_,?done,?_⟩
  case done => rfl
  refine ⟨⟨rfl,?_,frame.saved 6 (by decide),frame.saved 5 (by decide),frame.saved 4 (by decide),
    frame.saved 3 (by decide),frame.saved 2 (by decide),frame.saved 1 (by decide),control⟩,rfl,rfl⟩
  change word v 4+80 = c.rsp+8; rw [sp]; bv_omega

theorem epilogue {c v m} (frame : ExitFrame c m) (sp : word v 4 = c.rsp-72)
    (control : savedControls v = savedControls c.args) :
    ∃ o, ExecWithin image 8 (block 26 Fn.fgets.b26 v m) o ∧ c.Returns o ∧ word o.values 0 = word v 0 ∧ o.store = m := by
  obtain ⟨o,step,post⟩ := epilogue_step frame sp control
  exact ⟨o,ExecWithin.doneAt lookup step (by decide : (Fn.fgets.counts 26).length ≤ 8),post⟩

end ProvableZdr.Llama2c.Musl.Stdio.Fgets
