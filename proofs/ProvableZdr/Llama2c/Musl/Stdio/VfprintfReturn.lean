import ProvableZdr.Llama2c.Musl.Stdio.VfprintfEntry
import ProvableZdr.Llama2c.Img.Evals333
import ProvableZdr.Llama2c.Img.Evals334

namespace ProvableZdr.Llama2c.Musl.Stdio.Vfprintf
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img StackWords

def savedReg (c : Call) (i : Slot) : Ptr := readSaved i (spills c) (memLoad c.mem (slot c i) 64)

structure Footer (c : Call) (m : KernelData) : Prop where
  read : ∀ i : Slot, i.val≤6 → Readable m (slot c i) 8
  value : ∀ i : Slot, i.val≤6 → memLoad m (slot c i) 64=savedReg c i
  low : c.ret.toNat<Memory.userLimit

theorem Footer.pushed {c} (room : StackWords.Room 52 c) (low : c.ret.toNat<Memory.userLimit) : Footer c (pushed c) := by
  refine ⟨fun i _ => (save_kept c (spills c) c.mem).readable (room.read i),?_,low⟩
  intro i _
  apply save_load c room i _ _ rfl
  intro q h; simp only [spills,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp

theorem Footer.kept {c m m' ws} (f : Footer c m) (fr : KeptBytes m m' ws)
    (away : ∀ i : Slot, i.val≤6 → ∀ w∈ws, Apart m (slot c i) 8 w.1 w.2) : Footer c m' :=
  ⟨fun i h => fr.readable (f.read i h),fun i h => (fr.load (f.read i h).1 (away i h)).trans (f.value i h),f.low⟩

set_option maxHeartbeats 700000 in
theorem finish {c m v} (f : Footer c m) (sp : word v 4=base c) (ctrl : savedControls v=savedControls c.args) :
    ∃ o, ExecWithin image 9 (block 14 Fn.vfprintf.b14 v m) o ∧ c.Returns o ∧
      word o.values 0=((word v 15).setWidth 32).setWidth 64 ∧ o.store=m := by
  have addr (i : Slot) (n : Nat) (sum : n+8*i.val=408) : Value.get 64 v[4]+BitVec.ofNat 64 n=slot c i := by
    change word v 4+BitVec.ofNat 64 n=_; rw [sp]; unfold base slot
    have b := congrArg (BitVec.ofNat 64) sum; rw [BitVec.ofNat_add] at b; bv_omega
  have a6 : Value.get 64 v[4]+360=slot c (6 : Slot) := addr 6 360 rfl
  have a5 : Value.get 64 v[4]+368=slot c (5 : Slot) := addr 5 368 rfl
  have a4 : Value.get 64 v[4]+376=slot c (4 : Slot) := addr 4 376 rfl
  have a3 : Value.get 64 v[4]+384=slot c (3 : Slot) := addr 3 384 rfl
  have a2 : Value.get 64 v[4]+392=slot c (2 : Slot) := addr 2 392 rfl
  have a1 : Value.get 64 v[4]+400=slot c (1 : Slot) := addr 1 400 rfl
  have a0 : Value.get 64 v[4]+408=slot c (0 : Slot) := addr 0 408 rfl
  have last : memLoad m (slot c (0 : Slot)) 64=c.ret := by simpa [savedReg,readSaved,spills,slot,Call.ret] using f.value 0 (by decide)
  have esp : Value.get 64 v[4]+416=c.rsp+8 := by change word v 4+416=_; rw [sp]; unfold base; bv_omega
  have step : ∃ o, (block 14 Fn.vfprintf.b14 v m).blockStep image=.done o ∧ c.Returns o ∧
      word o.values 0=((word v 15).setWidth 32).setWidth 64 ∧ o.store=m := by
    rw [Thread.blockStep_enter lookup,Fn.vfprintf.b14_eval]
    rw [a6,a5,a4,a3,a2,a1,a0,esp]
    rw [ite_eq_left (f.read 6 (by decide)),ite_eq_left (f.read 5 (by decide)),ite_eq_left (f.read 4 (by decide)),
      ite_eq_left (f.read 3 (by decide)),ite_eq_left (f.read 2 (by decide)),ite_eq_left (f.read 1 (by decide)),last,
      ite_eq_left ⟨f.read 0 (by decide),f.low⟩]
    simp only [Thread.transfer_returned,Thread.ret_nil]
    refine ⟨_,rfl,⟨rfl,rfl,?_,?_,?_,?_,?_,?_,ctrl⟩,rfl,rfl⟩
    all_goals first | exact f.value 6 (by decide) | exact f.value 5 (by decide) | exact f.value 4 (by decide) |
      exact f.value 3 (by decide) | exact f.value 2 (by decide) | exact f.value 1 (by decide)
  obtain ⟨o,go,post⟩ := step
  exact ⟨o,ExecWithin.doneAt lookup go (by decide),post⟩

/-- A rejected dry format selects the C int -1 before the common epilogue. -/
theorem negative {c m v} (f : Footer c m) (sp : word v 4=base c) (ctrl : savedControls v=savedControls c.args) :
    ∃ o, ExecWithin image 11 (block 26 Fn.vfprintf.b26 v m) o ∧ c.Returns o ∧ word o.values 0=0xffffffff ∧ o.store=m := by
  have step : ∃ w, (block 26 Fn.vfprintf.b26 v m).blockStep image=.next (block 14 Fn.vfprintf.b14 w m) ∧
      word w 4=base c ∧ savedControls w=savedControls c.args ∧ word w 15=0xffffffff := by
    rw [Thread.blockStep_enter lookup,Fn.vfprintf.b26_eval]; exact ⟨_,rfl,sp,ctrl,rfl⟩
  obtain ⟨w,go,stack,control,rv⟩ := step
  obtain ⟨o,done_,abi,value,store⟩ := finish f stack control
  exact ⟨o,(StepsLe.blockAt lookup go (n:=2) (by decide)).exec done_,abi,by rw [value,rv]; rfl,store⟩

end ProvableZdr.Llama2c.Musl.Stdio.Vfprintf
