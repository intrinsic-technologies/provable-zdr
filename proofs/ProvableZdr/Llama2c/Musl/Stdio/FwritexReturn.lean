import ProvableZdr.Llama2c.Musl.Stdio.FwritexCopy
import ProvableZdr.Llama2c.Musl.Stdio.FwritexSpace

namespace ProvableZdr.Llama2c.Musl.Stdio.Fwritex
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img StackWords

structure ExitFrame (c : Call) (m : KernelData) : Prop where
  read : ∀ i : Slot, i.val≤5 → Readable m (slot c i) 8
  saved : ∀ i : Slot, i.val≤5 → memLoad m (slot c i) 64=readSaved i (spills c) (memLoad c.mem (slot c i) 64)
  low : c.ret.toNat<Memory.userLimit

theorem ExitFrame.pushed {c} (e : Entry c) (ret : c.Returnable) : ExitFrame c (pushed c) := by
  refine ⟨fun i _ => (pushFrame c).readable (e.room.read i),?_,ret.2⟩
  intro i _
  apply save_load c e.room i _ _ rfl
  intro x hx
  simp only [spills,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl <;> dsimp <;> decide

theorem ExitFrame.kept {c m k ws} (e : ExitFrame c m) (f : KeptBytes m k ws)
    (apart : ∀ i : Slot, i.val≤5 → ∀ w∈ws, Apart m (slot c i) 8 w.1 w.2) : ExitFrame c k :=
  ⟨fun i hi => f.readable (e.read i hi),fun i hi => (f.load (e.read i hi).1 (apart i hi)).trans (e.saved i hi),e.low⟩

theorem stackAt {c v} (sp : word v 4=c.rsp-40) (i : Slot) (n : Nat) (h : n+8*i.val=40) :
    Value.get 64 v[4]+BitVec.ofNat 64 n=slot c i := by
  change word v 4+_=_
  rw [sp]; unfold slot
  have eq := congrArg (BitVec.ofNat 64) h
  rw [BitVec.ofNat_add] at eq; bv_omega

/-- All five saved general registers, the caller's return address and
stack, and the untouched R15 and control state survive the return. -/
theorem finish {c v m} (e : ExitFrame c m) (sp : word v 4=c.rsp-40)
    (high : word v 15=word c.args 15) (ctrl : savedControls v=savedControls c.args) :
    ∃ o, ExecWithin image 6 (block 6 Fn.__fwritex.b6 v m) o ∧ c.Returns o ∧ word o.values 0=word v 0 ∧ o.store=m := by
  have step : ∃ o, (block 6 Fn.__fwritex.b6 v m).blockStep image = .done o ∧ c.Returns o ∧ word o.values 0=word v 0 ∧ o.store=m := by
    rw [Thread.blockStep_enter lookup,Fn.__fwritex.b6_eval]
    have first : Value.get 64 v[4]=slot c (5 : Slot) := by simpa using stackAt sp 5 0 (by decide)
    have a4 : Value.get 64 v[4]+8=slot c (4 : Slot) := stackAt sp 4 8 (by decide)
    have a3 : Value.get 64 v[4]+16=slot c (3 : Slot) := stackAt sp 3 16 (by decide)
    have a2 : Value.get 64 v[4]+24=slot c (2 : Slot) := stackAt sp 2 24 (by decide)
    have a1 : Value.get 64 v[4]+32=slot c (1 : Slot) := stackAt sp 1 32 (by decide)
    have a0 : Value.get 64 v[4]+40=slot c (0 : Slot) := stackAt sp 0 40 (by decide)
    have target : memLoad m (slot c (0 : Slot)) 64=c.ret := by simpa [spills,readSaved,slot,Call.ret] using e.saved 0 (by decide)
    rw [a4,a3,a2,a1,a0]
    simp only [first,e.read 5 (by decide),e.read 4 (by decide),e.read 3 (by decide),e.read 2 (by decide),
      e.read 1 (by decide),e.read 0 (by decide),target,e.low,and_self,↓reduceIte,Thread.transfer_returned,Thread.ret_nil]
    refine ⟨?_,?done,?_⟩
    case done => rfl
    refine ⟨⟨rfl,?_,e.saved 5 (by decide),e.saved 4 (by decide),e.saved 3 (by decide),e.saved 2 (by decide),e.saved 1 (by decide),high,ctrl⟩,rfl,rfl⟩
    change slot c (5 : Slot)+48=c.rsp+8; unfold slot; dsimp; bv_omega
  obtain ⟨o,done_,post⟩ := step
  exact ⟨o,ExecWithin.doneAt lookup done_ (by decide),post⟩

/-- The fall-through after memcpy adds the copied byte count to wpos
and returns the entire __fwritex request through the common epilogue. -/
theorem writeCursor {c v m} (fpEq : word v 12=fp c) (file : FileAccess m (fp c)) (s : List (Frame KernelData)) :
    let dest := fp c+40
    let next := writePos c m+word v 14
    let k := memStore m dest next
    ∃ w, (block 5 Fn.__fwritex.b5 v m s).blockStep image = .next (block 6 Fn.__fwritex.b6 w k s) ∧
      word w 0=word v 13 ∧ word w 4=word v 4 ∧ word w 15=word v 15 ∧ savedControls w=savedControls v ∧
      KeptBytes m k [(dest,8)] ∧ writePos c k=next := by
  dsimp only
  have wr := file.writeAt 40 8 (by decide) (by decide)
  change Value.get 64 v[12]=fp c at fpEq
  rw [Thread.blockStep_enter lookup,Fn.__fwritex.b5_eval,fpEq,image_code]
  change Writable code m (fp c+40) 8 at wr
  simp only [wr,↓reduceIte,Thread.transfer_jump_local,Thread.enter_of_func lookup,Fn.__fwritex.ir,
    Table.reduceGet?,Option.map_some,Thread.Outcome.ofOption_some]
  exact ⟨_,rfl,rfl,rfl,rfl,rfl,KeptBytes.store _ _ _,memLoad_memStore_kernel code _ _ (by decide) (by decide) _ wr⟩

end ProvableZdr.Llama2c.Musl.Stdio.Fwritex
