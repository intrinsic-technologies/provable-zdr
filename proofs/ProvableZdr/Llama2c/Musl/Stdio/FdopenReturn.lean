import ProvableZdr.Llama2c.Musl.Stdio.OpenDispatch
import ProvableZdr.Llama2c.Musl.Stdio.HeapMemory
import ProvableZdr.Llama2c.Img.Evals420

namespace ProvableZdr.Llama2c.Musl.Stdio.Fdopen
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img StackWords

abbrev Slot := OpenEntry.Slot
abbrev mode := OpenEntry.mode
noncomputable abbrev block (i : Nat) (b : Placement → Body KernelData) (v : Regs) (m : KernelData)
    (s : List (Frame KernelData) := []) : Thread KernelData := ⟨"__fdopen",i,0,⟨v,b place___fdopen,m⟩,s⟩
theorem lookup : image.func "__fdopen"=some (Fn.__fdopen.ir place___fdopen) := OpenEntry.lookup true

/-- The four saved words fetched by the common __fdopen epilogue. -/
structure Footer (c : Call) (m : KernelData) : Prop where
  read : ∀ i : Slot, i.val≤3 → Readable m (slot c i) 8
  pc : memLoad m c.rsp 64=c.ret
  r12 : memLoad m (slot c (1 : Slot)) 64=word c.args 12
  bp : memLoad m (slot c (2 : Slot)) 64=word c.args 5
  bx : memLoad m (slot c (3 : Slot)) 64=word c.args 3

theorem footerAfterMalloc {c} (room : OpenEntry.Entry c) {a : Mallocng.HeapCall} {o H'}
    (mem : a.call.mem=OpenEntry.callMem c true) (inv : Mallocng.HeapInv a.E a.call.mem a.H)
    (post : Mallocng.HeapPost a o H') (foreign : ∀ i : Slot, i.val≤3 → FileHeap.Foreign a.E (slot c i) 8)
    (keep : ∀ i : Slot, i.val≤3 → (slot c i,8)∈a.keep) : Footer c o.store := by
  let xs := OpenEntry.callSpills c true
  have prior := save_kept c xs c.mem
  have kept (i : Slot) (hi : i.val≤3) := FileHeap.savedWord inv post (foreign i hi)
    (mem ▸ prior.readable (room.room.read i)) (keep i hi)
  have nz : ∀ a∈xs, a.1≠0 := by
    simp +decide [xs,OpenEntry.spills,OpenEntry.pushed]
  have loaded (i : Slot) (hi : i.val≤3) :
      memLoad o.store (slot c i) 64=readSaved i xs (memLoad c.mem (slot c i) 64) := by
    rw [(kept i hi).2,mem]; exact save_load c room.room i xs c.mem rfl nz
  have at0 : slot c (0 : Slot)=c.rsp := by simp [slot]
  exact ⟨fun i hi => (kept i hi).1,by have top := loaded 0 (by decide); rw [at0] at top; exact top,
    loaded 1 (by decide),loaded 2 (by decide),loaded 3 (by decide)⟩

structure Remain (c : Call) (v : Regs) : Prop where
  sp : word v 4=slot c (5 : Slot)
  r13 : word v 13=word c.args 13
  r14 : word v 14=word c.args 14
  r15 : word v 15=word c.args 15
  ctrl : savedControls v=savedControls c.args

theorem finish {c m v} (f : Footer c m) (ret : c.Returnable) (h : Remain c v) :
    ∃ o, ExecWithin image 5 (block 21 Fn.__fdopen.b21 v m) o ∧ c.Returns o ∧ word o.values 0=word v 0 ∧ o.store=m := by
  have a (i : Slot) (d : Nat) (sum : 8*i.val+d=40) :
      Value.get 64 v[4]+BitVec.ofNat 64 d=slot c i := by
    change word v 4+_=_; rw [h.sp]; unfold slot; change c.rsp-40+BitVec.ofNat 64 d=c.rsp-BitVec.ofNat 64 (8*i.val)
    have word := congrArg (BitVec.ofNat 64) sum
    rw [BitVec.ofNat_add] at word; bv_omega
  have a3 : Value.get 64 v[4]+16=slot c (3 : Slot) := a 3 16 rfl
  have a2 : Value.get 64 v[4]+24=slot c (2 : Slot) := a 2 24 rfl
  have a1 : Value.get 64 v[4]+32=slot c (1 : Slot) := a 1 32 rfl
  have a0 : Value.get 64 v[4]+40=c.rsp := by change word v 4+40=_; rw [h.sp]; unfold slot; dsimp; bv_omega
  have rd0 := f.read 0 (by decide); have top : slot c (0 : Slot)=c.rsp := by simp [slot]
  rw [top] at rd0
  have done_ : ∃ o, (block 21 Fn.__fdopen.b21 v m).blockStep image=.done o ∧
      c.Returns o ∧ word o.values 0=word v 0 ∧ o.store=m := by
    rw [Thread.blockStep_enter lookup,Fn.__fdopen.b21_eval,a3,a2,a1,a0,ite_eq_left (f.read 3 (by decide)),ite_eq_left (f.read 2 (by decide)),
      ite_eq_left (f.read 1 (by decide)),f.pc,ite_eq_left (And.intro rd0 ret.2)]
    simp only [Thread.transfer_returned,Thread.ret_nil]
    exact ⟨_,rfl,⟨rfl,by change word v 4+48=c.rsp+8; rw [h.sp]; unfold slot; dsimp; bv_omega,
      f.bx,f.bp,f.r12,h.r13,h.r14,h.r15,h.ctrl⟩,rfl,rfl⟩
  obtain ⟨o,z,post⟩ := done_
  exact ⟨o,ExecWithin.doneAt lookup z (by decide),post⟩

/-- A null malloc result follows the real branch to a null FILE result without
touching the heap or the newly opened kernel descriptor. -/
theorem failed {c m v} (f : Footer c m) (ret : c.Returnable) (h : Remain c v) (null : word v 0=0) :
    ∃ o, ExecWithin image 10 (block 3 Fn.__fdopen.b3 v m) o ∧ c.Returns o ∧ word o.values 0=0 ∧ o.store=m := by
  have branch : ∃ u, (block 3 Fn.__fdopen.b3 v m).blockStep image=.next (block 24 Fn.__fdopen.b24 u m) ∧ Remain c u := by
    rw [Thread.blockStep_enter lookup,Fn.__fdopen.b3_eval]
    unfold word at null; rw [null]
    simp only [BitVec.and_self,Refine.testFlags_ZF,beq_self_eq_true,↓reduceIte,Thread.transfer_jump_local,
      Thread.enter_of_func lookup,Fn.__fdopen.ir,Table.reduceGet?,Option.map_some,Thread.Outcome.ofOption_some]
    exact ⟨_,rfl,⟨h.sp,h.r13,h.r14,h.r15,h.ctrl⟩⟩
  obtain ⟨u,go,r⟩ := branch
  have setZero : ∃ w, (block 24 Fn.__fdopen.b24 u m).blockStep image=.next (block 21 Fn.__fdopen.b21 w m) ∧
      word w 0=0 ∧ Remain c w := by
    rw [Thread.blockStep_enter lookup,Fn.__fdopen.b24_eval]
    simp only [Thread.transfer_jump_local,Thread.enter_of_func lookup,Fn.__fdopen.ir,Table.reduceGet?,Option.map_some,Thread.Outcome.ofOption_some]
    exact ⟨_,rfl,rfl,⟨r.sp,r.r13,r.r14,r.r15,r.ctrl⟩⟩
  obtain ⟨w,zero,ax,live⟩ := setZero
  obtain ⟨o,ret_,abi,value,mem⟩ := finish f ret live
  exact ⟨o,(StepsLe.blockAt lookup go (n:=3) (by decide)).exec ((StepsLe.blockAt lookup zero (n:=2) (by decide)).exec ret_),
    abi,value.trans ax,mem⟩

end ProvableZdr.Llama2c.Musl.Stdio.Fdopen
