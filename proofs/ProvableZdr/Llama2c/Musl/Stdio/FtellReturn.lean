import ProvableZdr.Llama2c.Musl.Stdio.FtellWindow
import ProvableZdr.Llama2c.Musl.Stdio.FtellChild

namespace ProvableZdr.Llama2c.Musl.Stdio.Ftell
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img StackWords

structure ExitFrame (c : Call) (m : KernelData) : Prop where
  read : ∀ i : Slot, i.val≤1 → Readable m (slot c i) 8
  ret : memLoad m c.rsp 64=c.ret
  saved : memLoad m (c.rsp-8) 64=word c.args 3
  low : c.ret.toNat<Memory.userLimit

theorem Entry.exitFrame {c v} {a : Seek.Activation} {mid rs} (h : Entry c) (child : Child c v a.caller) (seek : Seek.Post a mid rs) :
    ExitFrame c mid.store ∧ Memory.space mid.store=Memory.space c.mem ∧
      (∀ off bits, 0<bits/8 → off+bits/8≤fileBytes → field mid.store (fp c) off bits=field c.mem (fp c) off bits) := by
  have space := seek.2.1
  have backing := seek.2.2.1
  rw [child.memory] at space backing
  have view := congrArg (·.getD {}) space
  have fr := linkedFrame c
  have stack (i : Slot) (hi : i.val≤1) : memLoad mid.store (slot c i) 64=
      readSaved i (spills c) (memLoad c.mem (slot c i) 64) := by
    rw [Musl.memLoad_of_memory space backing]
    apply ((KeptBytes.store (pushed c) (seekSlot c) seekPC).load (h.room.read i).1 (by
      intro w hw; obtain rfl := List.mem_singleton.mp hw
      exact Apart.of_space' (pushFrame c).space (h.room.apart i 2 (by intro eq; subst i; contradiction)))).trans
    apply save_load c h.room i _ _ rfl
    intro x hx; obtain rfl := List.mem_singleton.mp hx; dsimp; decide
  refine ⟨⟨?_,?_,?_,h.ret.2⟩,view.trans fr.space,?_⟩
  · intro i _; exact ⟨(h.room.read i).1,Accessible.of_space' (view.trans fr.space) (h.room.read i).2⟩
  · simpa [slot,readSaved,spills,Call.ret] using stack 0 (by decide)
  · exact stack 1 (by decide)
  · intro off bits lo hi
    unfold field
    rw [Musl.memLoad_of_memory space backing]
    apply fr.load (h.file.readAt off _ hi lo).1
    intro w hw
    rcases List.mem_append.mp hw with spill|pc
    · obtain ⟨pair,_,rfl⟩ := List.mem_map.mp spill
      exact (h.file.apartFrame (h.separate pair.1) off _ hi lo).symm
    · obtain rfl := List.mem_singleton.mp pc
      exact (h.file.apartFrame (h.separate 2) off _ hi lo).symm

abbrev Out := CFG.Output Value KernelData Reg.count

theorem finish {c v m} (r : Live c v) (e : ExitFrame c m) :
    ∃ o, ExecWithin image 2 (block 6 Fn.__ftello_unlocked.b6 v m) o ∧
      c.Returns o ∧ word o.values 0=word v 0 ∧ o.store=m := by
  have sp : Value.get 64 v[4]=c.rsp-8 := r.sp
  have retAddr : Value.get 64 v[4]+8=c.rsp := by rw [sp]; bv_omega
  have rd : Readable m (c.rsp-8) 8 := e.read 1 (by decide)
  have back : Readable m c.rsp 8 := by simpa [slot] using e.read 0 (by decide)
  have step : ∃ o, (block 6 Fn.__ftello_unlocked.b6 v m).blockStep image=.done o ∧
      c.Returns o ∧ word o.values 0=word v 0 ∧ o.store=m := by
    rw [Thread.blockStep_enter lookup,Fn.__ftello_unlocked.b6_eval,retAddr,sp]
    simp only [rd,back,e.ret,e.low,and_self,↓reduceIte,Thread.transfer_returned,Thread.ret_nil]
    refine ⟨?_,?done,?_⟩
    case done => rfl
    refine ⟨⟨rfl,?_,e.saved,r.bp,r.r12,r.r13,r.r14,r.r15,r.ctrl⟩,rfl,rfl⟩
    change c.rsp-8+16=c.rsp+8; bv_omega
  obtain ⟨o,done_,post⟩ := step
  exact ⟨o,ExecWithin.doneAt lookup done_ (by decide),post⟩

/-- On this read-only FILE there is no pending write contribution. The
kernel offset is reduced by exactly the unread part of the input window. -/
def logical (c : Call) (kernel : Ptr) : Ptr :=
  if field c.mem (fp c) 16 64=0 then kernel else kernel+(field c.mem (fp c) 8 64-field c.mem (fp c) 16 64)

theorem resume {c v} {a : Seek.Activation} {mid rs} (h : Entry c) (r : Live c v) (child : Child c v a.caller)
    (seek : Seek.Post a mid rs) (pos : (word mid.values 0).msb=false) :
    ∃ o, ExecWithin image 14 (block 3 Fn.__ftello_unlocked.b3 mid.values mid.store) o ∧
      c.Returns o ∧ word o.values 0=logical c (word mid.values 0) ∧ o.store=mid.store := by
  obtain ⟨frame,view,keep⟩ := h.exitFrame child seek
  have file := WriteRequest.fileAccessOfSpace h.file view
  obtain ⟨w,go,wr,wx⟩ := nonnegative (child.resume r seek.1) pos
  obtain ⟨x,test,xr,xx,xc⟩ := readEnd wr file
  have front := StepsLe.blockAt lookup go (by decide : max 1 (Fn.__ftello_unlocked.counts 3).length≤2)
  have last := keep 16 64 (by decide) (by decide)
  by_cases none : field mid.store (fp c) 16 64=0
  · rw [ite_eq_left none] at test
    have route := front.trans (StepsLe.blockAt lookup test (by decide : max 1 (Fn.__ftello_unlocked.counts 4).length≤3))
    obtain ⟨y,base,yr,yx,yc⟩ := writeBase xr file
    have actual : logical c (word mid.values 0)=word mid.values 0 := ite_eq_left (last ▸ none)
    by_cases empty : field mid.store (fp c) 56 64=0
    · rw [ite_eq_left empty] at base
      obtain ⟨o,ep,abi,val,store⟩ := finish yr frame
      exact ⟨o,((route.trans (StepsLe.blockAt lookup base (by decide : max 1 (Fn.__ftello_unlocked.counts 8).length≤3))).exec ep).mono (by decide),
        abi,val.trans (yx.trans (xx.trans (wx.trans actual.symm))),store⟩
    · rw [ite_eq_right empty] at base
      obtain ⟨z,adj,zr,ax⟩ := adjustWrite yr file yc
      have zero := h.rep.noPendingWrite (by decide) (by decide)
      rw [keep 40 64 (by decide) (by decide),keep 56 64 (by decide) (by decide),zero,BitVec.sub_self,BitVec.add_zero] at ax
      obtain ⟨o,ep,abi,val,store⟩ := finish zr frame
      exact ⟨o,(((route.trans (StepsLe.blockAt lookup base (by decide : max 1 (Fn.__ftello_unlocked.counts 8).length≤3))).trans
        (StepsLe.blockAt lookup adj (by decide : max 1 (Fn.__ftello_unlocked.counts 9).length≤4))).exec ep).mono (by decide),
        abi,val.trans (ax.trans (yx.trans (xx.trans (wx.trans actual.symm)))),store⟩
  · rw [ite_eq_right none] at test
    obtain ⟨y,adj,yr,ax⟩ := adjustRead xr file xc
    obtain ⟨o,ep,abi,val,store⟩ := finish yr frame
    refine ⟨o,(((front.trans (StepsLe.blockAt lookup test (by decide : max 1 (Fn.__ftello_unlocked.counts 4).length≤3))).trans
      (StepsLe.blockAt lookup adj (by decide : max 1 (Fn.__ftello_unlocked.counts 5).length≤3))).exec ep).mono (by decide),abi,?_,store⟩
    rw [val,ax,xx,wx,keep 8 64 (by decide) (by decide),last,logical,ite_eq_right (last ▸ none)]

end ProvableZdr.Llama2c.Musl.Stdio.Ftell
