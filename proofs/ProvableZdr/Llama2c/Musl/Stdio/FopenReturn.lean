import ProvableZdr.Llama2c.Musl.Stdio.FopenNormalize
import ProvableZdr.Llama2c.Musl.Stdio.KernelStep

namespace ProvableZdr.Llama2c.Musl.Stdio.Fopen
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img StackWords

abbrev Slot := OpenEntry.OuterSlot
structure Footer (c : Call) (m : KernelData) : Prop where
  rd : ∀ i : Slot, i.val≤4 → Readable m (slot c i) 8
  pc : memLoad m c.rsp 64=c.ret
  r13 : memLoad m (slot c (1 : Slot)) 64=word c.args 13
  r12 : memLoad m (slot c (2 : Slot)) 64=word c.args 12
  bp : memLoad m (slot c (3 : Slot)) 64=word c.args 5
  bx : memLoad m (slot c (4 : Slot)) 64=word c.args 3

theorem footer {c} (h : OpenEntry.Room c) : Footer c (OpenEntry.requestMem c) := by
  let xs := OpenEntry.requestSpills c
  have fr := save_kept c xs c.mem
  have nonzero : ∀ x∈xs, x.1≠0 := by
    simp +decide [xs,OpenEntry.requestSpills,OpenEntry.widen,OpenEntry.callSpills,OpenEntry.searched,OpenEntry.spills,OpenEntry.pushed,
      OpenEntry.flagsSpills,Fmode.stores,ModeSearch.deeper]
  have read (i : Slot) := save_load c h.room i xs c.mem rfl nonzero
  have pc := read 0; change memLoad _ (slot c (0 : Slot)) 64=memLoad c.mem (slot c (0 : Slot)) 64 at pc
  have zero : slot c (0 : Slot)=c.rsp := by simp [slot]
  rw [zero] at pc
  exact ⟨fun i _ => fr.readable (h.room.read i),pc,read 1,read 2,read 3,read 4⟩

structure Remain (c : Call) (v : Regs) : Prop where
  sp : word v 4=slot c (5 : Slot)
  r14 : word v 14=word c.args 14
  r15 : word v 15=word c.args 15
  ctrl : savedControls v=savedControls c.args

structure Saved (c : Call) (v : Regs) : Prop extends Remain c v where
  mode : word v 3=OpenEntry.mode c
  r12 : word v 12=2
  flags : word v 13=0

theorem Saved.kept {c v w} (h : Saved c v) (sp : word w 4=word v 4) (r : CalleeSavedKept v w) : Saved c w :=
  ⟨⟨sp.trans h.sp,r.2.2.2.2.1.trans h.r14,r.2.2.2.2.2.1.trans h.r15,r.2.2.2.2.2.2.trans h.ctrl⟩,
    r.1.trans h.mode,r.2.2.1.trans h.r12,r.2.2.2.1.trans h.flags⟩

theorem savedOnReply {c v raw w} (request : OpenEntry.Request c v) (ret : ReturnedRegs v raw w) : Saved c w := by
  have r : Saved c v := ⟨⟨request.stack,request.r14,request.r15,request.ctrl⟩,request.mode,request.r12,request.r13⟩
  have k := KernelStep.returned_keeps ret
  exact r.kept (congrArg (Value.get 64) k.2.1) ⟨congrArg (Value.get 64) k.1,congrArg (Value.get 64) k.2.2.1,
    congrArg (Value.get 64) k.2.2.2.1,congrArg (Value.get 64) k.2.2.2.2.1,congrArg (Value.get 64) k.2.2.2.2.2.1,
    congrArg (Value.get 64) k.2.2.2.2.2.2.1,k.2.2.2.2.2.2.2⟩

theorem finish {c m v} (g : Footer c m) (ret : c.Returnable) (r : Remain c v) :
    ∃ o, ExecWithin image 7 (block 12 Fn.fopen.b12 v m []) o ∧ c.Returns o ∧ word o.values 0=word v 2 ∧ o.store=m := by
  have addr (i : Slot) (n : Nat) (sum : 8*i.val+n=40) : Value.get 64 v[4]+BitVec.ofNat 64 n=slot c i := by
    change word v 4+_=_
    rw [r.sp]; unfold slot; change c.rsp-40+BitVec.ofNat 64 n=c.rsp-BitVec.ofNat 64 (8*i.val)
    have x := congrArg (BitVec.ofNat 64) sum; rw [BitVec.ofNat_add] at x; bv_omega
  have a4 : Value.get 64 v[4]+8=slot c (4 : Slot) := addr 4 8 rfl
  have a3 : Value.get 64 v[4]+16=slot c (3 : Slot) := addr 3 16 rfl
  have a2 : Value.get 64 v[4]+24=slot c (2 : Slot) := addr 2 24 rfl
  have a1 : Value.get 64 v[4]+32=slot c (1 : Slot) := addr 1 32 rfl
  have a0 : Value.get 64 v[4]+40=c.rsp := by change word v 4+40=_; rw [r.sp]; unfold slot; dsimp; bv_omega
  have rd0 : Readable m c.rsp 8 := by simpa [slot] using g.rd 0 (by decide)
  have z : ∃ o, (block 12 Fn.fopen.b12 v m []).blockStep image=.done o ∧ c.Returns o ∧ word o.values 0=word v 2 ∧ o.store=m := by
    rw [Thread.blockStep_enter lookup,Fn.fopen.b12_eval,a4,a3,a2,a1,a0,ite_eq_left (g.rd 4 (by decide)),ite_eq_left (g.rd 3 (by decide)),
      ite_eq_left (g.rd 2 (by decide)),ite_eq_left (g.rd 1 (by decide)),g.pc,ite_eq_left (And.intro rd0 ret.2)]
    exact ⟨_,rfl,⟨rfl,by change word v 4+48=c.rsp+8; rw [r.sp]; unfold slot; dsimp; bv_omega,
      g.bx,g.bp,g.r12,g.r13,r.r14,r.r15,r.ctrl⟩,rfl,rfl⟩
  obtain ⟨o,done_,post⟩ := z
  exact ⟨o,ExecWithin.doneAt lookup done_ (by decide),post⟩

end ProvableZdr.Llama2c.Musl.Stdio.Fopen
