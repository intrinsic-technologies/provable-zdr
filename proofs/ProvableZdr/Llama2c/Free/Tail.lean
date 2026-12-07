import ProvableZdr.Llama2c.Free.Prefix

namespace ProvableZdr.Llama2c.Free
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM

def Owner.tailName : Owner → Sym | .state => "free" | .transformer => "free_run_state"
def Owner.tailPtr (k : Owner) (v : Regs) (m : KernelData) := match k with
  | .state => memLoad m (word v 3+120) 64
  | .transformer => word v 3+136

structure TailArgs (k : Owner) (v : Regs) (m : KernelData) (w : Regs) : Prop where
  ptr : word w 7=k.tailPtr v m
  sp : word w 4=word v 4+8
  bx : word w 3=memLoad m (word v 4) 64
  kept : RegistersKeptBut [3,4,7] v w

/-- Both block-15 tails pop RBX and preserve the real caller's stack. -/
theorem tail (k : Owner) (v : Regs) (m : KernelData) (s : Frames)
    (pop : Readable m (word v 4) 8) (read : k=.state → Readable m (word v 3+120) 8) :
    ∃ w, (k.block 15 v m s).blockStep Img.image=.ofOption (Thread.enterFn Img.image k.tailName w m s) ∧
      TailArgs k v m w := by
  change Readable m (Value.get 64 v[4]) 8 at pop
  cases k with
  | state =>
    have r : Readable m (Value.get 64 v[3]+120) 8 := read rfl
    unfold Owner.block; rw [Thread.blockStep_enter Owner.state.lookup]
    erw [Img.Fn.free_run_state.b15_eval,ite_eq_left r,ite_eq_left pop,Thread.transfer_jump_fn]
    exact ⟨_,rfl,rfl,rfl,rfl,by program_kept_but⟩
  | transformer =>
    unfold Owner.block; rw [Thread.blockStep_enter Owner.transformer.lookup]
    erw [Img.Fn.free_transformer.b15_eval,ite_eq_left pop,Thread.transfer_jump_fn]
    exact ⟨_,rfl,rfl,rfl,rfl,by program_kept_but⟩

structure Footer (outer : Call) (v : Regs) (m : KernelData) : Prop where
  sp : word v 4+8=outer.rsp
  pc : memLoad m outer.rsp 64=outer.ret
  bx : memLoad m (word v 4) 64=word outer.args 3
  bp : word v 5=word outer.args 5
  r12 : word v 12=word outer.args 12
  r13 : word v 13=word outer.args 13
  r14 : word v 14=word outer.args 14
  r15 : word v 15=word outer.args 15
  controls : savedControls v=savedControls outer.args

theorem Footer.returns {outer k v w m o} (h : Footer outer v m) (a : TailArgs k v m w)
    (ret : (⟨w,m⟩ : Call).Returns o) : outer.Returns o := by
  have sp := a.sp.trans h.sp
  have pc : (⟨w,m⟩ : Call).ret=outer.ret := by change memLoad m (word w 4) 64=_; rw [sp,h.pc]
  have same (i : Nat) (valid : i<Reg.count) (other : i∉[3,4,7]) :
      word w i valid=word v i valid := congrArg (Value.get 64) (a.kept.get i valid other)
  have ctrl : savedControls w=savedControls v := savedControls_of_eq (same 53 (by decide) (by decide))
    (congrArg (fun z : Value => Prelude.Execution.CallingConvention.mxcsrControlBits (z.get 32)) (a.kept.get 39 (by decide) (by decide)))
  have kept : CalleeSavedKept outer.args w := ⟨a.bx.trans h.bx,(same 5 (by decide) (by decide)).trans h.bp,
    (same 12 (by decide) (by decide)).trans h.r12,(same 13 (by decide) (by decide)).trans h.r13,
    (same 14 (by decide) (by decide)).trans h.r14,(same 15 (by decide) (by decide)).trans h.r15,ctrl.trans h.controls⟩
  exact ⟨ret.1.trans (congrArg (fun r : BitVec 64 => some (⟨64,r⟩:Value)) pc),
    ret.2.1.trans (congrArg (·+8) sp),kept.trans ret.2.2⟩

end ProvableZdr.Llama2c.Free
