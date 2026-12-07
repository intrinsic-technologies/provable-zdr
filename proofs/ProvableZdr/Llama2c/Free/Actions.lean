import ProvableZdr.Llama2c.Free.Prefix

namespace ProvableZdr.Llama2c.Free
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img.Fn.free_transformer
set_option maxHeartbeats 1200000

inductive Action where | classifier | mapping | fd
  deriving DecidableEq

namespace Action

def label : Action → Nat | .classifier => 9 | .mapping => 11 | .fd => 13
def symbol : Action → Sym | .classifier => "free" | .mapping => "__munmap" | .fd => "close"
def pc : Action → BitVec 64 | .classifier => 0x402247 | .mapping => 0x402260 | .fd => 0x402270

def arg (a : Action) (v : Regs) (m : KernelData) := match a with
  | .classifier => memLoad m (word v 3+128) 64
  | .mapping => memLoad m (word v 3+272) 64
  | .fd => (memLoad m (word v 3+264) 32).setWidth 64

def Skip (a : Action) (v : Regs) (m : KernelData) : Prop := match a with
  | .classifier => a.arg v m=memLoad m (word v 3+32) 64
  | .mapping => a.arg v m=0xffffffffffffffff
  | .fd => memLoad m (word v 3+264) 32=0xffffffff

instance (a : Action) (v : Regs) (m : KernelData) : Decidable (a.Skip v m) := by cases a <;> unfold Skip <;> infer_instance

def GuardRoom (a : Action) (v : Regs) (m : KernelData) : Prop := match a with
  | .classifier => Readable m (word v 3+128) 8 ∧ Readable m (word v 3+32) 8
  | .mapping => Readable m (word v 3+272) 8
  | .fd => Readable m (word v 3+264) 4

structure Tested (a : Action) (v : Regs) (m : KernelData) (w : Regs) : Prop where
  value : word w 7=a.arg v m
  kept : RegistersKeptBut [7,19] v w

private noncomputable abbrev π := Img.place_free_transformer
private theorem lookup : Img.image.func "free_transformer"=some (ir π) := Owner.transformer.lookup
private def blk (l : Nat) (b : Body KernelData) (v : Regs) (m : KernelData) (s : Frames) : Thread KernelData :=
  ⟨"free_transformer",l,0,⟨v,b,m⟩,s⟩

private theorem test9 (v : Regs) (m : KernelData) (s : Frames) (rd : GuardRoom .classifier v m) :
    ∃ w, (blk 9 (b9 π) v m s).blockStep Img.image=
      .next (if memLoad m (Value.get 64 v[3]+128) 64=memLoad m (Value.get 64 v[3]+32) 64 then blk 11 (b11 π) w m s else blk 10 (b10 π) w m s) ∧ Tested .classifier v m w := by
  unfold blk; rw [Thread.blockStep_enter lookup,b9_eval]
  obtain ⟨a,b⟩ := rd
  erw [ite_eq_left a,ite_eq_left b]
  simp only [cmpSpec_ZF,beq_iff_eq]
  by_cases hit : memLoad m (Value.get 64 v[3]+128) 64=memLoad m (Value.get 64 v[3]+32) 64
  · simp only [ite_eq_left hit,Thread.transfer_jump_local,Thread.enter_of_func lookup]
    exact ⟨_,rfl,⟨rfl,by program_kept_but⟩⟩
  · simp only [ite_eq_right hit,Thread.transfer_jump_local,Thread.enter_of_func lookup]
    exact ⟨_,rfl,⟨rfl,by program_kept_but⟩⟩

private theorem test11 (v : Regs) (m : KernelData) (s : Frames) (rd : GuardRoom .mapping v m) :
    ∃ w, (blk 11 (b11 π) v m s).blockStep Img.image=
      .next (if memLoad m (Value.get 64 v[3]+272) 64=0xffffffffffffffff then blk 13 (b13 π) w m s else blk 12 (b12 π) w m s) ∧ Tested .mapping v m w := by
  unfold blk; rw [Thread.blockStep_enter lookup,b11_eval]
  erw [ite_eq_left rd]
  simp only [cmpSpec_ZF,beq_iff_eq]
  by_cases hit : memLoad m (Value.get 64 v[3]+272) 64=0xffffffffffffffff
  · simp only [ite_eq_left hit,Thread.transfer_jump_local,Thread.enter_of_func lookup]
    exact ⟨_,rfl,⟨rfl,by program_kept_but⟩⟩
  · simp only [ite_eq_right hit,Thread.transfer_jump_local,Thread.enter_of_func lookup]
    exact ⟨_,rfl,⟨rfl,by program_kept_but⟩⟩

private theorem test13 (v : Regs) (m : KernelData) (s : Frames) (rd : GuardRoom .fd v m) :
    ∃ w, (blk 13 (b13 π) v m s).blockStep Img.image=
      .next (if memLoad m (Value.get 64 v[3]+264) 32=0xffffffff then blk 15 (b15 π) w m s else blk 14 (b14 π) w m s) ∧ Tested .fd v m w := by
  unfold blk; rw [Thread.blockStep_enter lookup,b13_eval]
  erw [ite_eq_left rd]
  simp only [cmpSpec_ZF,beq_iff_eq]
  by_cases hit : memLoad m (Value.get 64 v[3]+264) 32=0xffffffff
  · simp only [ite_eq_left hit,Thread.transfer_jump_local,Thread.enter_of_func lookup]
    exact ⟨_,rfl,⟨rfl,by program_kept_but⟩⟩
  · simp only [ite_eq_right hit,Thread.transfer_jump_local,Thread.enter_of_func lookup]
    exact ⟨_,rfl,⟨rfl,by program_kept_but⟩⟩

/-- Compare with the token descriptor, MAP_FAILED or signed 32-bit -1 at
    the linked guard. The fd argument is zero-extended by MOV EDI. -/
theorem guard (a : Action) (v : Regs) (m : KernelData) (s : Frames) (rd : a.GuardRoom v m) :
    ∃ w, (Owner.transformer.block a.label v m s).blockStep Img.image =
      .next (if a.Skip v m then Owner.transformer.block (a.label+2) w m s else Owner.transformer.block (a.label+1) w m s) ∧
      Tested a v m w := by
  cases a with
  | classifier => exact test9 v m s rd
  | mapping => exact test11 v m s rd
  | fd => exact test13 v m s rd

def pushed (a : Action) (v : Regs) (m : KernelData) := memStore m (word v 4-8) a.pc
def frames (a : Action) (s : Frames) : Frames := .call "free_transformer" (a.label+2) (some ⟨64,a.pc⟩)::s

structure Called (a : Action) (v : Regs) (m : KernelData) (w : Regs) : Prop where
  ptr : word w 7=word v 7
  size : word w 6=(if a=.mapping then memLoad m (word v 3+280) 64 else word v 6)
  sp : word w 4=word v 4-8
  kept : RegistersKeptBut [4,6] v w

theorem call (a : Action) (v : Regs) (m : KernelData) (s : Frames) (wr : Writable Img.image.code m (word v 4-8) 8)
    (size : a=.mapping → Readable m (word v 3+280) 8) :
    ∃ w, (Owner.transformer.block (a.label+1) v m s).blockStep Img.image =
      .ofOption (Thread.enterFn Img.image a.symbol w (a.pushed v m) (a.frames s)) ∧ Called a v m w := by
  change Writable Img.image.code m (Value.get 64 v[4]-8) 8 at wr
  have pc (x : Action) : Img.place_free_transformer.pc code (match x with | .classifier => 24 | .mapping => 29 | .fd => 33)=x.pc := by
    cases x <;> decide +kernel
  cases a
  all_goals
    try have rd : Readable m (Value.get 64 v[3]+280) 8 := size rfl
    unfold Owner.block; rw [Thread.blockStep_enter Owner.transformer.lookup]
    first | erw [b10_eval] | erw [b12_eval] | erw [b14_eval]
    try erw [ite_eq_left rd]
    erw [ite_eq_left wr,Thread.transfer_call_fn]
    first | erw [pc .classifier] | erw [pc .mapping] | erw [pc .fd]
    refine ⟨?_,?step,?_⟩
    case step => rfl
    exact ⟨rfl,rfl,rfl,by program_kept_but⟩

end Action
end ProvableZdr.Llama2c.Free
