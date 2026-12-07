import ProvableZdr.Llama2c.RunState.Sites
import ProvableZdr.Llama2c.Img.Evals9
import ProvableZdr.Llama2c.Img.Evals14
import ProvableZdr.Llama2c.Musl.Fn.StackWords

namespace ProvableZdr.Llama2c.RunState
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img.Fn.malloc_run_state
set_option maxRecDepth 16000

def savedWords (c : Call) : List (Fin 7 × BitVec 64) :=
  [(1,word c.args 15),(2,word c.args 14),(3,word c.args 13),(4,word c.args 12),(5,word c.args 5),(6,word c.args 3)]

def saved (c : Call) := StackWords.save c (savedWords c) c.mem

structure Started (c : Call) (w : Regs) : Prop where
  sp : word w 4=c.rsp-120
  state : word w 3=word c.args 7
  dim : word w 5=4096
  config : word w 12=word c.args 6
  arg : word w 6=word c.args 6
  direction : w[22]=c.args[22]
  controls : savedControls w=savedControls c.args

theorem enter (c : Call) (s : Frames) :
    Thread.enterFn Img.image "malloc_run_state" c.args c.mem s=some (block 0 (b0 π) c.args c.mem s) := by
  rw [Thread.enterFn_of_func lookup,Thread.enter_of_func lookup]; rfl

theorem prologue (c : Call) (s : Frames) (room : StackWords.Room 6 c)
    (dimension : Field.Has32 (saved c) (word c.args 6) 4096) :
    ∃ w, StepsLe Img.image 10 (block 0 (b0 π) c.args c.mem s) (block 1 (b1 π) w (saved c) s) ∧ Started c w := by
  obtain ⟨rd,dim⟩ := dimension
  have r : Readable c.mem (Value.get 64 c.args[6]) 4 := by
    exact ⟨rd.1, Accessible.of_space' (StackWords.save_kept c (savedWords c) c.mem).space.symm rd.2⟩
  have wr (i : Fin 7) (nz : i≠0) :
      Writable Img.image.code c.mem (Value.get 64 c.args[4]-BitVec.ofNat 64 (8*i.val)) 8 := room.write i nz
  have go : ∃ w, (block 0 (b0 π) c.args c.mem s).blockStep Img.image =
      .next (block 1 (b1 π) w (saved c) s) ∧ Started c w := by
    unfold block; rw [Thread.blockStep_enter lookup,b0_eval]; dsimp only
    simp only [writable_memStore_iff,readable_memStore_iff]
    erw [ite_eq_left (wr 1 (by decide)),ite_eq_left (wr 2 (by decide)),ite_eq_left (wr 3 (by decide)),
      ite_eq_left (wr 4 (by decide)),ite_eq_left (wr 5 (by decide)),ite_eq_left (wr 6 (by decide)),
      ite_eq_left r,Thread.transfer_jump_local,Thread.enter_of_func lookup]
    rw [show (ir π).blocks 1=some (b1 π) from rfl]
    refine ⟨?_,?step,?_⟩
    case step => rfl
    refine ⟨rfl,rfl,?_,rfl,rfl,rfl,rfl⟩
    change (memLoad (saved c) (word c.args 6) 32).signExtend 64=4096
    rw [dim]; decide
  obtain ⟨w,step,started⟩ := go
  exact ⟨w,StepsLe.blockAt lookup step (by decide),started⟩

/-- The exact six pops and return word above the 72-byte local area. -/
structure Footer (c : Call) (v : Regs) (m : KernelData) : Prop where
  read : ∀ k∈[72,80,88,96,104,112,120], Readable m (word v 4+BitVec.ofNat 64 k) 8
  sp : word v 4+120=c.rsp
  pc : memLoad m (word v 4+120) 64=c.ret
  bounded : c.ret.toNat<Memory.userLimit
  bx : memLoad m (word v 4+72) 64=word c.args 3
  bp : memLoad m (word v 4+80) 64=word c.args 5
  r12 : memLoad m (word v 4+88) 64=word c.args 12
  r13 : memLoad m (word v 4+96) 64=word c.args 13
  r14 : memLoad m (word v 4+104) 64=word c.args 14
  r15 : memLoad m (word v 4+112) 64=word c.args 15
  controls : savedControls v=savedControls c.args

theorem epilogueBlock {c v m} (f : Footer c v m) :
    ∃ o : Out, (block 21 (b21 π) v m []).blockStep Img.image=.done o ∧ c.Returns o ∧ o.store=m ∧ o.values[22]=v[22] := by
  have rd (k : Nat) (h : k∈[72,80,88,96,104,112,120]) :
      Readable m (Value.get 64 v[4]+BitVec.ofNat 64 k) 8 := f.read k h
  have bounded : (memLoad m (word v 4+120) 64).toNat<Memory.userLimit := f.pc ▸ f.bounded

  unfold block; rw [Thread.blockStep_enter lookup,b21_eval]
  erw [ite_eq_left (rd 72 (by decide)),ite_eq_left (rd 80 (by decide)),ite_eq_left (rd 88 (by decide)),
    ite_eq_left (rd 96 (by decide)),ite_eq_left (rd 104 (by decide)),ite_eq_left (rd 112 (by decide)),
    ite_eq_left ⟨rd 120 (by decide),bounded⟩]
  simp only [Thread.transfer_returned,Thread.ret_nil]
  refine ⟨_,rfl,⟨congrArg (fun a : BitVec 64 => some (⟨64,a⟩ : Value)) f.pc,?_,
    f.bx,f.bp,f.r12,f.r13,f.r14,f.r15,f.controls⟩,rfl,rfl⟩
  change word v 4+128=c.rsp+8
  rw [←f.sp]; bv_omega

theorem epilogue {c v m} (f : Footer c v m) :
    ∃ o : Out, ExecWithin Img.image 8 (block 21 (b21 π) v m []) o ∧ c.Returns o ∧ o.store=m ∧ o.values[22]=v[22] := by
  obtain ⟨o,step,abi,mem,df⟩ := epilogueBlock f
  exact ⟨o,ExecWithin.doneAt lookup step (by decide),abi,mem,df⟩

end ProvableZdr.Llama2c.RunState
