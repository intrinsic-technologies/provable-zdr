import ProvableZdr.Llama2c.Musl.Fn.FiniTarget
import ProvableZdr.Llama2c.Musl.Fn.Dtor.Blocks
import ProvableZdr.Llama2c.Img.Evals148

namespace ProvableZdr.Llama2c.Crt.FiniArray
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM LinuxUserProofs.Musl Img Fn.__libc_exit_fini

set_option maxRecDepth 16000

abbrev first : BitVec 64 := 0x416fa8
abbrev past : BitVec 64 := 0x416fb0
abbrev resumePC : BitVec 64 := 0x405f4b
abbrev others : List (Fin Reg.count) := [12,13,14,15,22,39,50,51,53]
abbrev Kept := VM.RegistersPreserved others

noncomputable abbrev block (n : Nat) (b : Placement → Body KernelData) (v : Regs) (m : KernelData) : Thread KernelData :=
  ⟨"__libc_exit_fini",n,0,⟨v,b place___libc_exit_fini,m⟩,[]⟩

def saved (c : Call) := memStore (memStore c.mem (c.rsp-8) (word c.args 5)) (c.rsp-16) (word c.args 3)

local macro "other_regs" : tactic => `(tactic| (
  intro i hi
  simp only [others,List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with (e|e|e|e|e|e|e|e|e) <;> subst i <;> rfl))

theorem start (c : Call) (room : StackWords.Room 6 c) :
    ∃ v, (block 0 b0 c.args c.mem).blockStep image=.next (block 2 b2 v (saved c)) ∧
      v[3]=⟨64,past⟩ ∧ v[4]=⟨64,c.rsp-24⟩ ∧ v[5]=⟨64,first⟩ ∧ Kept c.args v := by
  have one : Writable image.code c.mem (c.args[4].get 64-8) 8 := room.write 1 (by decide)
  have two : Writable image.code (memStore c.mem (c.args[4].get 64-8) (c.args[5].get 64)) (c.args[4].get 64-16) 8 :=
    (KeptBytes.store ..).writable (room.write 2 (by decide))
  rw [Thread.blockStep_enter finiLookup,b0_eval]
  dsimp only
  rw [ite_eq_left one,ite_eq_left two,Thread.transfer_jump_local,Thread.enter_of_blocks finiLookup (b:=2) (body:=b2 place___libc_exit_fini) rfl]
  refine ⟨_,rfl,rfl,rfl,rfl,?_⟩
  other_regs

theorem test {v : Regs} {m : KernelData} (next : Bool)
    (bp : v[5]=⟨64,first⟩) (bx : v[3]=⟨64,if next then past else first⟩) :
    ∃ w, (block 2 b2 v m).blockStep image=.next (if next then block 1 b1 w m else block 3 b3 w m) ∧
      w[3]=v[3] ∧ w[4]=v[4] ∧ w[5]=v[5] ∧ Kept v w := by
  rw [Thread.blockStep_enter finiLookup,b2_eval]
  have cmp : (cmpSpec (v[5].get 64) (v[3].get 64)).CF=next := by
    rw [bp,bx]; cases next <;> decide
  cases next <;> simp only [cmp,Bool.false_eq_true,↓reduceIte,Thread.transfer_jump_local,Thread.enter_of_func finiLookup,ir,
    Table.reduceGet?,Option.map_some,Thread.Outcome.ofOption_some]
  all_goals
    refine ⟨_,rfl,rfl,rfl,rfl,?_⟩
    other_regs

private theorem lastPushed {n : Nat} (v : Vector Value n) (x : Value) :
    (v.push x)[Fin.last n]=x := Vector.getElem_push_eq

private theorem witness (a v : Regs) (m : KernelData) (s : List (Frame KernelData))
    (regs : a[3]=⟨64,word v 3-8⟩ ∧ a[4]=⟨64,word v 4-8⟩ ∧ a[5]=v[5] ∧ Kept v a) :
    ∃ w, Thread.Outcome.ofOption (Thread.enterFn image "__do_global_dtors_aux" a m s)=
      .ofOption (Thread.enterFn image "__do_global_dtors_aux" w m s) ∧
      w[3]=⟨64,word v 3-8⟩ ∧ w[4]=⟨64,word v 4-8⟩ ∧ w[5]=v[5] ∧ Kept v w := ⟨a,rfl,regs⟩

local macro "get_pushed" i:num : tactic => `(tactic| (
  change (_ : Vector Value 63)[$i]=_
  simp (disch := decide) only [Vector.getElem_push_eq,Vector.getElem_push_lt] <;> rfl))

set_option maxHeartbeats 1400000 in
/-- Dispatch the one linked destructor with the decremented array cursor,
    frame pointer and registers needed on the return edge. -/
theorem dispatch (v : Regs) (m : KernelData) (wr : Writable image.code m (word v 4-8) 8)
    (rd : Readable m (word v 3-8) 8) (addr : memLoad m (word v 3-8) 64=link "__do_global_dtors_aux") :
    ∃ a, (block 1 b1 v m).blockStep image=.ofOption (Thread.enterFn image "__do_global_dtors_aux" a
      (memStore m (word v 4-8) resumePC) [.call "__libc_exit_fini" 2 (some ⟨64,resumePC⟩)]) ∧
      a[3]=⟨64,word v 3-8⟩ ∧ a[4]=⟨64,word v 4-8⟩ ∧ a[5]=v[5] ∧ Kept v a := by
  have low : (link "__do_global_dtors_aux").toNat<Memory.userLimit := by decide +kernel
  change Writable image.code m (v[4].get 64-8) 8 at wr
  change Readable m (v[3].get 64-8) 8 at rd
  change memLoad m (v[3].get 64-8) 64=_ at addr
  rw [Thread.blockStep_enter finiLookup,b1_eval]
  simp only [wr,rd,addr,low,and_self,↓reduceIte]
  have key : (dialect (σ:=KernelData) image.code).key ⟨64,link "__do_global_dtors_aux"⟩=
    (place___libc_exit_fini.sym "__do_global_dtors_aux").toNat := rfl
  simp only [key,functionEdges,List.map_cons,List.map_nil,List.lookup,beq_self_eq_true,CFG.Edge.eval]
  rw [Thread.transfer_call_fn_of (hk:=rfl)]
  have pc : place___libc_exit_fini.pc code 8+2=resumePC := by decide +kernel
  have after_ : place___libc_exit_fini.pc code 9=resumePC := by decide +kernel
  simp only [pc,after_,CFG.Cont.eval,Option.map_some,lastPushed]
  apply witness
  refine ⟨?_,?_,?_,?_⟩
  all_goals try (
    intro i hi
    simp only [others,List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with (e|e|e|e|e|e|e|e|e) <;> subst i)
  all_goals simp only [Fin.getElem_fin,Values.getElem_select]
  case refine_1 => get_pushed 55
  case refine_2 => get_pushed 60
  case refine_3 => get_pushed 5
  next => get_pushed 12
  next => get_pushed 13
  next => get_pushed 14
  next => get_pushed 15
  next => get_pushed 22
  next => get_pushed 39
  next => get_pushed 50
  next => get_pushed 51
  next => get_pushed 53

theorem tail (v : Regs) (m : KernelData) (bx : Readable m (word v 4+8) 8) (bp : Readable m (word v 4+16) 8) :
    ∃ a, (block 3 b3 v m).blockStep image=.ofOption (Thread.enterFn image "_fini" a m []) ∧
      a[0]=⟨64,0⟩ ∧ a[3]=⟨64,memLoad m (word v 4+8) 64⟩ ∧ a[4]=⟨64,word v 4+24⟩ ∧
      a[5]=⟨64,memLoad m (word v 4+16) 64⟩ ∧ Kept v a := by
  change Readable m (v[4].get 64+8) 8 at bx
  change Readable m (v[4].get 64+16) 8 at bp
  rw [Thread.blockStep_enter finiLookup,b3_eval,ite_eq_left bx,ite_eq_left bp,Thread.transfer_jump_fn]
  refine ⟨_,rfl,rfl,rfl,rfl,rfl,?_⟩
  other_regs

end ProvableZdr.Llama2c.Crt.FiniArray
