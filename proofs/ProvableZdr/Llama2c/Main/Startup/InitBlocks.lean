import ProvableZdr.Llama2c.Main.Startup.Constructor
import ProvableZdr.Llama2c.Musl.Fn.Init
import ProvableZdr.Llama2c.Img.Evals145

namespace ProvableZdr.Llama2c.Main.Startup.Constructor
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img Fn.__libc_start_init

set_option maxRecDepth 16000

abbrev keep : List (Fin Reg.count) := [12,13,22,39,48,50,51,53]
abbrev Kept := VM.RegistersPreserved keep
local macro "keep_regs" : tactic => `(tactic| (
  intro i hi
  simp only [keep,List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with (e|e|e|e|e|e|e|e) <;> subst i <;> rfl))

theorem lookup : image.func "__libc_start_init"=some (ir place___libc_start_init) :=
  Image.ofList_func (code:=Img.code) namesNodup (e:=⟨fn,place___libc_start_init⟩)
    (i:=entries.findIdx (fun e => e.fn.name=="__libc_start_init")) rfl

noncomputable abbrev block (n : Nat) (b : Placement → Body KernelData) (v : Regs) (m : KernelData) : Thread KernelData :=
  ⟨"__libc_start_init",n,0,⟨v,b place___libc_start_init,m⟩,frames⟩

abbrev initPC : BitVec 64 := 0x405ea6
abbrev dummyPC : BitVec 64 := 0x405eb8

noncomputable abbrev prologue (v : Regs) (m : KernelData) :=
  memStore (memStore (memStore m (word v 4-8) (word v 5)) (word v 4-16) (word v 3)) (word v 4-32) initPC

noncomputable abbrev initBlock (v : Regs) (m : KernelData) : Thread KernelData :=
  ⟨"_init",0,0,⟨v,Fn._init.b0 place__init,m⟩,.call "__libc_start_init" 1 (some ⟨64,initPC⟩)::frames⟩

theorem enterInit (v : Regs) (m : KernelData)
    (one : Writable image.code m (word v 4-8) 8) (two : Writable image.code m (word v 4-16) 8)
    (four : Writable image.code m (word v 4-32) 8) :
    ∃ a, (block 0 b0 v m).blockStep image=.next (initBlock a (prologue v m)) ∧ word a 4=word v 4-32 ∧ word a 0=word v 0 ∧ Kept v a := by
  unfold word at one two four
  rw [Thread.blockStep_enter lookup,b0_eval]
  simp only [one,two,four,Writable.memStore,↓reduceIte,Thread.transfer_call_fn,
    Thread.enterFn_of_func func_init,Thread.enter_of_func func_init]
  exact ⟨_,rfl,rfl,rfl,by keep_regs⟩

theorem leaveInit (v : Regs) (m : KernelData)
    (wr : Writable image.code m (word v 4-8) 8)
    (scratch : Readable (memStore m (word v 4-8) (word v 0)) (word v 4-8) 8)
    (ret : Readable (memStore m (word v 4-8) (word v 0)) (word v 4) 8)
    (pc : memLoad (memStore m (word v 4-8) (word v 0)) (word v 4) 64=initPC) :
    ∃ w, (initBlock v m).blockStep image=.next (block 1 b1 w (memStore m (word v 4-8) (word v 0))) ∧
      word w 4=word v 4+8 ∧ Kept v w := by
  unfold word at wr scratch ret pc
  rw [Thread.blockStep_enter func_init,Fn._init.b0_eval]
  simp only [wr,scratch,ret,pc,show initPC.toNat<Memory.userLimit by decide,and_self,↓reduceIte,
    Thread.transfer_returned,Thread.ret_call]
  simp only [Frame.accepts,Thread.enter_of_func lookup]
  exact ⟨_,rfl,rfl,by keep_regs⟩

theorem boundsStep (v : Regs) (m : KernelData) :
    ∃ w, (block 1 b1 v m).blockStep image=.next (block 4 b4 w m) ∧
      word w 3=0x416fa0 ∧ word w 5=0x416fa8 ∧ word w 4=word v 4 ∧ Kept v w := by
  rw [Thread.blockStep_enter lookup,b1_eval,Thread.transfer_jump_local,
    Thread.enter_of_blocks lookup (b:=4) (body:=b4 place___libc_start_init) rfl]
  exact ⟨_,rfl,rfl,rfl,rfl,by keep_regs⟩

theorem testStep (v : Regs) (m : KernelData) (more : Bool)
    (bx : word v 3=if more then 0x416fa0 else 0x416fa8) (bp : word v 5=0x416fa8) :
    ∃ w, (block 4 b4 v m).blockStep image=.next (if more then block 2 b2 w m else block 5 b5 w m) ∧
      word w 3=word v 3 ∧ word w 5=word v 5 ∧ word w 4=word v 4 ∧ Kept v w := by
  have cf : (cmpSpec (v[3].get 64) (v[5].get 64)).CF=more := by
    unfold word at bx bp
    rw [bx,bp]; cases more <;> decide
  rw [Thread.blockStep_enter lookup,b4_eval]
  cases more <;> simp only [cf,Bool.false_eq_true,↓reduceIte,Thread.transfer_jump_local,
    Thread.enter_of_func lookup,ir,Table.reduceGet?,Option.map_some,Thread.Outcome.ofOption_some]
  all_goals exact ⟨_,rfl,rfl,rfl,rfl,by keep_regs⟩

theorem increment (v : Regs) (m : KernelData) :
    ∃ w, (block 3 b3 v m).blockStep image=.next (block 4 b4 w m) ∧
      word w 3=word v 3+8 ∧ word w 5=word v 5 ∧ word w 4=word v 4 ∧ Kept v w := by
  rw [Thread.blockStep_enter lookup,b3_eval,Thread.transfer_jump_local,
    Thread.enter_of_blocks lookup (b:=4) (body:=b4 place___libc_start_init) rfl]
  exact ⟨_,rfl,rfl,rfl,rfl,by keep_regs⟩

noncomputable abbrev returned (v : Regs) (m : KernelData) : Thread KernelData :=
  ⟨"libc_start_main_stage2",1,0,⟨v,Fn.libc_start_main_stage2.b1 place_libc_start_main_stage2,m⟩,Boot.frames⟩

theorem finish (v : Regs) (m : KernelData) (r8 : Readable m (word v 4+8) 8)
    (r16 : Readable m (word v 4+16) 8) (r24 : Readable m (word v 4+24) 8)
    (pc : memLoad m (word v 4+24) 64=0x405ee8) :
    ∃ w, (block 5 b5 v m).blockStep image=.next (returned w m) ∧
      word w 3=memLoad m (word v 4+8) 64 ∧ word w 5=memLoad m (word v 4+16) 64 ∧
      word w 4=word v 4+32 ∧ Kept v w := by
  unfold word at r8 r16 r24 pc
  rw [Thread.blockStep_enter lookup,b5_eval]
  simp only [r8,r16,r24,pc,show (0x405ee8 : BitVec 64).toNat<Memory.userLimit by decide,and_self,
    ↓reduceIte,Thread.transfer_returned,frames,Thread.ret_call]
  simp only [Frame.accepts,Thread.enter_of_func stageFn]
  exact ⟨_,rfl,rfl,rfl,rfl,by keep_regs⟩

end ProvableZdr.Llama2c.Main.Startup.Constructor
