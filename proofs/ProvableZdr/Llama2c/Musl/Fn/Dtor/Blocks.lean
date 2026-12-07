import ProvableZdr.Llama2c.Musl.Fn.Dtor.Memory

namespace ProvableZdr.Llama2c.Crt.Dtor
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM LinuxUserProofs.Musl Img Fn.__do_global_dtors_aux

set_option maxRecDepth 16000
theorem lookup : image.func "__do_global_dtors_aux"=some (ir place___do_global_dtors_aux) :=
  Image.ofList_func (code:=Img.code) namesNodup (e:=⟨fn,place___do_global_dtors_aux⟩)
    (i:=entries.findIdx (fun e => e.fn.name=="__do_global_dtors_aux")) rfl

noncomputable abbrev block (n : Nat) (b : Placement → Body KernelData) (v : Regs) (m : KernelData) : Thread KernelData :=
  ⟨"__do_global_dtors_aux",n,0,⟨v,b place___do_global_dtors_aux,m⟩,[]⟩

abbrev others : List (Fin Reg.count) := [3,12,13,14,15,22,39,50,51,53]
abbrev Kept := VM.RegistersPreserved others

private theorem readFlag : place___do_global_dtors_aux.pc code 1+7+BitVec.signExtend 64 (place___do_global_dtors_aux.rel32 code 0)=completed := by decide +kernel
private theorem got : place___do_global_dtors_aux.pc code 4+8+BitVec.signExtend 64 (place___do_global_dtors_aux.rel32 code 1)=weakSlot := by decide +kernel
theorem setFlag : place___do_global_dtors_aux.pc code 10+7+BitVec.signExtend 64 (place___do_global_dtors_aux.rel32 code 5)=completed := by decide +kernel
theorem pc : place___do_global_dtors_aux.pc code 10=callbackRet := by decide +kernel

local macro "other_regs" : tactic => `(tactic| (
  intro i hi
  simp only [others,List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with (e|e|e|e|e|e|e|e|e|e) <;> subst i <;> rfl))

theorem enter (c : Call) :
    Thread.enterFn image "__do_global_dtors_aux" c.args c.mem []=some (block 0 b0 c.args c.mem) := by
  rw [Thread.enterFn_of_func lookup]
  rfl

/-- The completed byte selects either the immediate return or the cold prologue. -/
theorem test (c : Call) (h : Ready c) :
    ∃ w, (block 0 b0 c.args c.mem).blockStep image=.next (if memLoad c.mem completed 8=0 then block 1 b1 w c.mem else block 5 b5 w c.mem) ∧
      Kept c.args w ∧ w[4]=c.args[4] ∧ w[5]=c.args[5] := by
  rw [Thread.blockStep_enter lookup,b0_eval,readFlag,ite_eq_left h.flag.1]
  by_cases cold : memLoad c.mem completed 8=0
  all_goals
    simp only [cmpSpec_ZF,Bool.not_eq_true',beq_eq_false_iff_ne,ne_eq,cold,not_true_eq_false,not_false_eq_true,↓reduceIte]
    simp only [Thread.transfer_jump_local,Thread.enter_of_func lookup,ir,Table.reduceGet?,Option.map_some,Thread.Outcome.ofOption_some]
    refine ⟨?_,?move,?_⟩
    case move => rfl
    exact ⟨by other_regs,rfl,rfl⟩

/-- The weak GOT slot is zero in the frozen static ELF. The checked cold
    branch saves RBP and skips the unresolved __cxa_finalize call. -/
theorem save (c : Call) (h : Ready c) {v} (sp : v[4]=c.args[4]) (bp : v[5]=c.args[5]) :
    ∃ w, (block 1 b1 v c.mem).blockStep image=.next (block 3 b3 w (saveBP c)) ∧
      Kept v w ∧ word w 4=frameSlot c 1 ∧ word w 5=frameSlot c 1 := by
  have wr : Writable image.code c.mem (frameSlot c 1) 8 := h.room.write 1 (by decide)
  obtain ⟨rd,zero⟩ := weakAfter c h
  rw [Thread.blockStep_enter lookup,b1_eval]
  dsimp only
  rw [got,sp,bp]
  change Writable image.code c.mem (c.args[4].get 64-8) 8 at wr
  rw [ite_eq_left wr]
  change Readable (memStore c.mem (c.args[4].get 64-8) (c.args[5].get 64)) weakSlot 8 at rd
  change memLoad (memStore c.mem (c.args[4].get 64-8) (c.args[5].get 64)) weakSlot 64=0 at zero
  rw [ite_eq_left rd,zero]
  simp only [show (cmpSpec (0 : BitVec 64) 0).ZF=true by decide,↓reduceIte,Thread.transfer_jump_local,Thread.enter_of_func lookup,ir,
    Table.reduceGet?,Option.map_some,Thread.Outcome.ofOption_some]
  refine ⟨?_,?move,?_⟩
  case move => rfl
  exact ⟨by other_regs,rfl,rfl⟩

theorem call (c : Call) (h : Ready c) {v} (sp : word v 4=frameSlot c 1) :
    ∃ a, (block 3 b3 v (saveBP c)).blockStep image=.ofOption (Thread.enterFn image "deregister_tm_clones" a (saveCall c)
      [.call "__do_global_dtors_aux" 4 (some ⟨64,callbackRet⟩)]) ∧
      Kept v a ∧ a[4]=⟨64,frameSlot c 2⟩ := by
  have address : v[4].get 64-8=frameSlot c 2 := by change word v 4-8=_; rw [sp]; change c.rsp-8-8=c.rsp-16; bv_omega
  have wr : Writable image.code (saveBP c) (frameSlot c 2) 8 := (bpFrame c).writable (h.room.write 2 (by decide))
  rw [Thread.blockStep_enter lookup,b3_eval]
  dsimp only
  rw [address,pc,ite_eq_left wr]
  refine ⟨?_,?move,?_⟩
  case move => rw [Thread.transfer_call_fn]; rfl
  exact ⟨by other_regs,rfl⟩

end ProvableZdr.Llama2c.Crt.Dtor
