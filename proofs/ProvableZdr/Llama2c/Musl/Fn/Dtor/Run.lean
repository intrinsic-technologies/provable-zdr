import ProvableZdr.Llama2c.Musl.Fn.Dtor.Blocks

namespace ProvableZdr.Llama2c.Crt.Dtor
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM LinuxUserProofs.Musl Img Fn.__do_global_dtors_aux
set_option maxRecDepth 16000

private theorem savedOthers {v w} (saved : VM.RegistersPreserved calleeSaved v w) : Kept v w := by
  intro i hi
  apply saved
  simp only [others,List.mem_cons,List.not_mem_nil,or_false] at hi
  simp only [calleeSaved,List.mem_cons,List.not_mem_nil,or_false]
  exact hi.elim Or.inl (fun tail => .inr (.inr tail))

private theorem full {v w : Regs} (other : Kept v w) (bp : w[5]=v[5]) :
    VM.RegistersPreserved calleeSaved v w := by
  intro i hi
  by_cases five : i=5
  · subst i; exact bp
  apply other
  simp only [others,List.mem_cons,List.not_mem_nil,or_false]
  simp only [calleeSaved,List.mem_cons,List.not_mem_nil,or_false,five,false_or] at hi
  exact hi

private theorem dereg (c : Call) (h : Ready c) {v : Regs} (sp : word v 4=frameSlot c 1) :
    ∃ w, StepsLe image 7 (block 3 b3 v (saveBP c)) (block 4 b4 w (saveCall c)) ∧
      Kept v w ∧ word w 4=frameSlot c 1 := by
  obtain ⟨a,go,keep,r4⟩ := call c h sp
  let child : Call := ⟨a,saveCall c⟩
  have atSlot : child.rsp=frameSlot c 2 := by change a[4].get 64=_; rw [r4]; rfl
  have pcLoad : child.ret=callbackRet := by unfold Call.ret; rw [atSlot]; exact retAfterPush c h
  have ready : child.Returnable := ⟨atSlot ▸ (callFrame c).readable (h.room.read 2),pcLoad ▸ (by decide : callbackRet.toNat<Memory.userLimit)⟩
  obtain ⟨o,post,back⟩ := StepsLe.call (c:=child) (clones_within .deregister) lookup go ⟨⟨rfl,rfl⟩,ready⟩
  obtain ⟨abi,mem,rsp,saved⟩ := post
  have tag : Frame.accepts (some ⟨64,callbackRet⟩) o.tag=true := by rw [abi.1,pcLoad]; simp
  have target : Thread.enter image "__do_global_dtors_aux" 4 o.values o.store []=some (block 4 b4 o.values o.store) :=
    Thread.enter_of_blocks lookup rfl ..
  have path := back _ tag target
  rw [mem] at path
  refine ⟨o.values,path,keep.trans (savedOthers saved),?_⟩
  change o.values[4].get 64=_
  rw [rsp,atSlot,Value.get_mk64]
  change c.rsp-16+8=c.rsp-8
  bv_omega

def spec : FnSpec KernelData where
  Ctx := Call
  pre c v m := c.Holds v m ∧ Ready c
  post c o := o.tag=some ⟨64,c.ret⟩ ∧ o.values[4]=⟨64,c.rsp+8⟩ ∧
    VM.RegistersPreserved calleeSaved c.args o.values ∧ o.store=result c

local macro "other_regs" : tactic => `(tactic| (
  intro i hi
  simp only [others,List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with (e|e|e|e|e|e|e|e|e|e) <;> subst i <;> rfl))

private theorem finish (c : Call) (h : Ready c) (cold : memLoad c.mem completed 8=0) {v : Regs}
    (sp : word v 4=frameSlot c 1) (kept : Kept c.args v) :
    ∃ o, ExecWithin image 3 (block 4 b4 v (saveCall c)) o ∧ spec.post c o := by
  have wr : Writable image.code (saveCall c) completed 1 := (callFrame c).writable h.flag.2
  obtain ⟨bp,ra⟩ := wordsAfterMark c h
  have bpRead := (markedFrame c).readable (h.room.read 1)
  have raRead := (markedFrame c).readable h.ret.1
  have plus : frameSlot c 1+8=c.rsp := BitVec.sub_add_cancel ..
  have endSp : frameSlot c 1+16=c.rsp+8 := by change c.rsp-8+16=c.rsp+8; bv_omega
  refine ⟨?_,ExecWithin.doneAt lookup ?go (by decide : (counts 4).length≤3),?_⟩
  case go =>
    rw [Thread.blockStep_enter lookup,b4_eval]
    dsimp only
    rw [setFlag,ite_eq_left wr]
    change v[4].get 64=_ at sp
    rw [sp,plus]
    change Readable (memStore (saveCall c) completed (1 : BitVec 8)) (frameSlot c 1) 8 at bpRead
    change Readable (memStore (saveCall c) completed (1 : BitVec 8)) c.rsp 8 at raRead
    change memLoad (memStore (saveCall c) completed (1 : BitVec 8)) c.rsp 64=c.ret at ra
    rw [ite_eq_left bpRead,ra,ite_eq_left ⟨raRead,h.ret.2⟩,Thread.transfer_returned,Thread.ret_nil]
  refine ⟨rfl,?_,full (kept.trans (by other_regs)) ?_,by change mark c=result c; exact (ite_eq_left cold).symm⟩
  · change (⟨64,frameSlot c 1+16⟩ : Value)=_; rw [endSp]
  · change (⟨64,memLoad (mark c) (frameSlot c 1) 64⟩ : Value)=_
    rw [bp]; exact h.rbp.symm

private theorem warm (c : Call) (h : Ready c) (done_ : memLoad c.mem completed 8≠0) {v : Regs}
    (sp : v[4]=c.args[4]) (bp : v[5]=c.args[5]) (kept : Kept c.args v) :
    ∃ o, ExecWithin image 1 (block 5 b5 v c.mem) o ∧ spec.post c o := by
  obtain ⟨rd,low⟩ := h.ret
  refine ⟨?_,ExecWithin.doneAt lookup ?go (by decide : (counts 5).length≤1),?_⟩
  case go =>
    rw [Thread.blockStep_enter lookup,b5_eval,sp]
    change Readable c.mem (c.args[4].get 64) 8 at rd
    change (memLoad c.mem (c.args[4].get 64) 64).toNat<Memory.userLimit at low
    rw [ite_eq_left ⟨rd,low⟩,Thread.transfer_returned,Thread.ret_nil]
  exact ⟨rfl,rfl,full (kept.trans (by other_regs)) bp,by change c.mem=result c; exact (ite_eq_right done_).symm⟩

/-- The release destructor returns immediately if already completed.
    Otherwise it calls deregister_tm_clones once, sets completed.0 and
    returns through the original word with the saved callback registers. -/
theorem within : SatisfiesWithin image "__do_global_dtors_aux" spec (fun _ => 17) := by
  rintro c _ _ ⟨⟨rfl,rfl⟩,h⟩
  obtain ⟨v,test_,keep,sp,bp⟩ := test c h
  by_cases cold : memLoad c.mem completed 8=0
  · rw [ite_eq_left cold] at test_
    obtain ⟨z,save_,hold,zsp,_⟩ := save c h sp bp
    obtain ⟨w,call_,last,wsp⟩ := dereg c h zsp
    obtain ⟨o,fin,post⟩ := finish c h cold wsp ((keep.trans hold).trans last)
    exact ⟨_,o,enter c,ExecWithin.step lookup (N:=3) (by decide) (by decide) test_
      (ExecWithin.step lookup (N:=4) (by decide) (by decide) save_ (call_.exec fin)),post⟩
  · rw [ite_eq_right cold] at test_
    obtain ⟨o,fin,post⟩ := warm c h cold sp bp keep
    exact ⟨_,o,enter c,(ExecWithin.step lookup (N:=3) (by decide) (by decide) test_ fin).mono (by decide : 3+1≤17),post⟩

end ProvableZdr.Llama2c.Crt.Dtor
