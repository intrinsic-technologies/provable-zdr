import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.ModeWalk

namespace ProvableZdr.Llama2c.Main.BuildTokenizerSampler
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img.Fn.main

private theorem savedKeep {v w : Regs} (k : Keep v w) : CalleeSavedKept v w :=
  ⟨congrArg (Value.get 64) k.1,congrArg (Value.get 64) k.2.2.1,congrArg (Value.get 64) k.2.2.2.1,
    congrArg (Value.get 64) k.2.2.2.2.1,congrArg (Value.get 64) k.2.2.2.2.2.1,
    congrArg (Value.get 64) k.2.2.2.2.2.2.1,k.2.2.2.2.2.2.2⟩

/-- Run each release comparison with its CALL, all comparator prefixes, its RET,
and main's subsequent branch. The outer stack can be appended to this walk. -/
theorem modeTest (test : Mode.Test) {v m mode} (h : Mode.Inputs m (word v 4) mode) :
    let pushed := memStore m (word v 4-8) test.pc
    ∃ w n, n≤Mode.cost test ∧ Walk n (block test.label test.body v m)
      (block test.next test.nextBody w pushed) ∧
      word w 4=word v 4 ∧ Mode.Saved v w (test.probabilities v) := by
  let sp := word v 4
  let pushed := memStore m (sp-8) test.pc
  obtain ⟨a,machine,arg,literal,rsp,kept⟩ := Mode.call test v m mode h.slot h.pointer h.retWrite
  let c : Strcmp.Context := ⟨⟨a,pushed⟩,test.matched,test.difference⟩
  have asp : c.rsp=sp-8 := rsp
  have ret : c.ret=test.pc := by
    unfold Call.ret; rw [asp]
    exact memLoad_memStore_kernel Img.image.code m _ (by decide) (by decide) _ h.retWrite
  have inputs := h.afterWrites (show KeptBytes m pushed (Mode.stackWrites sp) from KeptBytes.store ..)
  have scan := TokenOrder.scan (i:=(0:BitVec 64)) (a:=mode) (b:=test.literal)
    (by simpa using inputs.argument) (by simpa using inputs.literal test)
  rw [Mode.compared] at scan
  have pre : Strcmp.spec.pre c a pushed := by
    refine ⟨⟨rfl,rfl⟩,⟨asp ▸ inputs.retRead,?_⟩,?_⟩
    · rw [ret]; cases test <;> decide +kernel
    · change Strcmp.Scan pushed (word a 7) (word a 6) 0 test.matched test.difference
      rw [arg,literal]; exact scan
  obtain ⟨raw,o,ent,⟨k,r,price,path,done_⟩,abi,mem,result⟩ := Strcmp.within c a pushed pre
  let stack : LegPlans.Frames := [.call "main" test.result (some ⟨64,test.pc⟩)]
  let inside := raw.withStack (raw.stack++stack)
  have empty := Thread.enterFn_stack_eq ent
  have framed : Thread.enterFn Img.image "strcmp" a pushed stack=some inside := by
    unfold inside
    rw [empty,List.nil_append,Thread.enterFn_stack (stack:=[]) stack,ent]; rfl
  rw [framed] at machine
  have source : (LegPlans.bodyAt test.label test.body v m []).blockStep Img.image=.next inside := machine
  have countPos : 0<(counts test.label).length := by cases test <;> decide
  have toCmp := Walk.mainBlock (partBodies test).1 (modeTestLocal test).1 source rfl countPos
  have accepted : Frame.accepts (some ⟨64,test.pc⟩) o.tag=true := by rw [abi.1,ret]; simp
  have back : Thread.enter Img.image "main" test.result o.values o.store [] =
      some (block test.result test.resultBody o.values o.store) := by
    rw [Thread.enter_of_func Main.lookup]; cases test <;> rfl
  have bodyRun := path.append stack
  obtain ⟨nil,return_⟩ := step_done_withStack done_ stack
  have pop : (r.withStack (r.stack++stack)).step Img.image=.next (block test.result test.resultBody o.values o.store) := by
    rw [nil,List.nil_append,return_]; unfold stack
    rw [Thread.ret_call_of_accepts accepted,back]; rfl
  change o.store=pushed at mem
  have startMem : inside.cursor.store=pushed := by change raw.cursor.store=pushed; exact Thread.enterFn_store ent
  have cmp : Walk (k+1) inside (block test.result test.resultBody o.values o.store) := by
    refine ⟨bodyRun.trans (.succ pop (.zero _)),?_,?_⟩
    · intro orig held
      change Files orig o.store
      rw [mem]; exact startMem ▸ held
    · intro j u orig lt prefix_ held
      obtain ⟨⟨fn,store⟩,locality⟩ := strcmpFramedLocal ent path (by omega : j≤k) prefix_
      exact ⟨⟨.inr fn,by rw [store]; exact startMem ▸ held⟩,locality⟩
  obtain ⟨w,finish,saved⟩ := Mode.resultBlock test o.values o.store result
  obtain ⟨n,lim,compared⟩ := Walk.result finish
  have combined := (toCmp.trans cmp).trans compared
  rw [mem] at combined
  have newSp : word o.values 4=sp := by rw [abi.2.1,asp]; bv_omega
  refine ⟨w,_,?_,combined,(congrArg (Value.get 64) saved.2.1).trans newSp,
    (kept.afterCall abi.2.2).afterCall (savedKeep saved)⟩
  change k≤7*test.matched+15 at price
  unfold Mode.cost; omega

theorem modeComparisons (v : Regs) (m : KernelData) {mode} (h : Mode.Inputs m (word v 4) mode) :
    ∃ w k n, n≤71 ∧ Walk n (block 21 (b21 Img.place_main) v m) (block 25 (b25 Img.place_main) w k) ∧
      word w 4=word v 4 ∧ Mode.Saved v w (word v 0) ∧ KeptBytes m k (Mode.stackWrites (word v 4)) := by
  obtain ⟨u,j,first,p,sp,saved⟩ := modeTest .generate h
  let k := memStore m (word v 4-8) Mode.Test.generate.pc
  have fr : KeptBytes m k (Mode.stackWrites (word v 4)) := KeptBytes.store ..
  obtain ⟨w,l,second,q,sp',saved'⟩ := modeTest .chat (v:=u) (sp ▸ h.afterWrites fr)
  have kept := h.push fr Mode.Test.chat.pc
  rw [←sp] at kept
  refine ⟨w,_,j+l,?_,p.trans q,sp'.trans sp,?_,?_⟩
  · have price : Mode.cost .generate+Mode.cost .chat≤71 := by decide +kernel
    omega
  · exact ⟨saved'.bx.trans saved.bx,saved'.bp.trans saved.bp,saved'.r12.trans saved.r12,
      saved'.r13.trans saved.r13,saved'.r14.trans saved.r14,saved'.r15.trans saved.r15,saved'.ctrl.trans saved.ctrl⟩
  · simpa only [sp] using kept

end ProvableZdr.Llama2c.Main.BuildTokenizerSampler
