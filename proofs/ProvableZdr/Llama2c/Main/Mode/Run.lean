import ProvableZdr.Llama2c.Main.Mode.Memory
import ProvableZdr.Llama2c.Musl.Fn.TokenOrder

namespace ProvableZdr.Llama2c.Main.Mode
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.Lift X86Proofs.CFG X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img.Fn.main
set_option maxRecDepth 18000

theorem compared (test : Test) :
    TokenOrder.comparison Test.chat.bytes test.bytes = (test.matched,test.difference) := by cases test <;> decide +kernel

private theorem savedOfKeep {v w : Regs} (k : Keep v w) : CalleeSavedKept v w := by
  obtain ⟨bx,_,bp,r12,r13,r14,r15,c⟩ := k
  exact ⟨congrArg (Value.get 64) bx,congrArg (Value.get 64) bp,congrArg (Value.get 64) r12,
    congrArg (Value.get 64) r13,congrArg (Value.get 64) r14,congrArg (Value.get 64) r15,c⟩

noncomputable def cost (test : Test) := max 1 (counts test.label).length + (7*test.matched+15+1) + 2

/-- Read the mode argument, execute the linked strcmp to its actual return,
and take the branch comparing the signed int result to zero. -/
theorem check (test : Test) (v : Regs) (m : KernelData) {mode : BitVec 64} (h : Inputs m (word v 4) mode) :
    let pushed := memStore m (word v 4-8) test.pc
    ∃ w, StepsLe Img.image (cost test) (block test.label test.body v m) (block test.next test.nextBody w pushed) ∧
      word w 4 = word v 4 ∧ Saved v w (test.probabilities v) := by
  let sp := word v 4
  let pushed := memStore m (sp-8) test.pc
  obtain ⟨a,machine,arg,literal,rsp,kept⟩ := call test v m mode h.slot h.pointer h.retWrite
  let c : Strcmp.Context := ⟨⟨a,pushed⟩,test.matched,test.difference⟩
  have asp : c.rsp = sp-8 := rsp
  have ret : c.ret = test.pc := by
    unfold Call.ret
    rw [asp]
    exact memLoad_memStore_kernel Img.image.code m _ (by decide) (by decide) _ h.retWrite
  have fr : KeptBytes m pushed (stackWrites sp) := KeptBytes.store ..
  have inputs := h.afterWrites fr
  have scan := TokenOrder.scan (i := (0 : BitVec 64))
    (a := mode) (b := test.literal) (by simpa using inputs.argument) (by simpa using inputs.literal test)
  rw [compared] at scan
  have pre : Strcmp.spec.pre c a pushed := by
    refine ⟨⟨rfl,rfl⟩,⟨asp ▸ inputs.retRead,?_⟩,?_⟩
    · rw [ret]; cases test <;> decide +kernel
    change Strcmp.Scan pushed (word a 7) (word a 6) 0 test.matched test.difference
    rw [arg,literal]; exact scan
  obtain ⟨o,⟨abi,mem,result⟩,resume⟩ := StepsLe.call (t := block test.label test.body v m) Strcmp.within lookup machine pre
  have accept : Frame.accepts (some ⟨64,test.pc⟩) o.tag = true := by rw [abi.1,ret]; simp
  have entered : Thread.enter Img.image "main" test.result o.values o.store [] =
      some (block test.result test.resultBody o.values o.store) := by
    rw [Thread.enter_of_func lookup]; cases test <;> rfl
  have ran := resume _ accept entered
  change o.store = pushed at mem
  rw [mem] at ran
  obtain ⟨w,finish,saved⟩ := resultBlock test o.values pushed result
  have outSp : word o.values 4 = sp := by rw [abi.2.1,asp]; bv_omega
  refine ⟨w,ran.trans finish,(congrArg (Value.get 64) saved.2.1).trans outSp,?_⟩
  exact (kept.afterCall abi.2.2).afterCall (savedOfKeep saved)

theorem both (v : Regs) (m : KernelData) {mode : BitVec 64} (h : Inputs m (word v 4) mode) :
    ∃ w n, StepsLe Img.image 71 (block 21 (b21 Img.place_main) v m) (block 25 (b25 Img.place_main) w n) ∧
      word w 4 = word v 4 ∧ Saved v w (word v 0) ∧ KeptBytes m n (stackWrites (word v 4)) := by
  obtain ⟨u,first,sp₁,save₁⟩ := check .generate v m h
  let middle := memStore m (word v 4-8) Test.generate.pc
  have fr : KeptBytes m middle (stackWrites (word v 4)) := KeptBytes.store ..
  obtain ⟨w,second,sp₂,save₂⟩ := check .chat u middle (sp₁ ▸ h.afterWrites fr)
  have frame := h.push fr Test.chat.pc
  rw [←sp₁] at frame
  refine ⟨w,_,first.trans second,sp₂.trans sp₁,?_,?_⟩
  · exact ⟨save₂.bx.trans save₁.bx,save₂.bp.trans save₁.bp,save₂.r12.trans save₁.r12,
      save₂.r13.trans save₁.r13,save₂.r14.trans save₁.r14,save₂.r15.trans save₁.r15,save₂.ctrl.trans save₁.ctrl⟩
  simpa only [sp₁] using frame

end ProvableZdr.Llama2c.Main.Mode
