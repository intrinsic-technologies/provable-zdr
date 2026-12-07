import ProvableZdr.Llama2c.Musl.Stdio.OpenEntry

namespace ProvableZdr.Llama2c.Musl.Stdio.OpenEntry
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img StackWords

/-- Both public entry blocks call strchr on the validator table. Its exact stack
stores and positive return select the __fmodeflags or malloc call block. -/
theorem validated {c} (h : Entry c) (fd : Bool) (s : List (Frame KernelData)) :
    ∃ t w, Thread.enterFn image (name fd) c.args c.mem s=some t ∧
      StepsLe image 61 t (nextBlock fd w (save c (searched c fd) c.mem) s) ∧
      word w 4=slot c (5 : Slot) ∧ Saved c fd w := by
  obtain ⟨v,call_,stack,ptr,char,regs⟩ := push h fd s
  let inner : ModeSearch.Context := ⟨⟨v,linked c fd⟩,mode c,.validate⟩
  have sp : inner.rsp=c.rsp-48 := stack
  have pc : inner.ret=returnPC fd := by
    change memLoad (save c (spills c fd) c.mem) (word v 4) 64=_
    rw [stack,save_append]
    apply memLoad_memStore_kernel code _ _ (by decide) (by decide)
    exact (save_kept c (pushed c fd) c.mem).writable (h.room.write 6 (by decide))
  have pre : ModeSearch.spec.pre inner v inner.mem := by
    refine ⟨⟨rfl,rfl⟩,h.ready (spills c fd) v .validate 6 (by decide) stack ptr char ?_⟩
    change inner.ret.toNat<Memory.userLimit; rw [pc]; cases fd <;> decide
  obtain ⟨o,post,resume⟩ := StepsLe.call ModeSearch.within (c:=inner) (lookup fd) call_ pre
  obtain ⟨ret,ax,mem⟩ := post
  have accepted : Frame.accepts (some ⟨64,returnPC fd⟩) o.tag=true := by rw [ret.1,pc]; cases fd <;> decide
  have back : Thread.enter image (name fd) 1 o.values o.store s=some (verifyBlock fd o.values o.store s) := by
    rw [Thread.enter_of_func (lookup fd)]; cases fd <;> rfl
  have walk := resume _ accepted back
  have savedMem : o.store=save c (searched c fd) c.mem := by
    rw [mem,save_append,ModeSearch.savedShift c inner.toCall 6 (n:=10) (by decide) sp]
    change save c [(7,word v 3),(8,Strchr.returnPC),(9,114)] _=_
    rw [regs.bx]
  have result : word o.values 0=ModeSearch.allowed := ax
  have yes : ∃ w, (verifyBlock fd o.values o.store s).blockStep image=.next (nextBlock fd w o.store s) ∧
      word w 4=word o.values 4 ∧ CalleeSavedKept o.values w := by
    cases fd
    all_goals rw [Thread.blockStep_enter (lookup _)]
    all_goals simp only [Bool.false_eq_true,↓reduceIte]
    · rw [Fn.fopen.b1_eval]
      unfold word at result
      rw [result]
      simp only [BitVec.and_self,Refine.testFlags_ZF,show (ModeSearch.allowed==0)=false from rfl,
        Bool.false_eq_true,↓reduceIte,Thread.transfer_jump_local,Thread.enter_of_func (lookup false),
        ir,Bool.false_eq_true,Fn.fopen.ir,Table.reduceGet?,Option.map_some,Thread.Outcome.ofOption_some]
      exact ⟨_,rfl,rfl,CalleeSavedKept.refl _⟩
    · rw [Fn.__fdopen.b1_eval]
      unfold word at result
      rw [result]
      simp only [BitVec.and_self,Refine.testFlags_ZF,show (ModeSearch.allowed==0)=false from rfl,
        Bool.false_eq_true,↓reduceIte,Thread.transfer_jump_local,Thread.enter_of_func (lookup true),
        ir,Fn.__fdopen.ir,Table.reduceGet?,Option.map_some,Thread.Outcome.ofOption_some]
      exact ⟨_,rfl,rfl,CalleeSavedKept.refl _⟩
  obtain ⟨w,yes,top,keep⟩ := yes
  have pass := StepsLe.blockAt (lookup fd) yes (n:=2) (by cases fd <;> decide)
  have path := walk.trans pass
  rw [savedMem] at path
  refine ⟨_,_,?_,path.mono ?_,?_,regs.kept (ret.2.2.trans keep)⟩
  · rw [Thread.enterFn_of_func (lookup fd)]; cases fd <;> rfl
  · change max 1 ((ir fd).counts 0).length+(9*ModeSearch.Key.validate.stop+48+1)+2≤61
    cases fd <;> decide
  · rw [top,ret.2.1,sp]; unfold slot; dsimp; bv_omega

end ProvableZdr.Llama2c.Musl.Stdio.OpenEntry
