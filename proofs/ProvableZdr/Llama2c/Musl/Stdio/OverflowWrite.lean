import ProvableZdr.Llama2c.Musl.Stdio.OverflowWriteFrame

namespace ProvableZdr.Llama2c.Musl.Stdio.Overflow
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img StackWords

abbrev Out := CFG.Output Value KernelData Reg.count
abbrev History := List (KernelState × Decision)

theorem replyTest {c v m} (r : Live c v) :
    ∃ w, (block 9 Fn.__overflow.b9 v m).blockStep image=.next
      (if word v 0=1 then block 10 Fn.__overflow.b10 w m else block 7 Fn.__overflow.b7 w m) ∧ Live c w := by
  rw [Thread.blockStep_enter lookup,Fn.__overflow.b9_eval]
  simp only [cmpSpec_ZF,Bool.not_eq_true']
  by_cases one : word v 0=1
  · have yes : Value.get 64 v[0]=1 := one
    simp only [yes,beq_self_eq_true,Bool.true_eq_false,↓reduceIte,ite_eq_left one,Thread.transfer_jump_local,
      Thread.enter_of_func lookup,Fn.__overflow.ir,Table.reduceGet?,Option.map_some,Thread.Outcome.ofOption_some]
    exact ⟨_,rfl,⟨r.sp,r.file,r.bp,r.r12,r.r13,r.r14,r.r15,r.ctrl⟩⟩
  · have no : (Value.get 64 v[0]==1)=false := beq_eq_false_iff_ne.mpr one
    simp only [no,↓reduceIte,ite_eq_right one,Thread.transfer_jump_local,Thread.enter_of_func lookup,
      Fn.__overflow.ir,Table.reduceGet?,Option.map_some,Thread.Outcome.ofOption_some]
    exact ⟨_,rfl,⟨r.sp,r.file,r.bp,r.r12,r.r13,r.r14,r.r15,r.ctrl⟩⟩

theorem failedReturn {c v m} (r : Live c v) (e : ExitFrame c m) :
    ∃ o, ExecWithin image 5 (block 7 Fn.__overflow.b7 v m) o ∧ c.Returns o ∧ word o.values 0=0xffffffff ∧ o.store=m := by
  have set : ∃ w, (block 7 Fn.__overflow.b7 v m).blockStep image=.next (block 11 Fn.__overflow.b11 w m) ∧
      Live c w ∧ word w 0=0xffffffff := by
    rw [Thread.blockStep_enter lookup,Fn.__overflow.b7_eval]
    simp only [Thread.transfer_jump_local,Thread.enter_of_func lookup,Fn.__overflow.ir,Table.reduceGet?,Option.map_some,Thread.Outcome.ofOption_some]
    exact ⟨_,rfl,⟨r.sp,r.file,r.bp,r.r12,r.r13,r.r14,r.r15,r.ctrl⟩,rfl⟩
  obtain ⟨w,go,wr,ax⟩ := set
  obtain ⟨o,path,abi,val,mem⟩ := finish wr e
  exact ⟨o,(StepsLe.blockAt lookup go (by decide : max 1 (Fn.__overflow.counts 7).length≤2)).exec path,abi,val.trans ax,mem⟩

theorem sentReturn {c v m} (r : Live c v) (e : ExitFrame c m) :
    ∃ o, ExecWithin image 4 (block 10 Fn.__overflow.b10 v m) o ∧ c.Returns o ∧ word o.values 0=value c ∧ o.store=m := by
  have addr : Value.get 64 v[4]+15=byteSlot c := by change word v 4+15=_; rw [r.sp]; unfold byteSlot slot; dsimp; bv_omega
  have load : ∃ w, (block 10 Fn.__overflow.b10 v m).blockStep image=.next (block 11 Fn.__overflow.b11 w m) ∧
      Live c w ∧ word w 0=value c := by
    rw [Thread.blockStep_enter lookup,Fn.__overflow.b10_eval,addr,ite_eq_left e.byteRead,e.byteVal]
    simp only [Thread.transfer_jump_local,Thread.enter_of_func lookup,Fn.__overflow.ir,Table.reduceGet?,Option.map_some,Thread.Outcome.ofOption_some]
    exact ⟨_,rfl,⟨r.sp,r.file,r.bp,r.r12,r.r13,r.r14,r.r15,r.ctrl⟩,rfl⟩
  obtain ⟨w,go,wr,ax⟩ := load
  obtain ⟨o,path,abi,val,mem⟩ := finish wr e
  exact ⟨o,(StepsLe.blockAt lookup go (by decide : max 1 (Fn.__overflow.counts 10).length≤1)).exec path,abi,val.trans ax,mem⟩

def WritePost (c : Call) (first : Bool) (o : Out) (rs : History) : Prop :=
  c.Returns o ∧ NoArmedTimer o.store ∧ ∃ (v : Regs) (a : WriterCase.Activation first) (mid : Out),
    Live c v ∧ WriterChild c v (setup c) (WriterCase.caller first a) ∧ WriterCase.ready first a ∧ WriterCase.post first a mid rs ∧
    memLoad (WriterCase.caller first a).mem (word (WriterCase.caller first a).args 6) 8=byte c ∧
    o.store=mid.store ∧ word o.values 0=(if word mid.values 0=1 then value c else 0xffffffff)

def writeSpec : CallsSpec true where
  Ctx := Call × Bool
  pre a v m := a.1.Holds v m ∧ WriteRoom a.1 a.2
  post a := WritePost a.1 a.2

theorem writeReturn {c first v a mid rs} (h : WriteRoom c first) (r : Live c v)
    (child : WriterChild c v (setup c) (WriterCase.caller first a)) (rd : WriterCase.ready first a)
    (post : WriterCase.post first a mid rs) :
    ∃ o, ExecWithin image 7 (block 9 Fn.__overflow.b9 mid.values mid.store) o ∧ WritePost c first o rs := by
  obtain ⟨abi,_,nt⟩ := WriterCase.postReturn rd post
  have frame := h.afterWriter r child rd post
  obtain ⟨w,test,wr⟩ := replyTest (child.resume r abi)
  by_cases one : word mid.values 0=1
  · rw [ite_eq_left one] at test
    obtain ⟨o,path,ret,value,mem⟩ := sentReturn wr frame
    refine ⟨o,((StepsLe.blockAt lookup test (by decide : max 1 (Fn.__overflow.counts 9).length≤2)).exec path).mono (by decide),
      ret,mem ▸ nt,v,a,mid,r,child,rd,post,child.byteAtCall h.entry,mem,?_⟩
    rw [ite_eq_left one]; exact value
  · rw [ite_eq_right one] at test
    obtain ⟨o,path,ret,value,mem⟩ := failedReturn wr frame
    refine ⟨o,(StepsLe.blockAt lookup test (by decide : max 1 (Fn.__overflow.counts 9).length≤2)).exec path,
      ret,mem ▸ nt,v,a,mid,r,child,rd,post,child.byteAtCall h.entry,mem,?_⟩
    rw [ite_eq_right one]; exact value

theorem writeBudget : ∀ N, CallsBudgetAt image "__overflow" writeSpec N 145 := by
  intro lim a v m _ hp s
  rcases a with ⟨c,first⟩
  obtain ⟨⟨rfl,rfl⟩,h⟩ := hp
  obtain ⟨t,w,start,front,r,_⟩ := choose h.entry h.allowed s
  rw [ite_eq_left h.send] at front
  have geometry := setupFrame c
  have wr := geometry.writable (h.entry.room.write 4 (by decide))
  have file := WriteRequest.fileAccessOfSpace h.entry.file geometry.space
  obtain ⟨inner,child,call⟩ := writerDispatch r file first h.target wr s
  obtain ⟨a,same,ready⟩ := h.callback w inner r child
  subst inner
  obtain ⟨u,entered,run⟩ := WriterCase.uniformBudget first 0 a _ _ (Nat.le_refl 0) ⟨⟨rfl,rfl⟩,ready⟩ (writeFrames s)
  rw [entered] at call
  obtain ⟨j,cap,path⟩ := front.trans (StepsLe.blockAt lookup call (by decide : max 1 (Fn.__overflow.counts 8).length≤4))
  obtain ⟨back,store⟩ := (geometry.trans (KeptBytes.store (setup c) (childSlot c) writePC)).eq
  have input := child.memory.trans store
  refine ⟨t,start,?_⟩
  intro K L tid cur only α obs acc
  have nested : CallsTaskEntry (WriterCase.caller first a).mem tid :=
    (show CallsTaskEntry c.mem tid from ⟨cur,only⟩).of_tasks (by rw [input]) (by rw [input])
  have atEntry := enterFn_store (Thread.Outcome.ofOption_eq_next.mpr entered)
  have tail : CallsSegment L tid obs (CallsEnd (K:=K) image writeSpec (c,first) s tid obs acc) ((if first then 95 else 71)+(7+1)) acc u := by
    apply Calls.resumeOrStop (b:=7) (run K L tid nested.current nested.alone α obs acc) (atEntry ▸ nested)
    · intro mid rs body _
      have result := WriterCase.postReturn ready body
      obtain ⟨o,path,out⟩ := writeReturn h r child ready body
      refine ⟨_,child.retStep wr result.1 s,?_⟩
      apply CallReturn.segment path rfl s result.2.2 (fun loc => loc "__overflow" _ 9 _ lookup rfl)
      intro u ret; exact CallsEnd.of_returnThread ret out rfl
    · intro u rs stop impossible; exact impossible.elim
    · intro u rs fault impossible; exact impossible.elim
  apply (CallsInvariant.steps (fun loc => loc.enterFn start) path tail).mono
  split <;> omega

theorem writeContract : SatisfiesCalls image "__overflow" writeSpec := fun N => ⟨145,writeBudget N⟩

end ProvableZdr.Llama2c.Musl.Stdio.Overflow
