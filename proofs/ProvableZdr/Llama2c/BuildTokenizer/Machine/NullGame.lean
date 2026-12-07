import ProvableZdr.Llama2c.BuildTokenizer.EmptyStart
import ProvableZdr.Llama2c.BuildTokenizer.Machine.BufferedRead
import ProvableZdr.Llama2c.BuildTokenizer.Machine.NullReturn

namespace ProvableZdr.Llama2c.BuildTokenizer.Machine.NullRead
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img Musl.Stdio Musl.Stdio.Fread FreadNull

structure EmptyReady (c : Call) : Prop where
  entry : Entry c
  ret : c.Returnable
  geometry : Fread.Layout c c.mem
  null : dst c=0
  empty : first c=last c
  room : ModeRoom c (marked c)
  stream : FileRep (marked c) (fp c) .tokenizer
  apart : ApartFrame c (marked c) (modeWrites c)
  callback : ∀ o, ModeResult c (marked c) o → memLoad (marked c) (fp c) 32 &&& 16=0 →
    ∀ x, Loop c x 0 → ∀ inner, DataChild c 0 x o.store inner →
      ∃ a : NullCallback.Activation, a.caller=inner ∧ NullCallback.Timer.Ready a ∧ ApartFrame c inner.mem (ReadFile.footprint inner a.buf)

/-- The real callback activation after orienting the original empty FILE. -/
structure Refill (c : Call) (a : NullCallback.Activation) : Prop where
  ready : NullCallback.Timer.Ready a
  site : ∃ o x, ModeResult c (marked c) o ∧ memLoad (marked c) (fp c) 32 &&& 16=0 ∧
    Loop c x 0 ∧ DataChild c 0 x o.store a.caller

inductive Short (c : Call) (out : Out) : Log → Prop
  | sticky (o) (mode : ModeResult c (marked c) o) (eof : memLoad (marked c) (fp c) 32 &&& 16≠0)
      (store : out.store=o.store) : Short c out []
  | callback {a o rs} (entered : Refill c a) (post : NullCallback.Timer.spec.post a o rs)
      (store : out.store=o.store) : Short c out rs

noncomputable def emptySpec : CallsSpec true where
  faultMap := some instrs.knows
  Ctx := Call
  pre c v m := c.Holds v m ∧ EmptyReady c
  post c o rs := ∃ nominal : Out, c.Returns nominal ∧ nominal.values[22]=c.args[22] ∧
    word nominal.values 0=0 ∧ Short c nominal rs ∧ TimersExpired nominal.store o.store ∧ o={nominal with store := o.store}
  fault K c tid u rs := ∃ a, Refill c a ∧ NullCallback.Timer.spec.fault K a tid u rs

/-- One empty-window request either returns zero items or reaches the
    scalar refill's last-byte fault, with the exact accepted reply history. -/
theorem emptyBudget (limit : Nat) : CallsBudgetAt image "fread" emptySpec limit 147 := by
  rintro c _ _ _ ⟨⟨rfl,rfl⟩,h⟩ s
  change Call at c
  obtain ⟨t,w,start,initial,loop,frame⟩ := emptyStartFrame h.entry h.ret h.geometry h.empty s
  have more : (0:Ptr).toNat < (size c).toNat :=
    Nat.pos_of_ne_zero (fun eq => h.entry.positive (BitVec.eq_of_toNat_eq eq))
  obtain ⟨can,flags⟩ := emptyMode h.stream
  obtain ⟨o,mode,regs,state⟩ := readMode loop more h.room can flags s
  obtain ⟨x,test_,xloop⟩ := modeBranch regs s _ state.value
  have test := StepsLe.blockAt lookup test_ (by decide : max 1 (Fn.fread.counts 12).length≤2)
  have live := frame.kept state.frame h.apart
  refine ⟨t,start,?_⟩
  intro K L tid cur alone α obs acc
  by_cases ok : memLoad (marked c) (fp c) 32 &&& 16=0
  · rw [ite_eq_left ok] at test
    obtain ⟨ptr,fn,wr,apart⟩ := emptyReadPtr h.room h.stream h.apart state
    obtain ⟨inner,child,call⟩ := dispatch xloop s ptr fn wr
    obtain ⟨a,eq,ready,safe⟩ := h.callback o state ok x xloop inner child
    subst inner
    obtain ⟨entry,entered,budget⟩ := NullCallback.Timer.budget 0 a a.caller.args a.caller.mem (Nat.le_refl 0)
      ⟨⟨rfl,rfl⟩,ready⟩ (dataFrames s)
    rw [entered] at call
    have called := StepsLe.blockAt lookup call (by decide : max 1 (Fn.fread.counts 13).length≤4)
    obtain ⟨d,hd,run⟩ := ((initial.trans mode).trans test).trans called
    obtain ⟨_,initEq⟩ := (initialFrame c).eq
    obtain ⟨_,modeEq⟩ := state.frame.eq
    obtain ⟨_,pushEq⟩ := memStore_kernel_eq o.store (childSlot c) dataPC
    have current : CallsTaskEntry a.caller.mem tid := (show CallsTaskEntry c.mem tid from ⟨cur,alone⟩).of_tasks
      (by rw [child.memory,pushEq,modeEq,initEq]) (by rw [child.memory,pushEq,modeEq,initEq])
    have enteredStore := enterFn_store (Thread.Outcome.ofOption_eq_next.mpr entered)
    have refill : Refill c a := ⟨ready,o,x,state,ok,xloop,child⟩
    have play : CallsSegment L tid obs (CallsEnd (K:=K) image emptySpec c s tid obs acc) (60+(17+1)) acc entry := by
      apply Calls.resumeOrStop (b:=17) (budget K L tid current.current current.alone α obs acc) (enteredStore ▸ current)
      · intro childOut rs post _
        obtain ⟨ret,z,loop',frame'⟩ := NullCallback.Timer.returnStep child xloop wr ready post s live apart safe
        obtain ⟨out,path,abi,value,store,df⟩ := callbackZero loop' z more frame'.exit frame'.read frame'.unlocked
        refine ⟨_,ret,?_⟩
        apply CallReturn.segmentReturning path rfl s (fun loc => loc "fread" _ 14 _ lookup rfl)
        intro u k times returned
        exact CallsEnd.of_returnThread returned ⟨out,abi,df,value,.callback refill post store,times,rfl⟩ rfl
      · intros _ _ _ impossible; exact impossible.elim
      · intro u rs cert failed
        exact .inr ⟨cert,rs,⟨a,refill,failed⟩,rfl⟩
    exact (CallsInvariant.steps (fun loc => loc.enterFn start) run play).mono (by omega)
  · rw [ite_eq_right ok] at test
    obtain ⟨n,hn,run⟩ := (initial.trans mode).trans test
    obtain ⟨out,path,abi,value,store,df⟩ := partialItem xloop more live.exit live.read live.unlocked
    have last : CallsSegment L tid obs (CallsEnd (K:=K) image emptySpec c s tid obs acc) 15 acc
        (block 15 Fn.fread.b15 x o.store s) := by
      apply CallReturn.segmentReturning path rfl s (fun loc => loc "fread" _ 15 _ lookup rfl)
      intro u k times returned
      exact CallsEnd.of_returnThread returned (rs:=[]) ⟨out,abi,df,value,.sticky o state ok store,times,rfl⟩ (by simp [callsObserved])
    exact (CallsInvariant.steps (fun loc => loc.enterFn start) run last).mono (by omega)

theorem emptyContract : SatisfiesCalls image "fread" emptySpec := fun limit => ⟨147,emptyBudget limit⟩

/-- The window comparison in the real FILE selects the applicable proof.
    Both alternatives describe the same public one-item call. -/
noncomputable def spec : CallsSpec true where
  faultMap := some instrs.knows
  Ctx := Call
  pre c v m := c.Holds v m ∧ if first c=last c then EmptyReady c else BufferedReady c
  post c o rs := first c=last c ∧ emptySpec.post c o rs
  fault K c tid u rs := if first c=last c then emptySpec.fault K c tid u rs else bufferedSpec.fault K c tid u rs

/-- The two null-destination sites in build_tokenizer use this contract.
    Its only normal return is zero items, after sticky EOF or one syscall. -/
theorem budget (limit : Nat) : CallsBudgetAt image "fread" spec limit 147 := by
  rintro c v m _ ⟨args,h⟩ s
  by_cases empty : first c=last c
  · rw [ite_eq_left empty] at h
    obtain ⟨t,ent,run⟩ := emptyBudget limit c v m (Nat.zero_le _) ⟨args,h⟩ s
    refine ⟨t,ent,?_⟩
    intro K L tid cur only α obs acc
    apply Calls.mapEnd (run K L tid cur only α obs acc)
    rintro a u ((⟨F,o,rs,fn_,last,stack,out,post,log⟩|⟨_,_,no,_⟩)|⟨cert,rs,fault,log⟩)
    · exact CallsEnd.of_returnThread ⟨F,fn_,last,stack,out⟩ ⟨empty,post⟩ log
    · exact no.elim
    · exact .inr ⟨cert,rs,by simpa only [spec,ite_eq_left empty] using fault,log⟩
  · rw [ite_eq_right empty] at h
    obtain ⟨t,ent,run⟩ := bufferedBudget limit c v m (Nat.zero_le _) ⟨args,h⟩ s
    refine ⟨t,ent,?_⟩
    intro K L tid cur only α obs acc
    apply CallsSegment.mono (n:=48)
    · apply Calls.mapEnd (run K L tid cur only α obs acc)
      rintro a u ((⟨_,_,_,_,_,_,_,no,_⟩|⟨_,_,no,_⟩)|⟨cert,rs,fault,log⟩)
      · exact no.elim
      · exact no.elim
      · exact .inr ⟨cert,rs,by simpa only [spec,ite_eq_right empty] using fault,log⟩
    · decide

theorem contract : SatisfiesCalls image "fread" spec := fun limit => ⟨147,budget limit⟩

end ProvableZdr.Llama2c.BuildTokenizer.Machine.NullRead
