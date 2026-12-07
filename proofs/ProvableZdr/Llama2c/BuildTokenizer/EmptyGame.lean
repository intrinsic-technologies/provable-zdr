import ProvableZdr.Llama2c.BuildTokenizer.EmptyStart

namespace ProvableZdr.Llama2c.BuildTokenizer.FreadNull
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img Musl.Stdio Musl.Stdio.Fread

/-- The real callback activation after orienting the original empty FILE. -/
structure Refill (c : Call) (a : NullCallback.Activation) : Prop where
  ready : NullCallback.Ready a
  site : ∃ o x, ModeResult c (marked c) o ∧ memLoad (marked c) (fp c) 32 &&& 16=0 ∧
    Loop c x 0 ∧ DataChild c 0 x o.store a.caller

inductive Short (c : Call) (out : Out) : Log → Prop
  | sticky (o) (mode : ModeResult c (marked c) o) (eof : memLoad (marked c) (fp c) 32 &&& 16≠0)
      (store : out.store=o.store) : Short c out []
  | callback {a o rs} (entered : Refill c a) (post : NullCallback.spec.post a o rs)
      (store : out.store=o.store) : Short c out rs

noncomputable def emptySpec : CallsSpec true where
  faultMap := some instrs.knows
  Ctx := Call
  pre c v m := c.Holds v m ∧ EmptyInput c
  post c o rs := c.Returns o ∧ o.values[22]=c.args[22] ∧ word o.values 0=0 ∧ Short c o rs
  fault K c tid u rs := ∃ a, Refill c a ∧ NullCallback.spec.fault K a tid u rs

/-- One empty-window request either returns zero items or reaches the
    scalar refill's last-byte fault, with the exact accepted reply history. -/
theorem emptyBudget (limit : Nat) : CallsBudgetAt image "fread" emptySpec limit 147 := by
  rintro c _ _ _ ⟨⟨rfl,rfl⟩,h⟩ s
  change Call at c
  obtain ⟨t,w,start,initial,loop,frame⟩ := emptyStart h.entry h.ret h.geometry h.empty h.quiet s
  have more : (0:Ptr).toNat < (size c).toNat :=
    Nat.pos_of_ne_zero (fun eq => h.entry.positive (BitVec.eq_of_toNat_eq eq))
  obtain ⟨can,flags⟩ := h.mode
  obtain ⟨o,mode,regs,state⟩ := readMode loop more h.room can flags s
  obtain ⟨x,test_,xloop⟩ := modeBranch regs s _ state.value
  have test := StepsLe.blockAt lookup test_ (by decide : max 1 (Fn.fread.counts 12).length≤2)
  have live := frame.kept state.frame h.apart
  refine ⟨t,start,?_⟩
  intro K L tid cur alone α obs acc
  by_cases ok : memLoad (marked c) (fp c) 32 &&& 16=0
  · rw [ite_eq_left ok] at test
    obtain ⟨ptr,fn,wr,apart⟩ := h.readPtr state
    obtain ⟨inner,child,call⟩ := dispatch xloop s ptr fn wr
    obtain ⟨a,eq,ready,safe⟩ := h.callback o state ok x xloop inner child
    subst inner
    obtain ⟨entry,entered,budget⟩ := NullCallback.budget 0 a a.caller.args a.caller.mem (Nat.le_refl 0)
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
        obtain ⟨ret,z,loop',frame'⟩ := NullCallback.returnStep child xloop wr ready post s live apart safe
        obtain ⟨out,path,abi,value,store,df⟩ := callbackZero loop' z more frame'.exit frame'.read frame'.unlocked
        refine ⟨_,ret,?_⟩
        apply CallReturn.segment path rfl s frame'.unarmed (fun loc => loc "fread" _ 14 _ lookup rfl)
        intro u returned
        exact CallsEnd.of_returnThread returned ⟨abi,df,value,.callback refill post store⟩ rfl
      · intros _ _ _ impossible; exact impossible.elim
      · intro u rs cert failed
        exact .inr ⟨cert,rs,⟨a,refill,failed⟩,rfl⟩
    exact (CallsInvariant.steps (fun loc => loc.enterFn start) run play).mono (by omega)
  · rw [ite_eq_right ok] at test
    obtain ⟨n,hn,run⟩ := (initial.trans mode).trans test
    obtain ⟨out,path,abi,value,store,df⟩ := partialItem xloop more live.exit live.read live.unlocked
    have last : CallsSegment L tid obs (CallsEnd (K:=K) image emptySpec c s tid obs acc) 15 acc
        (block 15 Fn.fread.b15 x o.store s) := by
      apply CallReturn.segment path rfl s live.unarmed (fun loc => loc "fread" _ 15 _ lookup rfl)
      intro u returned
      exact CallsEnd.of_returnThread returned (rs:=[]) ⟨abi,df,value,.sticky o state ok store⟩ (by simp [callsObserved])
    exact (CallsInvariant.steps (fun loc => loc.enterFn start) run last).mono (by omega)

theorem emptyContract : SatisfiesCalls image "fread" emptySpec := fun limit => ⟨147,emptyBudget limit⟩

end ProvableZdr.Llama2c.BuildTokenizer.FreadNull
