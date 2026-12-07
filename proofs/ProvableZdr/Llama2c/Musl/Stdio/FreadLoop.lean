import ProvableZdr.Llama2c.Musl.Stdio.FreadHistory
import ProvableZdr.Llama2c.Calls.Segments

namespace ProvableZdr.Llama2c.Musl.Stdio.Fread
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img

private theorem before {K : Knows} {L : Lifting image K} {tid} {α : Type} {obs : KernelState → Decision → List α}
    {Q : List α → Thread KernelData → Prop} {a t u n b} (path : StepsLe image n t u)
    (locality : ExpiryLocalImage image → ExpiryLocal image.code t.cursor.body) (tail : CallsSegment L tid obs Q b a u) :
    CallsSegment L tid obs Q (n+b) a t := by
  obtain ⟨j,bound,steps⟩ := path
  exact (CallsInvariant.steps locality steps tail).mono (by omega)

private theorem terminal {K : Knows} {L : Lifting image K} {tid} {α : Type} {obs : KernelState → Decision → List α}
    {c s base log b i body v m o} (clear : (c : Call).args[22].get 1=0) (known : (Fn.fread.ir place_fread).blocks i=some (body place_fread))
    (path : ExecWithin image b (block i body v m) o) (abi : c.Returns o) (nt : NoArmedTimer m) (res : Result c o log)
    (df : o.values[22]=c.args[22]) :
    CallsSegment L tid obs (CallsEnd (K:=K) image regularSpec c s tid obs base) b
      (base++callsObserved obs log) (block i body v m s) := by
  apply CallReturn.segment path rfl s nt (fun loc => loc "fread" _ i _ lookup known)
  intro u done_
  exact CallsEnd.of_returnThread done_ ⟨abi,res,df ▸ clear⟩ rfl

abbrev loopBudget (fuel : Nat) := 140*fuel+20

/-- A positive callback strictly reduces the remaining byte count. A
zero return or pre-existing EOF stops the current item, including after
a partial kernel or FILE-buffer copy. -/
theorem regularLoop {K : Knows} {L : Lifting image K} {tid} {α : Type} {obs : KernelState → Decision → List α}
    {c} (h : RegularReady c) (s : List (Frame KernelData)) (base : List α) (fuel : Nat) :
    ∀ {n v m log}, History c n m log → Loop c v n → LiveFrame c m → CallsTaskEntry m tid →
      n.toNat≤(size c).toNat → (size c).toNat-n.toNat≤fuel →
      CallsSegment L tid obs (CallsEnd (K:=K) image regularSpec c s tid obs base) (loopBudget fuel)
        (base++callsObserved obs log) (block 10 Fn.fread.b10 v m s) := by
  induction fuel with
  | zero =>
    intro n v m log past loop frame _ upper noneLeft
    have eq : n=size c := BitVec.eq_of_toNat_eq (by omega)
    have left : word v 3=0 := by rw [loop.remaining,eq]; bv_omega
    obtain ⟨o,path,abi,val,store,df⟩ := complete frame.exit loop.sp loop.ctrl left frame.read frame.unlocked
    exact (terminal (i:=10) (body:=Fn.fread.b10) h.df (by rfl) path abi frame.unarmed
      (.full (eq ▸ store.symm ▸ past) (val.trans loop.items)) (df.trans loop.df)).mono (by decide)
  | succ fuel ih =>
    intro n v m log past loop frame task upper amount
    by_cases full : n=size c
    · have left : word v 3=0 := by rw [loop.remaining,full]; bv_omega
      obtain ⟨o,path,abi,val,store,df⟩ := complete frame.exit loop.sp loop.ctrl left frame.read frame.unlocked
      exact (terminal (i:=10) (body:=Fn.fread.b10) h.df (by rfl) path abi frame.unarmed
        (.full (full ▸ store.symm ▸ past) (val.trans loop.items)) (df.trans loop.df)).mono (by unfold loopBudget; omega)
    · have more : n.toNat<(size c).toNat := by
        have diff : n.toNat≠(size c).toNat := fun eq => full (BitVec.eq_of_toNat_eq eq); omega
      have g := h.iteration n m log past more
      obtain ⟨empty,allowed⟩ := g.mode
      obtain ⟨oriented,orientation,regs,state⟩ := readMode loop more g.room empty allowed s
      obtain ⟨x,test_,xloop⟩ := modeBranch regs s _ state.value
      have testPath := StepsLe.blockAt lookup test_ (by decide : max 1 (Fn.fread.counts 12).length≤2)
      have live := frame.kept state.frame g.apart
      by_cases ok : memLoad m (fp c) 32 &&& 16=0
      · rw [ite_eq_left ok] at testPath
        obtain ⟨ptr,fn,write,apart⟩ := g.readPtr state
        obtain ⟨inner,child,call⟩ := dispatch xloop s ptr fn write
        obtain ⟨a,eq,ready,safe⟩ := g.callback oriented state ok x xloop inner child
        subst inner
        obtain ⟨entry,entered,budget⟩ := ReadFile.budget 0 a a.caller.args a.caller.mem (Nat.le_refl 0) ⟨⟨rfl,rfl⟩,ready⟩ (dataFrames s)
        rw [entered] at call
        have called := StepsLe.blockAt lookup call (by decide : max 1 (Fn.fread.counts 13).length≤4)
        have route := (orientation.trans testPath).trans called
        obtain ⟨b,beforeEq⟩ := state.frame.eq
        obtain ⟨b',innerEq⟩ := memStore_kernel_eq oriented.store (childSlot c) dataPC
        have current : CallsTaskEntry a.caller.mem tid := task.of_tasks
          (by rw [child.memory,innerEq,beforeEq]) (by rw [child.memory,innerEq,beforeEq])
        let acc : List α := base++callsObserved obs log
        have enteredStore := enterFn_store (Thread.Outcome.ofOption_eq_next.mpr entered)
        have callee : CallsSegment L tid obs (CallsEnd (K:=K) image regularSpec c s tid obs base)
            (70+(loopBudget fuel+17+1)) (base++callsObserved obs log) entry := by
          apply Calls.resumeOrStop (b:=loopBudget fuel+17) (budget K L tid current.current current.alone α obs acc) (enteredStore ▸ current)
          · intro o ans post task'
            have result : RefillStep c n m a o ans := ⟨⟨oriented,state,x,xloop,child⟩,ready,post⟩
            have r := child.restore xloop post
            have retained := live.callback child.memory apart safe ready post
            refine ⟨_,child.returnStep write post s,?_⟩
            have appendObs : acc++callsObserved obs ans=base++callsObserved obs (log++ans) := by
              simp [acc,callsObserved,List.append_assoc]
            rw [appendObs]
            rcases post.count ready with stopped|⟨q,_,_,_,_,positive,cap⟩
            · obtain ⟨out,finish,abi,val,store,df⟩ := callbackZero r stopped more retained.exit retained.read retained.unlocked
              exact (terminal (i:=14) (body:=Fn.fread.b14) h.df (by rfl) finish abi retained.unarmed
                (.stopped past more result stopped store val) df).mono (by omega)
            · have got : word o.values 0 ≠ 0 := by intro z; rw [z] at positive; contradiction
              obtain ⟨u,path,reg⟩ := retry r got s
              rw [child.count,BitVec.toNat_sub_of_le (BitVec.le_def.mpr upper)] at cap
              have limit := (size c).isLt
              have sum : (n+word o.values 0).toNat=n.toNat+(word o.values 0).toNat := by bv_omega
              have next := ih (past.next result got) reg retained task' (by rw [sum]; omega) (by rw [sum]; omega)
              exact (before path (fun loc => loc "fread" _ 14 _ lookup rfl) next).mono (by omega)
          · intros _ _ _ impossible; exact impossible.elim
          · intros _ _ _ impossible; exact impossible.elim
        exact (before route (fun loc => loc "fread" _ 10 _ lookup rfl) callee).mono (by unfold loopBudget; omega)
      · rw [ite_eq_right ok] at testPath
        obtain ⟨o,path,abi,value,store,df⟩ := partialItem xloop more live.exit live.read live.unlocked
        have stopped := terminal (L:=L) (tid:=tid) (obs:=obs) (base:=base) (s:=s) (i:=15) (body:=Fn.fread.b15)
          h.df (by rfl) path abi live.unarmed (Result.sticky past more ⟨oriented,state,ok,store⟩ value) df
        exact (before (orientation.trans testPath) (fun loc => loc "fread" _ 10 _ lookup rfl) stopped).mono (by unfold loopBudget; omega)

end ProvableZdr.Llama2c.Musl.Stdio.Fread
