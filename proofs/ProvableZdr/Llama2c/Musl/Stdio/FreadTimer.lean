import ProvableZdr.Llama2c.Musl.Stdio.FreadRegular

namespace ProvableZdr.Llama2c.Musl.Stdio.Fread.Timer
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img ReadRequest StackWords

structure LiveFrame (c : Call) (m : KernelData) : Prop where
  exit : Fgets.ExitFrame c m
  read : Readable m (flag c) 4
  unlocked : memLoad m (flag c) 32=0

theorem LiveFrame.of_memory {c k m W} (f : LiveFrame c k) (away : ApartFrame c k W)
    (view : Memory.space m=Memory.space k)
    (load : ∀ p n, p.toNat+n/8≤Memory.userLimit → (∀ w ∈ W, Apart k p (n/8) w.1 w.2) → memLoad m p n=memLoad k p n)
    : LiveFrame c m := by
  have rd {p n} (r : Readable k p n) : Readable m p n := ⟨r.1,Accessible.of_space' view r.2⟩
  exact ⟨⟨fun i hi => rd (f.exit.read i hi),fun i hi => (load _ 64 (f.exit.read i hi).1 (away.saved i hi)).trans (f.exit.saved i hi),
    f.exit.low⟩,rd f.read,(load _ 32 f.read.1 away.lock).trans f.unlocked⟩

theorem LiveFrame.kept {c k m W} (f : LiveFrame c k) (fr : KeptBytes k m W) (away : ApartFrame c k W) : LiveFrame c m := by
  exact f.of_memory away fr.space (fun _ _ lo h => fr.load lo h)

theorem LiveFrame.callback {c k a o rs} (f : LiveFrame c k) (slot : a.caller.mem=memStore k (childSlot c) dataPC)
    (apart : ApartFrame c k [(childSlot c,8)]) (safe : ApartFrame c a.caller.mem (ReadFile.footprint a.caller a.buf))
    (r : ReadFile.TimerReady a) (post : ReadFile.timerSpec.post a o rs) : LiveFrame c o.store := by
  have fr : KeptBytes k a.caller.mem [(childSlot c,8)] := slot ▸ KeptBytes.store _ _ _
  obtain ⟨view,load⟩ := ReadFile.timerPostMemory post r
  exact (f.kept fr apart).of_memory safe view load

theorem bufferedLive {c m} (b : Buffered c m) (g : Layout c c.mem) : LiveFrame c m := by
  exact ⟨b.exitFrame,b.frame.readable (g.read .flag),b.unlocked⟩

/-- A completed refill in the fread loop. The syscall, catalogued pages,
two task phase changes, destination and lookahead are in the callback post. -/
structure RefillStep (c : Call) (n : Ptr) (m : KernelData) (a : ReadFile.Activation) (out : Out) (log : Log) : Prop where
  oriented : ∃ o : Out, ModeResult c m o ∧ ∃ v, Loop c v n ∧ DataChild c n v o.store a.caller
  ready : ReadFile.TimerReady a
  result : ReadFile.timerSpec.post a out log

/-- The accepted syscall trace and exact destination stores up to the
current loop guard. Each inductive step delivered at least one byte. -/
inductive History (c : Call) : Ptr → KernelData → Log → Prop
  | start {m} (initial : Buffered c m) : History c (takeCount c) m []
  | next {n m prior a out log} (before : History c n m prior) (callback : RefillStep c n m a out log)
      (positive : word out.values 0≠0) :
      History c (n+word out.values 0) out.store (prior++log)

inductive Result (c : Call) (out : Out) : Log → Prop
  | full {log} (history : History c (size c) out.store log) (count : word out.values 0=1) : Result c out log
  | sticky {n m log} (history : History c n m log) (incomplete : n.toNat < (size c).toNat)
      (stopped : ∃ o : Out, ModeResult c m o ∧ (memLoad m (fp c) 32 &&& 16)≠0 ∧ out.store=o.store)
      (count : word out.values 0=0) : Result c out log
  | stopped {n m prior a o log} (history : History c n m prior) (incomplete : n.toNat < (size c).toNat)
      (callback : RefillStep c n m a o log) (zero : word o.values 0=0) (store : out.store=o.store)
      (count : word out.values 0=0) : Result c out (prior++log)

abbrev RefillRoom := RefillRoomFor ReadFile.TimerReady

structure RegularReady (c : Call) : Prop where
  entry : Entry c
  ret : c.Returnable
  geometry : Layout c c.mem
  df : c.args[22].get 1=0
  iteration : ∀ n m log, History c n m log → n.toNat < (size c).toNat → RefillRoom c n m

def regularSpec : CallsSpec true where
  Ctx := Call
  size c := (size c).toNat
  pre c v m := c.Holds v m ∧ RegularReady c
  post c o log := ∃ nominal, c.Returns nominal ∧ Result c nominal log ∧ nominal.values[22].get 1 = 0 ∧
    TimersExpired nominal.store o.store ∧ o = {nominal with store := o.store}

private theorem childRestore {c n v m a} (h : DataChild c n v m a.caller) (r : Loop c v n)
    {o rs} (out : ReadFile.timerSpec.post a o rs) : Loop c o.values n := by
  obtain ⟨abi,df⟩ := ReadFile.timerPostReturns out
  apply r.keep (h.saved.trans abi.2.2) _ (df.trans h.df)
  rw [abi.2.1,h.sp,r.sp]; unfold childSlot; bv_omega

private theorem childReturn {c n v m a} (h : DataChild c n v m a.caller)
    (wr : Writable code m (childSlot c) 8) {o rs} (out : ReadFile.timerSpec.post a o rs) (s : List (Frame KernelData)) :
    Thread.ret image (dataFrames s) o = .next (block 14 Fn.fread.b14 o.values o.store s) := by
  have tag := (ReadFile.timerPostReturns out).1.1.trans (congrArg (fun x => some (⟨64,x⟩ : Value)) (h.guard wr))
  have guard : Frame.accepts (some ⟨64,dataPC⟩) o.tag=true := by rw [tag]; rfl
  rw [Thread.ret_call_of_accepts guard,Thread.enter_of_func lookup]; rfl

private theorem before {K : Knows} {L : Lifting image K} {tid} {α : Type} {obs : KernelState → Decision → List α}
    {Q : List α → Thread KernelData → Prop} {a t u n b} (path : StepsLe image n t u)
    (locality : ExpiryLocalImage image → ExpiryLocal image.code t.cursor.body) (tail : CallsSegment L tid obs Q b a u) :
    CallsSegment L tid obs Q (n+b) a t := by
  obtain ⟨j,bound,steps⟩ := path
  exact (CallsInvariant.steps locality steps tail).mono (by omega)

private theorem terminal {K : Knows} {L : Lifting image K} {tid} {α : Type} {obs : KernelState → Decision → List α}
    {c s base log b i body v m o} (clear : (c : Call).args[22].get 1=0) (known : (Fn.fread.ir place_fread).blocks i=some (body place_fread))
    (path : ExecWithin image b (block i body v m) o) (abi : c.Returns o) (res : Result c o log)
    (df : o.values[22]=c.args[22]) :
    CallsSegment L tid obs (CallsEnd (K:=K) image regularSpec c s tid obs base) b
      (base++callsObserved obs log) (block i body v m s) := by
  apply CallReturn.segmentReturning path rfl s (fun loc => loc "fread" _ i _ lookup known)
  intro u m hist done_
  exact CallsEnd.of_returnThread done_ ⟨o,abi,res,df ▸ clear,hist,rfl⟩ rfl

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
    exact (terminal (i:=10) (body:=Fn.fread.b10) h.df (by rfl) path abi
      (.full (eq ▸ store.symm ▸ past) (val.trans loop.items)) (df.trans loop.df)).mono (by decide)
  | succ fuel ih =>
    intro n v m log past loop frame task upper amount
    by_cases full : n=size c
    · have left : word v 3=0 := by rw [loop.remaining,full]; bv_omega
      obtain ⟨o,path,abi,val,store,df⟩ := complete frame.exit loop.sp loop.ctrl left frame.read frame.unlocked
      exact (terminal (i:=10) (body:=Fn.fread.b10) h.df (by rfl) path abi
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
        obtain ⟨entry,entered,budget⟩ := ReadFile.timerBudget 0 a a.caller.args a.caller.mem (Nat.le_refl 0) ⟨⟨rfl,rfl⟩,ready⟩ (dataFrames s)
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
            have r := childRestore child xloop post
            have retained := live.callback child.memory apart safe ready post
            refine ⟨_,childReturn child write post s,?_⟩
            have appendObs : acc++callsObserved obs ans=base++callsObserved obs (log++ans) := by
              simp [acc,callsObserved,List.append_assoc]
            rw [appendObs]
            rcases ReadFile.timerPostCount post ready with stopped|⟨q,_,_,_,_,positive,cap⟩
            · obtain ⟨out,finish,abi,val,store,df⟩ := callbackZero r stopped more retained.exit retained.read retained.unlocked
              exact (terminal (i:=14) (body:=Fn.fread.b14) h.df (by rfl) finish abi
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
          h.df (by rfl) path abi (Result.sticky past more ⟨oriented,state,ok,store⟩ value) df
        exact (before (orientation.trans testPath) (fun loc => loc "fread" _ 10 _ lookup rfl) stopped).mono (by unfold loopBudget; omega)

/-- Public one-item fread with an arbitrarily short buffered prefix and
any number of positive short refills before completion, EOF or error. -/
theorem regular_budget : ∀ limit, CallsBudgetAt image "fread" regularSpec limit (144*limit+100) := by
  intro limit c v m sizeCap hp s
  obtain ⟨⟨rfl,rfl⟩,r⟩ := hp
  change Call at c
  obtain ⟨t,w,k,entered,⟨j,bound,path⟩,regs,initial⟩ := startLoop r.entry r.ret r.geometry r.df s
  have taken : (takeCount c).toNat ≤ (size c).toNat := by unfold takeCount; rw [clipped_length]; exact Nat.min_le_right ..
  refine ⟨t,entered,?_⟩
  intro K L tid cur only α obs acc
  have start : CallsTaskEntry c.mem tid := ⟨cur,only⟩
  obtain ⟨b,eq⟩ := initial.frame.eq
  have nested : CallsTaskEntry k tid := start.of_tasks (by rw [eq]) (by rw [eq])
  have tail := regularLoop (L:=L) (tid:=tid) (obs:=obs) r s acc (limit-(takeCount c).toNat) (.start initial) regs
    (bufferedLive initial r.geometry) nested taken (by change (size c).toNat≤limit at sizeCap; omega)
  change (size c).toNat≤limit at sizeCap
  simp only [callsObserved,List.flatMap_nil,List.append_nil] at tail
  exact (CallsInvariant.steps (fun loc => loc.enterFn entered) path tail).mono (by unfold Memcpy.bound at bound; unfold loopBudget; omega)

theorem regular_contract : SatisfiesCalls image "fread" regularSpec := fun limit => ⟨_,regular_budget limit⟩

end ProvableZdr.Llama2c.Musl.Stdio.Fread.Timer
