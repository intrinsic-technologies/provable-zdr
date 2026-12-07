import ProvableZdr.Llama2c.CallLegs.AnnotatedCall
import ProvableZdr.Llama2c.Main.BuildTransformer.Interval

namespace ProvableZdr.Llama2c.Composition.CallLegs
open X86 X86Proofs X86Proofs.VM X86Proofs.Lift LinuxUser LinuxUserProofs LinuxUserProofs.Platform LinuxUserProofs.VM
open Spec Concrete

/-- Site coverage of a suffix from this exact decision prefix. The destination
    can be the caller's cut, beyond the RET of the current inner allocator. -/
def SitesFrom (l : Launch) (dest : Cut) (now : List Decision) : Prop :=
  ∀ tail, (Ladder.trace P l.initial (now++tail)).ending=.exhausted →
    SiteFacts l (now++tail) ∨ ∃ front rest, tail=front++rest ∧ SiteBoundary l dest (now++front)

theorem SitesFrom.boundary {l dest now} (reached : SiteBoundary l dest now) : SitesFrom l dest now :=
  fun tail _ => .inr ⟨[],tail,rfl,by simpa only [List.append_nil] using reached⟩

theorem SitesFrom.interval {l a b} (admits : ∀ ds, SiteBoundary l a ds →
    (Ladder.trace P l.initial ds).ending=.exhausted → SitesFrom l b ds) : SiteInterval l a (some b) := by
  intro ds tail start ex
  rcases admits ds start (initialExhausted ex) tail ex with seen|⟨front,rest,eqn,cut⟩
  · exact .inl seen
  · exact .inr ⟨b,front,rest,rfl,eqn,cut⟩

/-- An annotated native continuation keeps both its machine game and the
    decision-indexed site observations for the same physical execution. -/
structure IndexedToCut (l : Launch) (dest : Cut) (stop : KernelState → Prop)
    (now : List Decision) (s : KernelState) (budget : Nat) : Prop where
  game : ToCut l stop s budget
  sites : SitesFrom l dest now

theorem IndexedToCut.finish {l dest stop now s b} (done_ : stop s)
    (reached : SiteBoundary l dest now) : IndexedToCut l dest stop now s b :=
  ⟨.finish done_,.boundary reached⟩

theorem RowReturn.boundary {l site entry ds finish H J}
    (post : RowReturn l site entry ds finish J) (start : CutState l site.entry ds H)
    (ex : (Ladder.trace P l.initial finish).ending=.exhausted) (pipe : PipeFrame l (atPrefix l finish)) :
    SiteBoundary l site.back finish :=
  ⟨(post.back start ex rfl pipe).1, J, start.launch, post.heap, post.receipts.closed start.closed,
    post.budget, post.files, post.kernel, post.reentry, post.saved, post.shutdown,
    fun _ => post.tid, fun _ => post.auxv, post.extra⟩

variable {l : Launch} {img : Image KernelData} {G : Image.Instrs engineMachine img}
  {stop : KernelState → Prop} {dest : Cut} {ds : List Decision}
  {I : List Decision → State img → Prop} {Q : List (KernelState × Decision) → Thread KernelData → Prop}

/-- The native observation accumulator advances only when a pending syscall
    accepts a reply. Timer and scheduler decisions still extend the physical prefix. -/
def replyAfter (acc : List (KernelState × Decision)) (s : KernelState) (d : Decision) :=
  match d with
  | .reply _ => acc++ReplyHistory s d
  | _ => acc

/-- The reply list of this invocation, anchored at its own entry. Each
    constructor consumes one concrete decision, including an idle schedule. -/
inductive NativeReplies (l : Launch) (entry : List Decision) : List Decision → List (KernelState × Decision) → Prop where
  | start : NativeReplies l entry entry []
  | step {now acc} (prior : NativeReplies l entry now acc) (d : Decision) :
      NativeReplies l entry (now++[d]) (replyAfter acc (atPrefix l now) d)

theorem NativeReplies.prefix {entry now acc} (log : NativeReplies l entry now acc) : entry <+: now := by
  induction log with
  | start => exact ⟨[],by simp⟩
  | step _ d ih =>
    obtain ⟨p,rfl⟩ := ih
    exact ⟨p++[d],(List.append_assoc ..).symm⟩

private theorem NativeReplies.advance {entry ds p acc x d} (hist : NativeReplies l entry (ds++p) acc)
    (state : atPrefix l (ds++p)=x) : NativeReplies l entry (ds++(p++[d])) (replyAfter acc x d) := by
  simpa only [List.append_assoc,state] using hist.step d

private theorem observedReplies (rs : List (KernelState × Decision)) : callsObserved ReplyHistory rs=rs := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simpa only [callsObserved, List.flatMap_cons, ReplyHistory,
      List.singleton_append] using congrArg (List.cons r) ih

/-- Ordinary native progress, including the pending half of a syscall.
    The native end predicate and reply history stay anchored at entry. -/
inductive NativeCursor (l : Launch) (G : Image.Instrs engineMachine img)
    (Q : List (KernelState × Decision) → Thread KernelData → Prop)
    (acc : List (KernelState × Decision)) (x : State img) : Prop where
  | running {n u} (agree : Agrees G.lifting x) (run : Running x l.tid u)
      (alone : OnlyTask x.machine l.tid) (walk : CallSteps G.lifting l.tid ReplyHistory ExpiryKeeps Q n acc u) :
      NativeCursor l G Q acc x
  | pending {args fn f site cont stack ready regs mem n} (stable : ExpiryKeeps ready)
      (call : CallAt G.lifting l.tid args fn f site cont stack ready x regs mem)
      (replies : ∀ y regs m, CallAt G.lifting l.tid args fn f site cont stack ready y regs m →
        ReplyEvery G.knows l.tid y)
      (resume : ∀ y regs m a z u, CallAt G.lifting l.tid args fn f site cont stack ready y regs m →
        (linuxUserVM img G.knows).step y (.reply a)=.next z [] → Running z l.tid u →
        CallSteps G.lifting l.tid ReplyHistory ExpiryKeeps Q n (acc++ReplyHistory y.machine (.reply a)) u) :
      NativeCursor l G Q acc x

/-- Pending syscalls accept timer expiry through their native readiness
    predicate. A row needs local instruction replay only in the running case. -/
theorem NativeCursor.afterTrigger {acc x y f a} (cursor : NativeCursor l G Q acc x)
    (go : (linuxUserVM img G.knows).step x (.trigger f a)=.next y [])
    (running : ∀ {n u}, Agrees G.lifting x → Running x l.tid u → OnlyTask x.machine l.tid →
      CallSteps G.lifting l.tid ReplyHistory ExpiryKeeps Q n acc u → NativeCursor l G Q acc y) :
    NativeCursor l G Q acc y := by
  cases cursor with
  | running ag run only walk => exact running ag run only walk
  | pending stable call replies resume =>
    rcases call.agrees.trigger_every f a with reject|⟨_,_,_,time,found,target,armed,fired,_⟩
    · rw [reject] at go; cases go
    · rw [fired] at go
      cases go
      exact .pending stable (call.expired G stable time found target armed) replies resume

/-- The caller's trace invariant and its block-local expiry proof. Ordinary
    instructions, schedules, syscall issue, reply and RET are replayed here. -/
structure NativeHandoff (l : Launch) (G : Image.Instrs engineMachine img)
    (dest : Cut) (stop : KernelState → Prop) (ds : List Decision)
    (F : CallerFrame l G stop) (I : List Decision → State img → Prop)
    (Q : List (KernelState × Decision) → Thread KernelData → Prop) where
  held : ∀ {p x}, I p x → (Ladder.trace P l.initial (ds++p)).ending=.exhausted →
    atPrefix l (ds++p)=x.machine → F.holds x
  step : ∀ {p x y d}, I p x → (Ladder.trace P l.initial (ds++p)).ending=.exhausted →
    atPrefix l (ds++p)=x.machine → ¬stop x.machine →
    (linuxUserVM img G.knows).step x d=.next y [] → I (p++[d]) y
  interior : ∀ {p x}, I p x → atPrefix l (ds++p)=x.machine → ¬stop x.machine → SiteFacts l (ds++p)
  boundary : ∀ {p x}, I p x → (Ladder.trace P l.initial (ds++p)).ending=.exhausted →
    atPrefix l (ds++p)=x.machine → stop x.machine → SitesFrom l dest (ds++p)
  expiry : ∀ {p x y f a acc}, I p x → ¬stop x.machine → NativeCursor l G Q acc x →
    (linuxUserVM img G.knows).step x (.trigger f a)=.next y [] → NativeCursor l G Q acc y

private abbrev TraceMove (l : Launch) (G : Image.Instrs engineMachine img)
    (dest : Cut) (ds p : List Decision) (I : List Decision → State img → Prop)
    (Q : List (KernelState × Decision) → Thread KernelData → Prop) (acc : List (KernelState × Decision)) (x : State img) (d : Decision) : Prop :=
  Engine.step P x.machine d=.reject ∨ ∃ y, (linuxUserVM img G.knows).step x d=.next y [] ∧
    (I (p++[d]) y ∧ NativeCursor l G Q (replyAfter acc x.machine d) y ∨ SitesFrom l dest ((ds++p)++[d]))

variable {F : CallerFrame l G stop}
private theorem NativeHandoff.externalMove (h : NativeHandoff l G dest stop ds F I Q) {p x d acc}
    (inv : I p x) (ex : (Ladder.trace P l.initial (ds++p)).ending=.exhausted)
    (state : atPrefix l (ds++p)=x.machine) (before : ¬stop x.machine) (cursor : NativeCursor l G Q acc x) (ext : External d) :
    TraceMove l G dest ds p I Q acc x d := by
  rcases F.quiet (h.held inv ex state) ext with rejected|⟨f,a,y,rfl,go,_⟩
  · exact .inl rejected
  · exact .inr ⟨y,go,.inl ⟨h.step inv ex state before go,h.expiry inv before cursor go⟩⟩

private theorem NativeHandoff.scheduleMove (h : NativeHandoff l G dest stop ds F I Q) {p x acc}
    (inv : I p x) (ex : (Ladder.trace P l.initial (ds++p)).ending=.exhausted)
    (state : atPrefix l (ds++p)=x.machine) (before : ¬stop x.machine) (cursor : NativeCursor l G Q acc x)
    (go : (linuxUserVM img G.knows).step x (.schedule l.tid)=.next x []) :
    TraceMove l G dest ds p I Q acc x (.schedule l.tid) :=
  .inr ⟨x,go,.inl ⟨h.step inv ex state before go,cursor⟩⟩

/-- The caller handles the native end before the final hardware instruction.
    The RET specialization below passes the same end post to the exact successor. -/
private theorem NativeHandoff.move (h : NativeHandoff l G dest stop ds F I Q) {p x acc}
    (inv : I p x) (ex : (Ladder.trace P l.initial (ds++p)).ending=.exhausted)
    (state : atPrefix l (ds++p)=x.machine) (before : ¬stop x.machine) (cursor : NativeCursor l G Q acc x)
    (endAt : ∀ {u}, Agrees G.lifting x → Running x l.tid u → OnlyTask x.machine l.tid →
      Q acc u → ∀ d, NoOutsidePipeActions d → TraceMove l G dest ds p I Q acc x d) (d : Decision)
    (passive : NoOutsidePipeActions d) :
    TraceMove l G dest ds p I Q acc x d := by
  have external := h.externalMove (d:=d) inv ex state before cursor
  have sched := h.scheduleMove inv ex state before cursor
  cases cursor with
  | running ag run only walk =>
    cases walk with
    | stop done_ => exact endAt ag run only done_ d passive
    | step inst rest =>
      rcases ag.lone_running G run only inst d with rej|⟨rfl,go⟩|⟨i,y,rfl,go,hr,ha,ho,_⟩|
        ⟨_,_,rfl,_⟩|⟨_,rfl,_⟩|⟨_,_,rfl,_⟩|⟨_,rfl,_⟩
      · exact .inl (step_reject.mp rej)
      · exact sched go
      · exact .inr ⟨y,go,.inl ⟨h.step inv ex state before go,.running ha hr ho rest⟩⟩
      all_goals first | exact external trivial | exact passive.elim
    | @call n _ _ args m f fn site cont st pred keep inst syscall ready every tail =>
      rcases ag.lone_call G run only inst syscall d with rej|⟨rfl,go⟩|
        ⟨i,y,rfl,go,ha,ho,phase,regs,pending,number,live⟩|⟨_,_,rfl,_⟩|⟨_,rfl,_⟩|⟨_,_,rfl,_⟩|⟨_,rfl,_⟩
      · exact .inl (step_reject.mp rej)
      · exact sched go
      · obtain ⟨task,found,user⟩ := run.user
        have store := ((ag.tasks l.tid _ run.position).user found user).2.2.2.2.2
        have atCall : CallAt G.lifting l.tid args fn f site cont st pred y regs x.machine.external :=
          ⟨ha,pending,number,live,ho,store ▸ ready,phase⟩
        exact .inr ⟨y,go,.inl ⟨h.step inv ex state before go,.pending keep atCall every tail⟩⟩
      all_goals first | exact external trivial | exact passive.elim
  | pending stable call replies resume =>
    rcases call.pending.any call.agrees d with rej|⟨rfl,go⟩|⟨a,rfl⟩|⟨_,_,rfl,_⟩|⟨_,rfl,_⟩|⟨_,_,rfl,_⟩|⟨_,rfl,_⟩
    · exact .inl (step_reject.mp rej)
    · exact sched go
    · rcases (replies _ _ _ call).every a with rej|⟨z,u,go,run,only,_⟩
      · exact .inl (step_reject.mp rej)
      exact .inr ⟨z,go,.inl ⟨h.step inv ex state before go,.running (call.agrees.of_step G.runRule go)
        run only (resume _ _ _ a z u call go run)⟩⟩
    all_goals first | exact external trivial | exact passive.elim

private theorem NativeHandoff.follow (h : NativeHandoff l G dest stop ds F I Q)
    {entry : List Decision}
    (finish : ∀ {p x acc u}, NativeReplies l entry (ds++p) acc → I p x → (Ladder.trace P l.initial (ds++p)).ending=.exhausted →
      atPrefix l (ds++p)=x.machine → ¬stop x.machine → NativeCursor l G Q acc x →
      Agrees G.lifting x → Running x l.tid u → OnlyTask x.machine l.tid → Q acc u →
      SitesFrom l dest (ds++p) ∨ ∀ d, NoOutsidePipeActions d → TraceMove l G dest ds p I Q acc x d)
    {p x acc} (log : NativeReplies l entry (ds++p) acc) (held : I p x) (ex : (Ladder.trace P l.initial (ds++p)).ending=.exhausted)
    (state : atPrefix l (ds++p)=x.machine) (cursor : NativeCursor l G Q acc x) :
    SitesFrom l dest (ds++p) := by
  intro tail
  induction tail generalizing p x acc with
  | nil =>
    intro _
    by_cases done_ : stop x.machine
    · exact h.boundary held ex state done_ [] (by simpa only [List.append_nil] using ex)
    · exact .inl (by simpa only [List.append_nil] using h.interior held state done_)
  | cons d tail ih =>
    intro exhausted
    by_cases done_ : stop x.machine
    · exact h.boundary held ex state done_ (d::tail) exhausted
    by_cases covered : SitesFrom l dest (ds++p)
    · exact covered (d::tail) exhausted
    have step := h.move held ex state done_ cursor
      (fun ag run only end_ => (finish log held ex state done_ cursor ag run only end_).resolve_left covered) d
      (passive_of_exhausted P l.initial _ exhausted d (by simp))
    rcases step with rejected|⟨y,go,more⟩
    · obtain ⟨_,_,accepted,_⟩ := prefixSuccessor exhausted
      rw [state,rejected] at accepted; cases accepted
    have path := rowPrefixNext ex (state.symm ▸ (step_next go).1)
    have after_ : (Ladder.trace P l.initial (((ds++p)++[d])++tail)).ending=.exhausted := by
      simpa only [List.append_assoc,List.singleton_append] using exhausted
    have rest : SiteFacts l (((ds++p)++[d])++tail) ∨
        ∃ front rest, tail=front++rest ∧ SiteBoundary l dest (((ds++p)++[d])++front) := by
      rcases more with ⟨next,resume⟩|covered
      · simpa only [List.append_assoc] using ih (log.advance state) next (by simpa only [List.append_assoc] using path.1)
          (by simpa only [List.append_assoc] using path.2) resume
          (by simpa only [List.append_assoc] using after_)
      · exact covered tail after_
    rcases rest with facts|⟨front,rest,rfl,boundary⟩
    · exact .inl (by simpa only [List.append_assoc,List.singleton_append] using facts)
    · exact .inr ⟨d::front,rest,rfl,by simpa only [List.append_assoc,List.singleton_append] using boundary⟩

/-- The owner composes the rest of its row inside this physical RET callback.
    Both projections use its native post, and both identify the resulting
    store at the actual successor of decision p ++ [.run i]. -/
def IndexedReturn (l : Launch) (G : Image.Instrs engineMachine img)
    (dest : Cut) (stop : KernelState → Prop) (ds entry : List Decision)
    (I : List Decision → State img → Prop) {mayFault : Bool} (S : CallsSpec mayFault)
    (c : S.Ctx) (stack : List (Frame KernelData)) (suffix : Nat) : Prop :=
  ∀ p z u out rs, I p z → (Ladder.trace P l.initial (ds++p)).ending=.exhausted →
    atPrefix l (ds++p)=z.machine → Agrees G.lifting z → Running z l.tid u → OnlyTask z.machine l.tid →
    ReturnThread img stack out u → S.post c out rs → NativeReplies l entry (ds++p) rs →
    ∃ v, Thread.ret img stack out=.next v ∧ ∀ i y, ¬stop z.machine →
      (linuxUserVM img G.knows).step z (.run i)=.next y [] → I (p++[.run i]) y →
      Agrees G.lifting y → Running y l.tid v → OnlyTask y.machine l.tid →
      (Ladder.trace P l.initial ((ds++p)++[.run i])).ending=.exhausted →
      atPrefix l ((ds++p)++[.run i])=y.machine → out.store=(atPrefix l ((ds++p)++[.run i])).external →
      IndexedToCut l dest stop ((ds++p)++[.run i]) y.machine suffix

abbrev IndexedResume (l : Launch) (G : Image.Instrs engineMachine img)
    (dest : Cut) (stop : KernelState → Prop) (ds entry : List Decision)
    (I : List Decision → State img → Prop) (S : CallsSpec false)
    (c : S.Ctx) (stack : List (Frame KernelData)) (suffix : Nat) : Prop :=
  IndexedReturn l G dest stop ds entry I S c stack suffix

variable {S : CallsSpec false} {c : S.Ctx} {stack : List (Frame KernelData)} {suffix : Nat}

abbrev NativeEnd (l : Launch) (G : Image.Instrs engineMachine img)
    (S : CallsSpec false) (c : S.Ctx) (stack : List (Frame KernelData)) : List (KernelState × Decision) → Thread KernelData → Prop :=
  CallsEnd (K:=G.knows) img S c stack l.tid ReplyHistory []

private theorem retStore {stack out v y tid} (pop : Thread.ret img stack out=.next v)
    (ag : Agrees G.lifting y) (run : Running y tid v) : out.store=y.machine.external := by
  obtain ⟨task,found,user⟩ := run.user
  exact (LinuxUserProofs.VM.ret_store pop).symm.trans ((ag.tasks tid _ run.position).user found user).2.2.2.2.2

/-- Replay every finite exhausted suffix through this allocator. An accepted
    trigger retains the native cursor by the caller's local expiry proof. A
    schedule extends p even though the machine is unchanged. -/
private theorem NativeHandoff.sitesAtEnd {mayFault : Bool} {R : CallsSpec mayFault} {ctx : R.Ctx} {entry : List Decision} (h : NativeHandoff l G dest stop ds F I Q)
    (endsAt : ∀ {q z acc u}, NativeReplies l entry (ds++q) acc → I q z →
      (Ladder.trace P l.initial (ds++q)).ending=.exhausted → atPrefix l (ds++q)=z.machine →
      Agrees G.lifting z → Running z l.tid u → OnlyTask z.machine l.tid → Q acc u →
      (∃ out, ReturnThread img stack out u ∧ R.post ctx out acc) ∨
        IndexedToCut l dest stop (ds++q) z.machine suffix)
    (resume : IndexedReturn l G dest stop ds entry I R ctx stack suffix)
    {p x acc} (log : NativeReplies l entry (ds++p) acc) (held : I p x) (ex : (Ladder.trace P l.initial (ds++p)).ending=.exhausted)
    (state : atPrefix l (ds++p)=x.machine) (cursor : NativeCursor l G Q acc x) :
    SitesFrom l dest (ds++p) := by
  apply h.follow (p:=p) (x:=x) (acc:=acc) _ log held ex state cursor
  intro p z acc u log inv live at_ before cursor agree running only ends
  rcases endsAt log inv live at_ agree running only ends with ⟨out,ret,post⟩ | complete
  · right
    intro d passive
    obtain ⟨v,pop,cont⟩ := resume p z u out acc inv live at_ agree running only ret post log
    rcases agree.lone_running G running only (ret.step.trans pop) d with rejected|⟨rfl,sched⟩|
      ⟨i,y,rfl,go,run,ag,alone,_⟩|⟨_,_,rfl,_⟩|⟨_,rfl,_⟩|⟨_,_,rfl,_⟩|⟨_,rfl,_⟩
    · exact .inl (step_reject.mp rejected)
    · exact h.scheduleMove inv live at_ before cursor sched
    · have next := rowPrefixNext live (at_.symm ▸ (step_next go).1)
      have store := retStore (G:=G) pop ag run
      exact .inr ⟨y,go,.inr (cont i y before go (h.step inv live at_ before go) ag run alone next.1 next.2
        (store.trans (congrArg (fun s : KernelState => s.external) next.2).symm)).sites⟩
    all_goals first | exact h.externalMove inv live at_ before cursor trivial | exact passive.elim
  · exact .inl complete.sites

theorem NativeHandoff.sites {entry : List Decision} (h : NativeHandoff l G dest stop ds F I (NativeEnd l G S c stack))
    (returns : ∀ u rs, ¬S.exit c l.tid u rs)
    (resume : IndexedResume l G dest stop ds entry I S c stack suffix)
    {p x acc} (log : NativeReplies l entry (ds++p) acc) (held : I p x) (ex : (Ladder.trace P l.initial (ds++p)).ending=.exhausted)
    (state : atPrefix l (ds++p)=x.machine) (cursor : NativeCursor l G (NativeEnd l G S c stack) acc x) :
    SitesFrom l dest (ds++p) := by
  apply h.sitesAtEnd _ resume log held ex state cursor
  intro p z acc u log inv live at_ agree running only ends
  rcases ends.returnOrStop with ⟨out,rs,ret,post,observed⟩|⟨_,rs,halt,_⟩
  · have same : acc=rs := by simpa only [List.nil_append,observedReplies] using observed
    exact .inl ⟨out,ret,same ▸ post⟩
  · exact (returns u rs halt).elim

/-- Replaying an instruction gives the continuation the actual run decision.
    A schedule is an allowed stutter in the machine game. -/
private theorem instructionAt (F : CallerFrame l G stop) {x b u v}
    (held : F.holds x) (ag : Agrees G.lifting x) (run : Running x l.tid u) (only : OnlyTask x.machine l.tid)
    (inst : u.step img=.next v) (room : F.expiryBudget≤b)
    (cont : ∀ i y, ¬stop x.machine → (linuxUserVM img G.knows).step x (.run i)=.next y [] →
      Agrees G.lifting y → Running y l.tid v → OnlyTask y.machine l.tid → ToCut l stop y.machine b) :
    ToCut l stop x.machine (b+1) := by
  by_cases before : stop x.machine
  · exact .finish before
  obtain ⟨_,enabled,_⟩ := G.run_step inst ag run {}
  apply ToCut.turn (F.safe held) (advanceOfProductive (step_next enabled).1 rfl)
    (facts := StateFacts.of_running ag run)
  intro d passive
  rcases ag.lone_running G run only inst d with rej|⟨rfl,sched⟩|⟨i,y,rfl,go,hr,ha,ho,_⟩|
    ⟨_,_,rfl,_⟩|⟨_,rfl,_⟩|⟨_,_,rfl,_⟩|⟨_,rfl,_⟩
  · exact .inl (.inl (step_reject.mp rej))
  · exact .inl (.inr ⟨_,rfl,(step_next sched).1⟩)
  · exact .inr ⟨_,(step_next go).1,F.observe held before go,cont i y before go ha hr ho⟩
  all_goals first | exact F.environment held trivial room | exact passive.elim

private theorem replyAt (F : CallerFrame l G stop) {x b f site cont stack regs}
    (held : F.holds x) (ag : Agrees G.lifting x) (pending : PendingCall x l.tid f site cont stack regs)
    (replies : ReplyEvery G.knows l.tid x) (room : F.expiryBudget≤b)
    (rest : ∀ a y u, ¬stop x.machine → (linuxUserVM img G.knows).step x (.reply a)=.next y [] →
      Agrees G.lifting y → Running y l.tid u → OnlyTask y.machine l.tid → ToCut l stop y.machine b) :
    ToCut l stop x.machine (b+1) := by
  by_cases before : stop x.machine
  · exact .finish before
  obtain ⟨_,_,enabled⟩ := replies.some
  apply ToCut.turn (F.safe held) (F.replyAdvance held before enabled)
    (facts := F.pendingFacts held before pending)
  intro d passive
  rcases pending.any ag d with rej|⟨rfl,sched⟩|⟨a,rfl⟩|⟨_,_,rfl,_⟩|⟨_,rfl,_⟩|⟨_,_,rfl,_⟩|⟨_,rfl,_⟩
  · exact .inl (.inl (step_reject.mp rej))
  · exact .inl (.inr ⟨_,rfl,(step_next sched).1⟩)
  · rcases replies.every a with rej|⟨y,u,go,run,only,_⟩
    · exact .inl (.inl (step_reject.mp rej))
    exact .inr ⟨_,(step_next go).1,F.observe held before go,rest a y u before go (ag.of_step G.runRule go) run only⟩
  all_goals first | exact F.environment held trivial room | exact passive.elim

/-- Each productive branch forwards its own prefix. It never recovers an
    invocation prefix from an existential invariant at the same machine state. -/
private theorem NativeHandoff.game (h : NativeHandoff l G dest stop ds F I Q)
    {entry : List Decision} {n acc u b}
    (walk : CallSteps G.lifting l.tid ReplyHistory ExpiryKeeps Q n acc u)
    (room : F.expiryBudget≤b)
    (finish : ∀ {p x acc u}, NativeReplies l entry (ds++p) acc → I p x →
      (Ladder.trace P l.initial (ds++p)).ending=.exhausted → atPrefix l (ds++p)=x.machine →
      Agrees G.lifting x → Running x l.tid u → OnlyTask x.machine l.tid → Q acc u → ToCut l stop x.machine b)
    {p x} (log : NativeReplies l entry (ds++p) acc) (inv : I p x)
    (ex : (Ladder.trace P l.initial (ds++p)).ending=.exhausted) (state : atPrefix l (ds++p)=x.machine)
    (agree : Agrees G.lifting x) (run : Running x l.tid u) (only : OnlyTask x.machine l.tid) :
    ToCut l stop x.machine (b+n) := by
  induction walk generalizing p x with
  | stop end_ => exact (finish log inv ex state agree run only end_).weaken (by omega)
  | step inst _ ih =>
    apply instructionAt F (h.held inv ex state) agree run only inst (Nat.le_trans room (Nat.le_add_right _ _))
    intro i y before go ag running alone
    have edge := rowPrefixNext ex (state.symm ▸ (step_next go).1)
    exact ih (log.advance (d:=.run i) state) (h.step inv ex state before go)
      (by simpa only [List.append_assoc] using edge.1) (by simpa only [List.append_assoc] using edge.2)
      ag running alone
  | @call n acc th args m f fn site cont st pred keep inst syscall ready reply _ ih =>
    by_cases before : stop x.machine
    · exact .finish before
    have held := h.held inv ex state
    obtain ⟨_,enabled,_⟩ := agree.run_call G run inst syscall {}
    apply ToCut.turn (F.safe held) (advanceOfProductive (step_next enabled).1 rfl)
      (facts := StateFacts.of_running agree run)
    intro d passive
    rcases agree.lone_call G run only inst syscall d with rej|⟨rfl,sched⟩|
      ⟨i,y,rfl,go,ag,alone,phase,regs,pending,number,values⟩|⟨_,_,rfl,_⟩|⟨_,rfl,_⟩|⟨_,_,rfl,_⟩|⟨_,rfl,_⟩
    · exact .inl (.inl (step_reject.mp rej))
    · exact .inl (.inr ⟨_,rfl,(step_next sched).1⟩)
    · obtain ⟨task,found,user⟩ := run.user
      have store := ((agree.tasks l.tid _ run.position).user found user).2.2.2.2.2
      have issued : CallAt G.lifting l.tid args fn f site cont st pred y regs x.machine.external :=
        ⟨ag,pending,number,values,alone,store ▸ ready,phase⟩
      have edge := rowPrefixNext ex (state.symm ▸ (step_next go).1)
      have ex' : (Ladder.trace P l.initial (ds++(p++[.run i]))).ending=.exhausted := by
        simpa only [List.append_assoc] using edge.1
      have at' : atPrefix l (ds++(p++[.run i]))=y.machine := by simpa only [List.append_assoc] using edge.2
      have next := h.step inv ex state before go
      refine .inr ⟨_,(step_next go).1,F.observe held before go,?_⟩
      apply replyAt F (h.held next ex' at') ag pending (reply _ _ _ issued) (Nat.le_trans room (Nat.le_add_right _ _))
      intro a z u before' replied ag' active single
      have last := rowPrefixNext ex' (at'.symm ▸ (step_next replied).1)
      exact ih _ _ _ a z u issued replied active ((log.advance (d:=.run i) state).advance (d:=.reply a) at')
        (h.step next ex' at' before' replied) (by simpa only [List.append_assoc] using last.1)
        (by simpa only [List.append_assoc] using last.2) ag' active single
    all_goals first | exact F.environment held trivial (Nat.le_trans room (Nat.le_add_right _ _)) | exact passive.elim

/-- At a native RET execute the caller's indexed continuation. Any other
    certified endpoint supplies its own game and site coverage at that prefix. -/
theorem NativeHandoff.returnOrFinish {mayFault : Bool} {R : CallsSpec mayFault} {ctx : R.Ctx}
    (h : NativeHandoff l G dest stop ds F I Q)
    {p x t n} (body : CallsSegment G.lifting l.tid ReplyHistory Q n [] t)
    (live : (Ladder.trace P l.initial (ds++p)).ending=.exhausted) (state : atPrefix l (ds++p)=x.machine)
    (inv : I p x) (agree : Agrees G.lifting x) (running : Running x l.tid t) (alone : OnlyTask x.machine l.tid)
    (room : F.expiryBudget≤suffix)
    (endsAt : ∀ {q z acc u}, NativeReplies l (ds++p) (ds++q) acc → I q z →
      (Ladder.trace P l.initial (ds++q)).ending=.exhausted → atPrefix l (ds++q)=z.machine →
      Agrees G.lifting z → Running z l.tid u → OnlyTask z.machine l.tid → Q acc u →
      (∃ out, ReturnThread img stack out u ∧ R.post ctx out acc) ∨
        IndexedToCut l dest stop (ds++q) z.machine suffix)
    (resume : IndexedReturn l G dest stop ds (ds++p) I R ctx stack suffix) :
    IndexedToCut l dest stop (ds++p) x.machine (suffix+1+n) := by
  obtain ⟨_,progress,_,start⟩ := body
  have walk := progress.callSteps n [] t start
  constructor
  · apply h.game walk (Nat.le_trans room (Nat.le_succ _)) _ .start inv live state agree running alone
    intro q z acc u log local_ ex at_ ag run only ends
    rcases endsAt log local_ ex at_ ag run only ends with ⟨out,ret,post⟩|complete
    · obtain ⟨v,pop,cont⟩ := resume q z u out acc local_ ex at_ ag run only ret post log
      apply instructionAt F (h.held local_ ex at_) ag run only (ret.step.trans pop) room
      intro i y before go ag' run' only'
      have next := rowPrefixNext ex (at_.symm ▸ (step_next go).1)
      exact (cont i y before go (h.step local_ ex at_ before go) ag' run' only' next.1 next.2
        ((retStore (G:=G) pop ag' run').trans (congrArg (fun s : KernelState => s.external) next.2).symm)).game
    · exact complete.game.weaken (Nat.le_succ _)
  · exact h.sitesAtEnd endsAt resume .start inv live state (.running agree running alone walk)

/-- A nested allocator starts at the supplied prefix. The machine game
    tracks its productive branches. The site proof also records reschedules
    and accepted expiries. Each RET callback gets its own physical prefix
    and the native reply list from that invocation. -/
theorem allocatorToCutAndSites
    (h : NativeHandoff l G dest stop ds F I (NativeEnd l G S c stack))
    {p x t n} (body : CallsSegment G.lifting l.tid ReplyHistory (NativeEnd l G S c stack) n [] t)
    (live : (Ladder.trace P l.initial (ds++p)).ending=.exhausted) (state : atPrefix l (ds++p)=x.machine)
    (inv : I p x) (agree : Agrees G.lifting x) (running : Running x l.tid t) (alone : OnlyTask x.machine l.tid)
    (room : F.expiryBudget≤suffix) (returns : ∀ u rs, ¬S.exit c l.tid u rs)
    (resume : IndexedResume l G dest stop ds (ds++p) I S c stack suffix) :
    IndexedToCut l dest stop (ds++p) x.machine (suffix+1+n) := by
  apply h.returnOrFinish body live state inv agree running alone room _ resume
  intro q z acc u log kept ex at_ ag run only end_
  rcases end_.returnOrStop with ⟨out,rs,ret,post,observed⟩|⟨_,rs,halt,_⟩
  · have same : acc=rs := by simpa only [List.nil_append,observedReplies] using observed
    exact .inl ⟨out,ret,same ▸ post⟩
  · exact (returns u rs halt).elim

/-- From this same physical row return, finish the machine game and hand off
    the heap and site facts at exactly the decision prefix that produced it. -/
theorem RowReturn.finishAt {l site ds finish entry s H J b}
    (post : RowReturn l site entry ds finish J) (start : CutState l site.entry ds H)
    (ex : (Ladder.trace P l.initial finish).ending=.exhausted) (state : atPrefix l finish=s)
    (pipe : PipeFrame l s) : IndexedToCut l site.back (RowStop l site entry) finish s b :=
  .finish (post.back start ex state pipe) (post.boundary start ex (state ▸ pipe))

/-- Construct the indexed handoff from the same RowWalk that owns the
    resources, releases and pipe transfer. The only additional transitions
    the owner supplies are local replays after accepted timer expiry. -/
theorem RowWalk.handoff {site entry} (w : RowWalk l site entry G I) (ds : List Decision) (device : PipeDevice l)
    (interior : ∀ {p x}, I p x → atPrefix l (ds++p)=x.machine →
      ¬RowStop l site entry x.machine → SiteFacts l (ds++p))
    (boundary : ∀ {p x}, I p x → (Ladder.trace P l.initial (ds++p)).ending=.exhausted →
      atPrefix l (ds++p)=x.machine → RowStop l site entry x.machine → SitesFrom l dest (ds++p))
    (expiry : ∀ {p x y f a acc}, I p x → ¬RowStop l site entry x.machine → NativeCursor l G Q acc x →
      (linuxUserVM img G.knows).step x (.trigger f a)=.next y [] → NativeCursor l G Q acc y) :
    NativeHandoff l G dest (RowStop l site entry) ds (rowFrame ds device w) I Q where
  held := fun {p _} inv ex state => ⟨p,ex,state,inv⟩
  step := fun {p _ _ _} inv ex state before go =>
    w.step inv before go (((rowFrame ds device w).pipes ⟨p,ex,state,inv⟩ before).effects (step_next go).1)
  interior := interior
  boundary := boundary
  expiry := expiry

/-- Row-frame specialization, starting at any nested allocator entry. -/
theorem allocatorThenAndSites {site entry} (device : PipeDevice l) (w : RowWalk l site entry G I)
    (h : NativeHandoff l G dest (RowStop l site entry) ds (rowFrame ds device w) I (NativeEnd l G S c stack))
    {p x t n} (body : CallsSegment G.lifting l.tid ReplyHistory (NativeEnd l G S c stack) n [] t)
    (live : (Ladder.trace P l.initial (ds++p)).ending=.exhausted) (state : atPrefix l (ds++p)=x.machine)
    (inv : I p x) (agree : Agrees G.lifting x) (running : Running x l.tid t) (alone : OnlyTask x.machine l.tid)
    (room : w.budget≤suffix) (returns : ∀ u rs, ¬S.exit c l.tid u rs)
    (resume : IndexedResume l G dest (RowStop l site entry) ds (ds++p) I S c stack suffix) :
    IndexedToCut l dest (RowStop l site entry) (ds++p) x.machine (suffix+1+n) :=
  allocatorToCutAndSites h body live state inv agree running alone room returns resume

end ProvableZdr.Llama2c.Composition.CallLegs
