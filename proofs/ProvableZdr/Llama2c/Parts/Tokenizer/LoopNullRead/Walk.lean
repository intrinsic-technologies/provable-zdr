import ProvableZdr.Llama2c.Parts.Tokenizer.LoopNullRead.ReplyNull
import ProvableZdr.Llama2c.Parts.Tokenizer.LoopNullRead.NoDead
import ProvableZdr.Mallocng.ScratchDepth.Interior.GenericPhysicalStep
import ProvableZdr.Mallocng.ScratchDepth.Interior.FirstReturn

/-! The physical walk of one `NullRead.spec` call over `freadClosure`.

The contract runs with an empty caller stack (`[]`), so its first RET is its
endpoint. The physical thread is that thread over the caller's frames
(`under t outer`). The walk holds the native depth certificate (`Active`,
`GenericSuspended`), the remaining contract steps (`CallSteps`, whose count is
the rank) and, before any reply, the native path from the entry thread. A
reply lands at the continuation block (`reply_lands`), so no signal-handler
landing has to be excluded through the contract's endpoints. -/

namespace ProvableZdr.Llama2c.Parts.Tokenizer.LoopNullRead

open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM
open ProvableZdr.Llama2c.Img ProvableZdr.Llama2c.Musl.Stdio.Interior ProvableZdr.Llama2c.BuildTokenizer ProvableZdr.Llama2c.BuildTokenizer.Machine
open ProvableZdr.Llama2c.Composition ProvableZdr.Llama2c.Composition.CallLegs ProvableZdr.Mallocng.ScratchDepth.Interior

set_option maxRecDepth 8192

noncomputable abbrev FL := layout freadClosure

/-- The endpoints of the empty-stack contract run. -/
abbrev NEnd (tid : Tid) (c : Call) :=
  CallsEnd (K := instrs.knows) image NullRead.spec c [] tid ReplyHistory []

/-- The remaining steps of the empty-stack contract run. -/
abbrev NTail (tid : Tid) (c : Call) (n : Nat) (acc : List (KernelState × Decision))
    (t : Thread KernelData) :=
  CallSteps instrs.lifting tid ReplyHistory ExpiryKeeps (NEnd tid c) n acc t

/-- One reached state of the call, indexed by its rank and reply log. -/
inductive NState (tid : Tid) (c : Call) (outer : List (Frame KernelData)) (sp : BitVec 64)
    (t₀ : Thread KernelData) : Nat → List (KernelState × Decision) → State image → Prop where
  | user {x src t n acc} (ag : Agrees instrs.lifting x) (run : Running x tid (under t outer))
      (only : OnlyTask x.machine tid) (facts : CallFacts x.machine.external)
      (shift : Shifted src t) (tail : NTail tid c n acc src)
      (active : Active FL sp outer (under t outer) x.machine)
      (callers : Callers FL.member outer (under t outer).stack)
      (path : acc = [] → ∃ j, StepsN image j t₀ src) :
      NState tid c outer sp t₀ (n + 1) acc x
  | pending {x n acc args F f site cont stack P regs k₀}
      (facts : CallFacts x.machine.external) (keeps : ExpiryKeeps P)
      (call : CallAt instrs.lifting tid args F f site cont (stack ++ outer) P x regs k₀)
      (every : ∀ z v m, CallAt instrs.lifting tid args F f site cont stack P z v m →
        ReplyEvery instrs.knows tid z)
      (tail : ∀ z v m a y t, CallAt instrs.lifting tid args F f site cont stack P z v m →
        (linuxUserVM image instrs.knows).step z (.reply a) = .next y [] → Running y tid t →
        NTail tid c n (acc ++ ReplyHistory z.machine (.reply a)) t)
      (held : GenericSuspended FL sp outer f site cont (stack ++ outer) x.machine)
      (callers : Callers FL.member outer (stack ++ outer))
      (pc : x.machine.RIP = Machine.syscallEntry) :
      NState tid c outer sp t₀ (n + 2) acc x

section
variable {tid : Tid} {c : Call} {outer : List (Frame KernelData)} {sp : BitVec 64} {t₀ : Thread KernelData}

theorem NState.positive {n acc x} (h : NState tid c outer sp t₀ n acc x) : 0 < n := by
  cases h <;> omega

theorem NState.agrees {n acc x} (h : NState tid c outer sp t₀ n acc x) : Agrees instrs.lifting x := by
  cases h with
  | user ag => exact ag
  | pending _ _ call => exact call.agrees

theorem NState.only {n acc x} (h : NState tid c outer sp t₀ n acc x) : OnlyTask x.machine tid := by
  cases h with
  | user _ _ only => exact only
  | pending _ _ call => exact call.alone

theorem NState.facts {n acc x} (h : NState tid c outer sp t₀ n acc x) : CallFacts x.machine.external := by
  cases h with
  | user _ _ _ facts => exact facts
  | pending facts => exact facts

theorem NState.bound {n acc x} (h : NState tid c outer sp t₀ n acc x) :
    (rsp x.machine).toNat ≤ sp.toNat := by
  cases h with
  | user _ _ _ _ _ _ active => exact active.le
  | pending _ _ _ _ _ held => exact held.le

/-- The running thread of a walk state is at a closure member, and the
    pending state's machine is at the kernel entry. -/
theorem NState.location {n acc x} (h : NState tid c outer sp t₀ n acc x) :
    (∃ t, Running x tid t ∧ FL.member t.fn ∧ FL.reach t.fn t.label ∧ Callers FL.member outer t.stack) ∨
    ((∀ t, ¬ Running x tid t) ∧ x.machine.RIP = Machine.syscallEntry ∧
      ∃ f site cont stack regs, PendingCall x tid f site cont stack regs ∧ FL.member f) := by
  cases h with
  | user _ run _ _ _ _ active callers => exact .inl ⟨_, run, active.member, active.reach, callers⟩
  | pending _ _ call _ _ held _ pc =>
    refine .inr ⟨fun t run => ?_, pc, _, _, _, _, _, call.pending, held.member⟩
    cases call.pending.position.symm.trans run.position

/-! ### Timer expiry -/

theorem NState.trigger {n acc x y file answers} (h : NState tid c outer sp t₀ n acc x)
    (go : (linuxUserVM image instrs.knows).step x (.trigger file answers) = .next y []) :
    NState tid c outer sp t₀ n acc y := by
  cases h with
  | @user _ src t _ _ ag run only facts shift tail active callers path =>
    rcases ag.trigger_every file answers with reject | ⟨opened, st, dl, tm, found, target, armed, next, _⟩
    · rw [reject] at go; contradiction
    rw [next] at go; cases go
    have store : t.cursor.store = x.machine.external := (running_relation ag run).store
    have run' := run.expired file st dl tm
    rw [← store] at run'
    exact .user (t := t.withStore (expiredKernel t.cursor.store file st dl tm)) (ag.expired file st dl tm)
      run' (onlyTask_expiredKernel only file st dl tm) (facts.expiry ..)
      (shift.afterTimer tm (store.symm ▸ found) target armed) tail
      (store ▸ active.expiry file st dl tm) callers path
  | pending facts keeps call every tail held callers pc =>
    rcases call.agrees.trigger_every file answers with reject | ⟨opened, st, dl, tm, found, target, armed, next, _⟩
    · rw [reject] at go; contradiction
    rw [next] at go; cases go
    exact .pending (facts.expiry ..) keeps (call.expired instrs keeps tm found target armed)
      every tail (held.withRsp rfl) callers pc

end

/-! ### A user step -/

private theorem issuedPC {x y : State image} {tid t args k f F site cont stack input}
    (ag : Agrees instrs.lifting x) (run : Running x tid t)
    (inst : t.step image = .kernel args k (.block f site cont stack)) (siteOk : SysCall image f F site cont)
    (go : (linuxUserVM image instrs.knows).step x (.run input) = .next y []) :
    y.machine.RIP = Machine.syscallEntry := by
  obtain ⟨task, found, user⟩ := run.user
  obtain ⟨_, eqn⟩ | ⟨_, eqn, _⟩ := Thread.step_kernel inst <;> cases eqn
  obtain ⟨body, block, calls⟩ := siteOk.block.callsSys
  have hat := (running_relation ag run).boundary
  have codeAt := hat.kernel_sys_code inst (hat.callsSys_body siteOk.func block calls)
  have store := (running_relation ag run).store
  have actual := (ag.run_syscall run.current run.position found user
    (by simpa only [Thread.withStore_eq_self store] using inst) codeAt input).1
  change step image instrs.knows x (.run input) = .next y [] at go
  rw [go] at actual; cases actual
  exact (ag.machine ⟨_, _, run.position⟩).2.2.lstar

/-- The physical thread over the caller's frames is not at the caller's RET
    while the empty-stack run still makes an instruction step. -/
theorem not_ret_of_next {t v : Thread KernelData} {outer} (next : t.step image = .next v) :
    ∀ o, ¬ ReturnThread image outer o (under t outer) := by
  rintro o ⟨F, found, last, frames, done_⟩
  have zero : t.stack = [] := by
    have num := congrArg List.length frames
    simp only [under, Thread.withStack_stack, List.length_append] at num
    exact List.length_eq_zero_iff.mp (by omega)
  have bare : ReturnThread image [] o t := ⟨F, found, last, zero, done_⟩
  rw [bare.step] at next
  contradiction

/-- An accepted instruction from a user state whose remaining run is not at
    its endpoint. -/
theorem NState.userRun {tid c outer sp t₀ x y src t n acc input}
    (ag : Agrees instrs.lifting x) (run : Running x tid (under t outer))
    (only : OnlyTask x.machine tid) (facts : CallFacts x.machine.external)
    (shift : Shifted src t) (tail : NTail tid c n acc src)
    (active : Active FL sp outer (under t outer) x.machine)
    (callers : Callers FL.member outer (under t outer).stack)
    (path : acc = [] → ∃ j, StepsN image j t₀ src)
    (notEnd : ¬ NEnd tid c acc src)
    (go : (linuxUserVM image instrs.knows).step x (.run input) = .next y []) :
    ∃ k, k < n + 1 ∧ NState tid c outer sp t₀ k acc y ∧
      armedCount y.machine.external ≤ armedCount x.machine.external := by
  have rel := running_relation ag run
  have locFull := cursor_local_for rel.boundary active.member active.reach
  have loc : ExpiryLocal code src.cursor.body := by obtain ⟨_, _, rfl⟩ := shift; exact locFull
  cases tail with
  | stop e => exact (notEnd e).elim
  | @step m _ _ src' native more =>
    obtain ⟨v, next, shift'⟩ := shift.next loc native
    have nextFull := Thread.step_append_next next outer
    rcases ag.lone_running instrs run only nextFull (.run input) with reject | ⟨bad, _⟩ |
      ⟨_, z, eqn, step, run', ag', solo', same⟩ | ⟨_, _, bad, _⟩ | ⟨_, bad, _⟩ | ⟨_, _, bad, _⟩ | ⟨_, bad, _⟩
    · rw [go] at reject; contradiction
    · contradiction
    · cases eqn; rw [go] at step; cases step
      have after := (running_relation ag' run').boundary
      obtain ⟨active', callers'⟩ := nativeNextWithFp (freadPermits after) rfl active callers
        (EpilogueFpAt.vacuous freadClosure_noEp) rel after (not_ret_of_next next) nextFull
        (step_next go).1
      refine ⟨m + 1, by omega, .user ag' run' solo' (facts.next ag run ag' run' nextFull) shift' more
        active' callers' (fun empty => ?_), ?_⟩
      · obtain ⟨j, p⟩ := path empty
        exact ⟨j + 1, p.trans (.succ native (.zero _))⟩
      · simp only [armedCount, armedTimers, same.openFiles, Nat.le_refl]
    all_goals cases bad

  | @call m _ _ args k f F site cont stack P keep inst siteOk ready every more =>
    have both := shift.under outer
    have physical := both.syscall (both.boundary rel.boundary) (step_append_kernel inst outer) siteOk
    have pc := issuedPC ag run physical siteOk go
    obtain ⟨z, next, ag', phase, regs, pending, num, kept⟩ := ag.run_call instrs run physical siteOk input
    rw [go] at next; cases next
    have held := suspend_call_generic active rel.boundary (freadPermits rel.boundary active.member)
      physical siteOk pending kept
    have call : CallAt instrs.lifting tid args F f site cont (stack ++ outer) P y regs x.machine.external :=
      ⟨ag', pending, num, kept, phase.onlyTask only, rel.store ▸ shift.ready keep ready, phase⟩
    have tStack : t.stack = src.stack := by obtain ⟨_, _, rfl⟩ := shift; rfl
    have stackT : stack = t.stack := by
      rw [tStack]
      rcases Thread.step_kernel inst with ⟨_, eqn⟩ | ⟨_, eqn, _⟩ <;> cases eqn
      rfl
    have stackEq : stack ++ outer = (under t outer).stack := by rw [stackT]; rfl
    refine ⟨m + 2, by omega, .pending (facts.phase phase) keep call every more held
      (stackEq ▸ callers) pc, ?_⟩
    have hfiles : y.machine.external.openFiles = x.machine.external.openFiles := by
      obtain ⟨_, _, _, _, _, heq⟩ := phase
      rw [heq]; rfl
    simp only [armedCount, armedTimers, hfiles, Nat.le_refl]

/-! ### A reply -/

/-- The task runs after an accepted reply whenever another lift of the same
    pending call runs after it. -/
theorem replyRunning {x y back : State image} {tid f site cont frames regs a tb}
    (pend : PendingCall x tid f site cont frames regs)
    (go : (linuxUserVM image instrs.knows).step x (.reply a) = .next y [])
    (same : back.machine = y.machine) (runs : Running back tid tb) : ∃ u, Running y tid u := by
  have after := (step_next go).2
  change settle image instrs.knows x.machine.external y.machine (born x y.machine) = some y.positions at after
  have chosen := (settle_some after).1 tid
  obtain ⟨task, found, user⟩ := runs.user
  rw [same] at found
  have cur : y.machine.external.current = some tid := same ▸ runs.current
  simp only [born, pend.position, settleTask, found, user, userContext?, cur, ite_true] at chosen
  split at chosen <;> try contradiction
  cases hs : Resume.settle image instrs.knows y.machine.external
      (Machine.ThreadContext.capture y.machine) (Position.kernel (.block f site cont frames)).resume with
  | none => rw [hs] at chosen; contradiction
  | some u =>
    rw [hs] at chosen
    exact ⟨u, cur, (Option.some.inj chosen).symm, task, found, user⟩

/-- Settling a task resumed at the continuation block keeps whatever frames
    its pending position holds. -/
theorem settleTask_restack {k₀ : KernelData} {m : KernelState} {t : Tid} {task : Task}
    {f site cont s₁ s₂ u}
    (rip : image.blockAddr f cont = some (Machine.ThreadContext.capture m).RIP)
    (cur : m.external.current = some t) (found : m.external.task? t = some task)
    (user : task.phase = .user)
    (h : settleTask image instrs.knows k₀ m t (some (.kernel (.block f site cont s₁))) =
      some (some (.user u))) :
    settleTask image instrs.knows k₀ m t (some (.kernel (.block f site cont s₂))) =
      some (some (.user (u.withStack s₂))) := by
  have uc : userContext? m t Task.Phase.user = some (Machine.ThreadContext.capture m) := by
    simp [userContext?, cur]
  unfold settleTask at h ⊢
  rw [found] at h ⊢
  dsimp only at h ⊢
  rw [user, uc] at h ⊢
  dsimp only at h ⊢
  split at h
  · rename_i cond
    split
    · simp only [Position.resume_kernel] at h ⊢
      unfold Resume.settle at h ⊢
      rw [if_pos rip] at h ⊢
      cases he : Thread.enter image f cont (argsOf (Machine.ThreadContext.capture m)) m.external s₁ with
      | none => rw [he] at h; contradiction
      | some u' =>
        rw [he] at h
        simp only [Option.map_some, Option.some.injEq, Position.user.injEq] at h
        subst h
        obtain ⟨_, _, hF, hb, rfl⟩ := Thread.enter_eq_some he
        rw [Thread.enter_of_blocks hF hb]
        rfl
    · rename_i ncond
      exact (ncond cond).elim
  · contradiction

/-- When the empty-stack lift of a pending call accepts a reply that resumes at
    the continuation block, the lift over the caller's frames accepts it too. -/
theorem fullReplyAccepted {x z back : State image} {tid f site cont frames outer regs regs' a tb}
    (full : PendingCall x tid f site cont (frames ++ outer) regs)
    (short : PendingCall z tid f site cont frames regs')
    (machine : z.machine = x.machine)
    (accepted : (linuxUserVM image instrs.knows).step z (.reply a) = .next back [])
    (runs : Running back tid tb) (onlyB : OnlyTask back.machine tid)
    (rip : image.blockAddr f cont = some (Machine.ThreadContext.capture back.machine).RIP) :
    ∃ y, (linuxUserVM image instrs.knows).step x (.reply a) = .next y [] := by
  obtain ⟨eng, pos⟩ := step_next accepted
  change settle image instrs.knows z.machine.external back.machine (born z back.machine) =
    some back.positions at pos
  obtain ⟨each, ok⟩ := settle_some pos
  obtain ⟨task, found, user⟩ := runs.user
  let F : Tid → Option (Position image) := fun t =>
    if t = tid then some (.user (tb.withStack (frames ++ outer))) else none
  have chosen := each tid
  simp only [born, short.position, runs.position] at chosen
  rw [machine] at chosen
  have settled : settle image instrs.knows x.machine.external back.machine (born x back.machine) = some F := by
    apply settle_eq
    · intro t
      by_cases ht : t = tid
      · subst ht
        simp only [born, full.position, F, ite_true]
        exact settleTask_restack rip runs.current found user chosen
      · simp only [F, ht, ite_false]
        cases hb : born x back.machine t with
        | none => rfl
        | some p =>
          have absent : back.machine.external.task? t = none := by
            cases look : back.machine.external.task? t with
            | none => rfl
            | some other => exact (ht (onlyB _ _ look)).elim
          simp only [settleTask, absent]
    · intro _
      obtain ⟨⟨sid, code, spaces⟩, ready, setup⟩ := ok ⟨tid, _, runs.position⟩
      refine ⟨⟨sid, code, fun t p hp => ?_⟩, ready, setup⟩
      by_cases ht : t = tid
      · subst ht; exact spaces _ _ runs.position
      · simp only [F, ht, ite_false] at hp; contradiction
  have eng' : Engine.step Machine.Profile.platform x.machine (.reply a) = .next back.machine [] :=
    machine ▸ eng
  have np : nextPositions image instrs.knows x (.reply a) back.machine = some F := by
    exact settled
  refine ⟨⟨back.machine, F⟩, ?_⟩
  show LinuxUserProofs.VM.step image instrs.knows x (.reply a) = _
  unfold LinuxUserProofs.VM.step
  rw [eng']
  simp only [np]
  rfl

theorem frames_not_signal {f site cont} (stack : List (Frame KernelData)) :
    stack ≠ [.restorer, .signal (.block f site cont stack)] := by
  intro h
  have := congrArg sizeOf h
  simp only [List.cons.sizeOf_spec, List.nil.sizeOf_spec, Frame.signal.sizeOf_spec,
    Resume.block.sizeOf_spec] at this
  omega

theorem NState.reply {tid c outer sp t₀ x y n acc args F f site cont stack P regs k₀ a}
    (facts : CallFacts x.machine.external)
    (call : CallAt instrs.lifting tid args F f site cont (stack ++ outer) P x regs k₀)
    (every : ∀ z v m, CallAt instrs.lifting tid args F f site cont stack P z v m →
      ReplyEvery instrs.knows tid z)
    (tail : ∀ z v m a y t, CallAt instrs.lifting tid args F f site cont stack P z v m →
      (linuxUserVM image instrs.knows).step z (.reply a) = .next y [] → Running y tid t →
      NTail tid c n (acc ++ ReplyHistory z.machine (.reply a)) t)
    (held : GenericSuspended FL sp outer f site cont (stack ++ outer) x.machine)
    (callers : Callers FL.member outer (stack ++ outer))
    (go : (linuxUserVM image instrs.knows).step x (.reply a) = .next y []) :
    NState tid c outer sp t₀ (n + 1) (acc ++ ReplyHistory x.machine (.reply a)) y ∧
      armedCount y.machine.external ≤ armedCount x.machine.external := by
  obtain ⟨z, machine, short⟩ := shortCall call
  rcases (every _ _ _ short).every a with reject | ⟨back, tb, accepted, runs, only', armedLe, _⟩
  · have bad := step_reject.mp reject
    rw [machine, (step_next go).1] at bad; contradiction
  have sameMachine : back.machine = y.machine := by
    have h1 := (step_next accepted).1
    rw [machine, (step_next go).1] at h1
    exact (Step.Result.next.inj h1).1.symm
  have more := tail _ _ _ _ _ _ short accepted runs
  have factsZ : CallFacts z.machine.external := machine ▸ facts
  have ran := nullReply_ran short.agrees short.pending factsZ accepted runs only' more
  obtain ⟨_, _, enteredShort⟩ := reply_lands short.pending factsZ accepted runs ran
  obtain ⟨u, running⟩ := replyRunning call.pending go sameMachine runs
  rw [machine] at ran
  obtain ⟨sameRsp, env, entered⟩ := reply_lands call.pending facts go running ran
  have tbStack : tb.stack = stack := by
    obtain ⟨_, _, _, _, rfl⟩ := Thread.enter_eq_some enteredShort; rfl
  have notSig : tb.stack ≠ [.restorer, .signal (.block f site cont stack)] := by
    rw [tbStack]; exact frames_not_signal stack
  have frames := settled_frames_either short.pending call.pending accepted go machine runs running notSig
  subst frames
  have ag' : Agrees instrs.lifting y := call.agrees.reply go
  have resumed := held.resumeEither sameRsp (.inl rfl) entered
    (freadPermits (running_relation ag' running).boundary)
  rw [machine] at more
  refine ⟨.user ag' running (sameMachine ▸ only') env (.start _) more resumed
    (by simpa only [under, Thread.withStack_stack, tbStack] using callers)
    (fun h => by simp [ReplyHistory] at h), ?_⟩
  rw [← sameMachine, ← machine]; exact armedLe

/-! ### Motion -/

/-- The physical thread's next instruction while the run is not at its endpoint. -/
theorem fullStep {tid c outer x src t n acc}
    (ag : Agrees instrs.lifting x) (run : Running x tid (under t outer))
    (loc : ExpiryLocal code src.cursor.body) (shift : Shifted src t)
    (tail : NTail tid c n acc src) (notEnd : ¬ NEnd tid c acc src) :
    (∃ v, (under t outer).step image = .next v) ∨
    (∃ args k f F site cont s, (under t outer).step image = .kernel args k (.block f site cont s) ∧
      SysCall image f F site cont) := by
  cases tail with
  | stop e => exact (notEnd e).elim
  | step native _ =>
    obtain ⟨v, next, _⟩ := shift.next loc native
    exact .inl ⟨_, Thread.step_append_next next outer⟩
  | call _ _ inst siteOk _ _ _ =>
    have both := shift.under outer
    exact .inr ⟨_, _, _, _, _, _, _,
      both.syscall (both.boundary (running_relation ag run).boundary) (step_append_kernel inst outer) siteOk,
      siteOk⟩

/-- What one decision does to a walk state that is not at its endpoint. -/
def NStep (tid : Tid) (c : Call) (outer : List (Frame KernelData)) (sp : BitVec 64)
    (t₀ : Thread KernelData) (n : Nat) (acc : List (KernelState × Decision)) (x : State image)
    (d : Decision) : Prop :=
  Engine.step Spec.P x.machine d = .reject ∨
  (∃ u, d = .schedule u ∧ (linuxUserVM image instrs.knows).step x d = .next x []) ∨
  ∃ y k, (linuxUserVM image instrs.knows).step x d = .next y [] ∧
    NState tid c outer sp t₀ k (replyAfter acc x.machine d) y ∧
    k + armedCount y.machine.external < n + armedCount x.machine.external

/-- A walk state at the run's endpoint. -/
def NAtEnd (tid : Tid) (c : Call) (outer : List (Frame KernelData)) (sp : BitVec 64)
    (t₀ : Thread KernelData) (acc : List (KernelState × Decision)) (x : State image) : Prop :=
  ∃ src t, Agrees instrs.lifting x ∧ Running x tid (under t outer) ∧ OnlyTask x.machine tid ∧
    CallFacts x.machine.external ∧ Shifted src t ∧ NEnd tid c acc src ∧
    Active FL sp outer (under t outer) x.machine ∧ Callers FL.member outer (under t outer).stack ∧
    (acc = [] → ∃ j, StepsN image j t₀ src)

private theorem triggerStep {tid c outer sp t₀ n acc x file answers}
    (h : NState tid c outer sp t₀ n acc x) :
    NStep tid c outer sp t₀ n acc x (.trigger file answers) := by
  rcases h.agrees.trigger_every file answers with reject | ⟨_, _, _, _, _, _, _, go, spent⟩
  · exact .inl (step_reject.mp reject)
  · exact .inr (.inr ⟨_, _, go, h.trigger go, by omega⟩)

theorem NState.motion {tid c outer sp t₀ n acc x} (h : NState tid c outer sp t₀ n acc x) :
    NAtEnd tid c outer sp t₀ acc x ∨
      (Advance x.machine ∧ (∀ u, Running x tid u → u.step image ≠ .stuck) ∧
        ∀ d, NoOutsidePipeActions d → NStep tid c outer sp t₀ n acc x d) := by
  cases h with
  | @user x src t m acc ag run only facts shift tail active callers path =>
    by_cases hend : NEnd tid c acc src
    · exact .inl ⟨src, t, ag, run, only, facts, shift, hend, active, callers, path⟩
    have here := NState.user (sp := sp) (t₀ := t₀) ag run only facts shift tail active callers path
    have rel := running_relation ag run
    have locFull := cursor_local_for rel.boundary active.member active.reach
    have loc : ExpiryLocal code src.cursor.body := by obtain ⟨_, _, rfl⟩ := shift; exact locFull
    obtain ⟨task, found, user⟩ := run.user
    have runCase : ∀ input, NStep tid c outer sp t₀ (m + 1) acc x (.run input) := by
      intro input
      have result : (linuxUserVM image instrs.knows).step x (.run input) = .reject ∨
          ∃ y, (linuxUserVM image instrs.knows).step x (.run input) = .next y [] := by
        rcases fullStep ag run loc shift tail hend with ⟨v, nextFull⟩ | ⟨_, _, _, _, _, _, _, physical, siteOk⟩
        · rcases ag.lone_running instrs run only nextFull (.run input) with reject | ⟨bad, _⟩ |
            ⟨_, y, _, go, _⟩ | ⟨_, _, bad, _⟩ | ⟨_, bad, _⟩ | ⟨_, _, bad, _⟩ | ⟨_, bad, _⟩
          · exact .inl reject
          · cases bad
          · exact .inr ⟨y, go⟩
          all_goals cases bad
        · rcases ag.lone_call instrs run only physical siteOk (.run input) with reject | ⟨bad, _⟩ |
            ⟨_, y, _, go, _⟩ | ⟨_, _, bad, _⟩ | ⟨_, bad, _⟩ | ⟨_, _, bad, _⟩ | ⟨_, bad, _⟩
          · exact .inl reject
          · cases bad
          · exact .inr ⟨y, go⟩
          all_goals cases bad
      rcases result with reject | ⟨y, go⟩
      · exact .inl (step_reject.mp reject)
      obtain ⟨k, lt, st, armedLe⟩ := NState.userRun ag run only facts shift tail active callers path hend go
      exact .inr (.inr ⟨y, k, go, st, by omega⟩)
    have advance : Advance x.machine := by
      rcases fullStep ag run loc shift tail hend with ⟨v, nextFull⟩ | ⟨_, _, _, _, _, _, _, physical, siteOk⟩
      · obtain ⟨_, enabled, _⟩ := instrs.run_step nextFull ag run {}
        exact advanceOfProductive (step_next enabled).1 rfl
      · obtain ⟨_, enabled, _⟩ := ag.run_call instrs run physical siteOk {}
        exact advanceOfProductive (step_next enabled).1 rfl
    have noStuck : ∀ u, Running x tid u → u.step image ≠ .stuck := by
      intro u ru
      cases ru.position.symm.trans run.position
      rcases fullStep ag run loc shift tail hend with ⟨v, h⟩ | ⟨_, _, _, _, _, _, _, h, _⟩ <;>
        rw [h] <;> intro bad <;> cases bad
    refine .inr ⟨advance, noStuck, fun d passive => ?_⟩
    cases d with
    | run input => exact runCase input
    | schedule u =>
      by_cases chosen : u = tid
      · subst u
        exact .inr (.inl ⟨_, rfl, ag.schedule_current run.current found (.inl user)⟩)
      · refine .inl (engine_schedule_absent ?_)
        cases lookup : x.machine.external.task? u with
        | none => rfl
        | some v => exact (chosen (only _ _ lookup)).elim
    | reply answers => exact .inl (engine_reply_user answers run.current found user)
    | resume u answers =>
      refine .inl (engine_resume_notBlocked (s := x.machine) (p := Machine.Profile.platform) u answers ?_)
      intro task' looked entry wait blocked
      obtain rfl := only u task' looked
      rw [found] at looked; cases looked; rw [user] at blocked; contradiction
    | trigger file answers => exact triggerStep here
    | reapExternal pid => exact .inl (engine_reap_noExternalZombie pid facts.zombies)
    | network id event => exact .inl (engine_network_absent id event (facts.socketAbsent id))
    | externalPipeEnd _ => exact passive.elim
  | @pending x m acc args F f site cont stack P regs k₀ facts keeps call every tail held callers pc =>
    have here := NState.pending (t₀ := t₀) facts keeps call every tail held callers pc
    obtain ⟨z, machine, short⟩ := shortCall call
    obtain ⟨a₀, z₀, enabled⟩ := (every _ _ _ short).some
    have advance : Advance x.machine := by
      have eng := (step_next enabled).1
      rw [machine] at eng
      exact advanceOfProductive eng rfl
    refine .inr ⟨advance, (fun u ru => by cases call.pending.position.symm.trans ru.position), fun d passive => ?_⟩
    rcases call.pending.any call.agrees d with reject | ⟨rfl, same⟩ | ⟨a, rfl⟩ |
      ⟨file, answers, rfl, _⟩ | ⟨pid, rfl, _⟩ | ⟨id, event, rfl, _⟩ | ⟨_, rfl, _⟩
    · exact .inl (step_reject.mp reject)
    · exact .inr (.inl ⟨_, rfl, same⟩)
    · rcases (every _ _ _ short).every a with reject | ⟨back, tb, accepted, runs, only', _, _⟩
      · have bad := step_reject.mp reject
        rw [machine] at bad
        exact .inl bad
      have more := tail _ _ _ _ _ _ short accepted runs
      have factsZ : CallFacts z.machine.external := machine ▸ facts
      have ran := nullReply_ran short.agrees short.pending factsZ accepted runs only' more
      have rip := reply_rip short.pending factsZ (step_next accepted).1 ran
      obtain ⟨y, go⟩ := fullReplyAccepted call.pending short.pending machine accepted runs only' rip
      obtain ⟨st, armedLe⟩ := NState.reply facts call every tail held callers go
      exact .inr (.inr ⟨y, m + 1, go, st, by omega⟩)
    · exact triggerStep here
    · exact .inl (engine_reap_noExternalZombie pid facts.zombies)
    · exact .inl (engine_network_absent id event (facts.socketAbsent id))
    · exact passive.elim

end ProvableZdr.Llama2c.Parts.Tokenizer.LoopNullRead
