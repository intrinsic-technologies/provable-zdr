import ProvableZdr.Mallocng.ScratchDepth.Interior.GenericWalk
import ProvableZdr.Mallocng.ScratchDepth.Interior.ClosureWalk
import ProvableZdr.Mallocng.ScratchDepth.Interior.RestartRun

/-! Generic physical step, admitted walk, closure-PC certificate, first-return
    postcondition, and timer-expiry restart proofs for any registered
    `AllocatorLayout` and any returning syscall family.
-/

namespace ProvableZdr.Mallocng.ScratchDepth.Interior
open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM
open ProvableZdr.Llama2c.Composition ProvableZdr.Llama2c.Composition.CallLegs ProvableZdr.Llama2c.Composition.Concrete ProvableZdr.Llama2c.Img

/-! ## Generic physical step -/

private theorem issuedPC_generic {x y : State image} {tid t args k f F site cont stack input}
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

private theorem generic_user_run {layout : AllocatorLayout instrs} {mayFault : Bool}
    {i : GenericInvocation layout mayFault} {x y source actual n acc input}
    (ag : Agrees instrs.lifting x) (run : Running x i.tid actual) (solo : OnlyTask x.machine i.tid)
    (facts : CallFacts x.machine.external) (shift : Shifted source actual) (suffix : i.Suffix n acc source)
    (active : Active layout i.sp i.outer actual x.machine) (callers : Callers layout.member i.outer actual.stack)
    (before : ∀ o, ¬ ReturnThread image i.outer o actual)
    (go : (linuxUserVM image instrs.knows).step x (.run input) = .next y []) :
    GenericWalkState i y := by
  have rel := running_relation ag run
  have member : layout.member actual.fn := active.member
  have orig := shift.boundary rel.boundary
  have loc := cursor_local_for orig (shift.member member) (shift.reach active.reach)
  have live := i.usable shift rel.boundary suffix member
  cases suffix with
  | stop endAt =>
    obtain ⟨o, ret⟩ := i.returned endAt
    obtain ⟨o', ret'⟩ := shift.returned loc ret
    exact (before o' ret').elim
  | step native tail =>
    obtain ⟨u, next, shift'⟩ := shift.next loc native
    rcases ag.lone_running instrs run solo next (.run input) with reject | ⟨bad, _⟩ |
      ⟨_, z, eqn, step, run', ag', solo', _⟩ | ⟨_, _, bad, _⟩ | ⟨_, bad, _⟩ | ⟨_, _, bad, _⟩ | ⟨_, bad, _⟩
    · rw [go] at reject; contradiction
    · contradiction
    · cases eqn; rw [go] at step; cases step
      have after := (running_relation ag' run').boundary
      have fpOk := i.fpAt ag run active callers
      obtain ⟨active', callers'⟩ := nativeNextWithFp (i.usable shift' after tail) rfl active callers
        fpOk rel after before next (step_next go).1
      exact .user ag' run' solo' (facts.next ag run ag' run' next) shift' tail active' callers'
    all_goals contradiction
  | @call _ _ _ args k f F site cont stack P keep step siteOk ready reply tail =>
    have physical := shift.syscall orig step siteOk
    have pc := issuedPC_generic ag run physical siteOk go
    obtain ⟨z, next, ag', phase, regs, pending, num, kept⟩ := ag.run_call instrs run physical siteOk input
    rw [go] at next; cases next
    have held := suspend_call_generic active rel.boundary live physical siteOk pending kept
    have call : CallAt instrs.lifting i.tid args F f site cont stack P y regs x.machine.external :=
      ⟨ag', pending, num, kept, phase.onlyTask solo, rel.store ▸ shift.ready keep ready, phase⟩
    have stackEq : stack = actual.stack := by
      rcases Thread.step_kernel physical with ⟨_, eqn⟩ | ⟨_, eqn, _⟩ <;> cases eqn
      rfl
    exact .pending (facts.phase phase) keep call reply tail held (stackEq.symm ▸ callers) pc

/-- Follow any decision accepted before the matching outer RET for any
    registered closure layout. -/
theorem GenericWalkState.step {layout : AllocatorLayout instrs} {mayFault : Bool}
    {i : GenericInvocation layout mayFault} {x y d} (state : GenericWalkState i x)
    (before : ∀ input t o, d = .run input → Running x i.tid t → ¬ ReturnThread image i.outer o t)
    (go : (linuxUserVM image instrs.knows).step x d = .next y []) :
    GenericWalkState i y := by
  cases state with
  | user ag run only facts shift tail active callers =>
    have here := GenericWalkState.user ag run only facts shift tail active callers
    obtain ⟨task, found, user⟩ := run.user
    cases d with
    | run input => exact generic_user_run ag run only facts shift tail active callers (fun o => before input _ o rfl run) go
    | schedule u =>
      by_cases chosen : u = i.tid
      · subst u
        rw [ag.schedule_current run.current found (.inl user)] at go; cases go; exact here
      · have absent : x.machine.external.task? u = none := by
          cases lookup : x.machine.external.task? u with
          | none => rfl
          | some v => exact (chosen (only _ _ lookup)).elim
        rw [vm_reject (engine_schedule_absent absent)] at go; contradiction
    | reply answers => rw [vm_reject (engine_reply_user answers run.current found user)] at go; contradiction
    | resume u answers =>
      have reject := engine_resume_notBlocked (s := x.machine) (p := Machine.Profile.platform) u answers (by
        intro task' looked entry wait blocked
        obtain rfl := only u task' looked
        rw [found] at looked; cases looked; rw [user] at blocked; contradiction)
      rw [vm_reject reject] at go; contradiction
    | trigger file answers => exact here.trigger go
    | reapExternal pid => rw [vm_reject (engine_reap_noExternalZombie pid facts.zombies)] at go; contradiction
    | network id event => rw [vm_reject (engine_network_absent id event (facts.socketAbsent id))] at go; contradiction
    | externalPipeEnd _ => exact (externalPipeEnd_ne_next go).elim
  | pending facts keeps call reply tail held callers pc =>
    rcases call.pending.any call.agrees d with reject | ⟨_, same⟩ | ⟨answers, rfl⟩ |
      ⟨file, answers, rfl, _⟩ | ⟨pid, rfl, _⟩ | ⟨id, event, rfl, _⟩ | ⟨_, rfl, _⟩
    · rw [reject] at go; contradiction
    · rw [same] at go; cases go; exact .pending facts keeps call reply tail held callers pc
    · exact GenericWalkState.reply facts call (reply _ _ _ call) (fun u run => tail _ _ _ answers y u call go run) held callers go
    · exact (GenericWalkState.pending facts keeps call reply tail held callers pc).trigger go
    · rw [vm_reject (engine_reap_noExternalZombie pid facts.zombies)] at go; contradiction
    · rw [vm_reject (engine_network_absent id event (facts.socketAbsent id))] at go; contradiction
    · exact (externalPipeEnd_ne_next go).elim

/-- Project any `GenericWalkState` into a `ClosureCertificate.Location`
    whenever the certificate covers the layout's member predicate. -/
theorem GenericWalkState.location {layout : AllocatorLayout instrs} {mayFault : Bool}
    {i : GenericInvocation layout mayFault} {x} (h : GenericWalkState i x)
    {C : ClosureCertificate} (hMem : ∀ f, layout.member f → C.Member f) :
    C.Location i.tid i.outer x := by
  cases h with
  | user _ run _ _ _ _ active callers =>
    exact .user run ⟨hMem _ active.member, callers.mono hMem⟩
  | pending _ _ call _ _ held callers pc =>
    exact .pending call.pending.position (hMem _ held.member) (callers.mono hMem) pc

/-! ## Generic admitted walk and derived invariants -/

/-- One admitted native invocation of a caller-supplied registered layout
    traced through every physical prefix strictly before the matching outer RET. -/
def GenericWalked (layout : AllocatorLayout instrs) (l : Launch) (entry : List Decision)
    (start : State image) (stack : List (Frame KernelData)) : Prop :=
  ∃ (mayFault : Bool) (i : GenericInvocation layout mayFault),
    i.tid = l.tid ∧ i.outer = stack ∧ i.sp = rsp start.machine ∧
    ∀ {now x}, AllocatorInterior l instrs entry start stack now x →
      GenericWalkState i x ∧ atPrefix l entry = start.machine

/-- Generic admitted walk for any registered layout, any `mayFault : Bool`,
    optional `EpilogueFpAt`, and any returning syscall contract. -/
theorem generic_admitted_walk {layout : AllocatorLayout instrs} (classifies : Classifies layout)
    {f : Sym} {mayFault : Bool} {S : CallsSpec mayFault} {c : S.Ctx}
    {l : Launch} {entry : List Decision} {start : State image}
    {stack : List (Frame KernelData)} {args : Values Value Reg.count} {t : Thread KernelData}
    (contract : SatisfiesCalls image f S) (member : layout.member f)
    (pre : S.pre c args start.machine.external)
    (quiet : CurrentQuiet start.machine.external) (kvm : NoKvm start.machine.external)
    (noExit : ∀ u rs, ¬ S.exit c l.tid u rs)
    (noFault : mayFault = true → ∀ u rs, ¬ S.fault instrs.knows c l.tid u rs)
    (fpAt : ∀ {x u}, Agrees instrs.lifting x → Running x l.tid u →
      Active layout (rsp start.machine) stack u x.machine → Callers layout.member stack u.stack →
      EpilogueFpAt layout (rsp start.machine) stack u x.machine)
    (replyOk : ∀ {n acc x z g site cont stk regs answers u},
      Agrees instrs.lifting x → PendingCall x l.tid g site cont stk regs →
      CallFacts x.machine.external →
      (linuxUserVM image instrs.knows).step x (.reply answers) = .next z [] →
      Running z l.tid u → OnlyTask z.machine l.tid →
      CallSteps instrs.lifting l.tid genericRecordReply ExpiryKeeps
        (CallsEnd (K := instrs.knows) image S c stack l.tid genericRecordReply []) n
        (acc ++ genericRecordReply x.machine (.reply answers)) u →
      rsp z.machine = rsp x.machine ∧ CallFacts z.machine.external)
    (enter : Thread.enterFn image f args start.machine.external stack = some t)
    (ag : Agrees instrs.lifting start) (run : Running start l.tid t) (only : OnlyTask start.machine l.tid)
    (floor : 0x401000 + layout.maxDepth + 8 ≤ (reg start.machine .rsp).toNat)
    (sockets : ∀ id, start.machine.external.socket? id = none)
    (zombies : NoExternalZombie start.machine.external) :
    GenericWalked layout l entry start stack := by
  let i : GenericInvocation layout mayFault :=
    ⟨classifies, S, c, l.tid, stack, rsp start.machine, noExit, noFault, fpAt, replyOk⟩
  obtain ⟨n, budget⟩ := contract (S.size c)
  obtain ⟨t', en', seg⟩ := budget c args start.machine.external (Nat.le_refl _) pre stack
  cases Option.some.inj (en'.symm.trans enter)
  obtain ⟨_, prog, _, start_⟩ := seg instrs.knows instrs.lifting l.tid run.current only _ genericRecordReply []
  have suffix : i.Suffix n [] t := prog.callSteps n [] t start_
  have live := (i.usable (Shifted.start t) (running_relation ag run).boundary suffix).fn enter member
  have active := Active.enterFn (layout := layout) enter live member floor .root (AtDepth.start start.machine)
  have callers : Callers layout.member stack t.stack := by
    obtain ⟨_, _, _, _, rfl⟩ := Thread.enterFn_eq_some enter
    exact .root
  have init : GenericWalkState i start :=
    .user ag run only ⟨quiet, kvm, sockets, zombies⟩ (.start t) suffix active callers
  refine ⟨mayFault, i, rfl, rfl, rfl, ?_⟩
  intro now x inside
  induction inside with
  | entryState _ eqn => exact ⟨init, eqn⟩
  | step _ before go ih =>
    exact ⟨ih.1.step (fun input thread out deq running ret => before ⟨input, thread, out, deq, running, ret⟩) go, ih.2⟩

theorem GenericWalked.stackBound {layout : AllocatorLayout instrs} {l entry start stack}
    (walked : GenericWalked layout l entry start stack) :
    AllocatorStackBound l instrs entry start stack := by
  obtain ⟨_, i, _, _, sp, walk⟩ := walked
  intro now x inside
  obtain ⟨state, anchor⟩ := walk inside
  rw [inside.physical.2, anchor]
  change (rsp x.machine).toNat ≤ (rsp start.machine).toNat
  rw [← sp]
  exact state.bound

theorem GenericWalked.agrees {layout : AllocatorLayout instrs} {l entry start stack now x}
    (walked : GenericWalked layout l entry start stack)
    (inside : AllocatorInterior l instrs entry start stack now x) :
    Agrees instrs.lifting x := by
  obtain ⟨_, i, _, _, _, walk⟩ := walked
  exact (walk inside).1.agrees

theorem GenericWalked.onlyTask {layout : AllocatorLayout instrs} {l entry start stack now x}
    (walked : GenericWalked layout l entry start stack)
    (inside : AllocatorInterior l instrs entry start stack now x) :
    OnlyTask x.machine l.tid := by
  obtain ⟨_, i, tid, _, _, walk⟩ := walked
  exact tid ▸ (walk inside).1.onlyTask

theorem GenericWalked.callFacts {layout : AllocatorLayout instrs} {l entry start stack now x}
    (walked : GenericWalked layout l entry start stack)
    (inside : AllocatorInterior l instrs entry start stack now x) :
    CallFacts x.machine.external := by
  obtain ⟨_, i, _, _, _, walk⟩ := walked
  exact (walk inside).1.callFacts

theorem GenericWalked.runningMember {layout : AllocatorLayout instrs} {l entry start stack now x t}
    (walked : GenericWalked layout l entry start stack)
    (inside : AllocatorInterior l instrs entry start stack now x) (run : Running x l.tid t) :
    layout.member t.fn := by
  obtain ⟨_, i, tid, _, _, walk⟩ := walked
  exact (walk inside).1.runningMember (tid.symm ▸ run)

theorem GenericWalked.runningReach {layout : AllocatorLayout instrs} {l entry start stack now x t}
    (walked : GenericWalked layout l entry start stack)
    (inside : AllocatorInterior l instrs entry start stack now x) (run : Running x l.tid t) :
    layout.reach t.fn t.label := by
  obtain ⟨_, i, tid, _, _, walk⟩ := walked
  exact (walk inside).1.runningReach (tid.symm ▸ run)

theorem GenericWalked.runningLocal {layout : AllocatorLayout instrs} {l entry start stack now x t}
    (walked : GenericWalked layout l entry start stack)
    (inside : AllocatorInterior l instrs entry start stack now x) (run : Running x l.tid t) :
    ExpiryLocal code t.cursor.body := by
  obtain ⟨_, i, tid, _, _, walk⟩ := walked
  exact (walk inside).1.runningLocal (tid.symm ▸ run)

theorem GenericWalked.location {layout : AllocatorLayout instrs} {l entry start stack now x}
    (walked : GenericWalked layout l entry start stack)
    (inside : AllocatorInterior l instrs entry start stack now x)
    {C : ClosureCertificate} (hMem : ∀ f, layout.member f → C.Member f) :
    C.Location l.tid stack x := by
  obtain ⟨_, i, tid, outer, _, walk⟩ := walked
  have loc := (walk inside).1.location hMem
  rw [tid, outer] at loc
  exact loc

theorem GenericWalked.interiorPC {layout : AllocatorLayout instrs} {l entry start stack}
    (walked : GenericWalked layout l entry start stack)
    {C : ClosureCertificate} (hMem : ∀ f, layout.member f → C.Member f) :
    C.InteriorPC l entry start stack := by
  intro now x inside
  have loc := walked.location inside hMem
  refine ⟨loc, ?_⟩
  intro u actual
  rw [inside.physical.2]
  exact C.runningPC (walked.agrees inside) actual (loc.running actual).fn

/-! ## Generic first-return postcondition and timer-expiry restart (any syscall family) -/

/-- Two lifts of a completed returning (or retried) syscall over the same
    physical machine enter the same block with the same captured registers and
    store, differing only in the outer caller frames. Works for every syscall
    family without requiring `HeapTrace`. -/
theorem settled_frames_either {img : Image KernelData} {K : Knows}
    {shortBefore fullBefore shortAfter fullAfter : State img}
    {inputs tid f site cont frames outer sv fv src dst}
    (short : PendingCall shortBefore tid f site cont frames sv)
    (full : PendingCall fullBefore tid f site cont (frames ++ outer) fv)
    (sgo : (linuxUserVM img K).step shortBefore (.reply inputs) = .next shortAfter [])
    (fgo : (linuxUserVM img K).step fullBefore (.reply inputs) = .next fullAfter [])
    (before : shortBefore.machine = fullBefore.machine)
    (sr : Running shortAfter tid src) (fr : Running fullAfter tid dst)
    (notSig : src.stack ≠ [.restorer, .signal (.block f site cont frames)]) :
    dst = src.withStack (src.stack ++ outer) := by
  have same := (step_next sgo).1
  rw [before, (step_next fgo).1] at same
  obtain ⟨machine, _⟩ := Step.Result.next.inj same
  have chosenS := (settle_some (step_next sgo).2).1 tid
  have chosenF := (settle_some (step_next fgo).2).1 tid
  obtain ⟨taskS, foundS, userS⟩ := sr.user
  obtain ⟨taskF, foundF, userF⟩ := fr.user
  simp only [born, short.position, settleTask, foundS, userS, userContext?, sr.current, ite_true, sr.position] at chosenS
  simp only [born, full.position, settleTask, foundF, userF, userContext?, fr.current, ite_true, fr.position] at chosenF
  split at chosenS <;> try contradiction
  split at chosenF <;> try contradiction
  simp only [Position.resume, Resume.settle] at chosenS chosenF
  rw [← machine] at chosenS
  split at chosenS
  · rename_i hcont
    rw [ite_eq_left hcont] at chosenF
    cases eS : Thread.enter img f cont (argsOf (Machine.ThreadContext.capture fullAfter.machine))
        fullAfter.machine.external frames with
    | none => rw [eS] at chosenS; contradiction
    | some uS =>
      rw [eS] at chosenS; cases chosenS
      obtain ⟨_, _, hF, hb, rfl⟩ := Thread.enter_eq_some eS
      rw [Thread.enter_of_blocks hF hb] at chosenF
      cases chosenF
      rfl
  · rename_i hnotCont
    rw [ite_eq_right hnotCont] at chosenF
    split at chosenS
    · rename_i hsite
      rw [ite_eq_left hsite] at chosenF
      cases eS : Thread.enter img f site (argsOf (Machine.ThreadContext.capture fullAfter.machine))
          fullAfter.machine.external frames with
      | none => rw [eS] at chosenS; contradiction
      | some uS =>
        rw [eS] at chosenS; cases chosenS
        obtain ⟨_, _, hF, hb, rfl⟩ := Thread.enter_eq_some eS
        rw [Thread.enter_of_blocks hF hb] at chosenF
        cases chosenF
        rfl
    · cases res : Resume.handler img fullAfter.machine.external
          (Machine.ThreadContext.capture fullAfter.machine) (.block f site cont frames) with
      | none => rw [res] at chosenS; contradiction
      | some th =>
        rw [res] at chosenS; cases chosenS
        exact (notSig (Thread.enterAt_stack_eq res)).elim

private abbrev bareEnd (S : CallsSpec false) (c : S.Ctx) (tid : Tid) :=
  CallsEnd (K := instrs.knows) image S c [] tid genericRecordReply []

private abbrev bareSuffix (S : CallsSpec false) (c : S.Ctx) (tid : Tid)
    (n : Nat) (acc : List (KernelState × Decision)) (t : Thread KernelData) :=
  CallSteps instrs.lifting tid genericRecordReply ExpiryKeeps (bareEnd S c tid) n acc t

private theorem ret_under_generic {t : Thread KernelData} {o} (ret : ReturnThread image [] o t) (outer) :
    ReturnThread image outer o (under t outer) := by
  obtain ⟨F, found, last, frames, done_⟩ := ret
  exact ⟨F, found, last, by simp [under, frames], done_⟩

/-- Empty-stack cursor tracking the contract's first matching RET for any
    `CallsSpec false` and any syscall family (no `HeapTrace` required). -/
inductive GenericFirstCursor (S : CallsSpec false) (c : S.Ctx) (tid : Tid)
    (outer : List (Frame KernelData)) (acc : List (KernelState × Decision)) (x : State image) : Prop where
  | user {src t n} (run : Running x tid (under t outer)) (shift : Shifted src t)
      (tail : bareSuffix S c tid n acc src) : GenericFirstCursor S c tid outer acc x
  | pending {n args F f site cont stack P regs k}
      (keeps : ExpiryKeeps P) (call : CallAt instrs.lifting tid args F f site cont (stack ++ outer) P x regs k)
      (every : ∀ z v m, CallAt instrs.lifting tid args F f site cont stack P z v m → ReplyEvery instrs.knows tid z)
      (tail : ∀ z v m a y t, CallAt instrs.lifting tid args F f site cont stack P z v m →
        (linuxUserVM image instrs.knows).step z (.reply a) = .next y [] → Running y tid t →
        bareSuffix S c tid n (acc ++ genericRecordReply z.machine (.reply a)) t) :
      GenericFirstCursor S c tid outer acc x

private theorem GenericFirstCursor.userRun {S : CallsSpec false} {c : S.Ctx} {tid outer x y src t n acc input}
    (noExit : ∀ u rs, ¬ S.exit c tid u rs)
    (ag : Agrees instrs.lifting x) (run : Running x tid (under t outer))
    (only : OnlyTask x.machine tid) (shift : Shifted src t) (suffix : bareSuffix S c tid n acc src)
    (locality : ExpiryLocal code src.cursor.body)
    (before : ∀ o, ¬ ReturnThread image outer o (under t outer))
    (go : (linuxUserVM image instrs.knows).step x (.run input) = .next y []) :
    GenericFirstCursor S c tid outer acc y := by
  have rel := running_relation ag run
  cases suffix with
  | stop final =>
    rcases final.returnOrStop with ⟨o, _, ret, _, _⟩ | ⟨_, rs, halt, _⟩
    · obtain ⟨o', ret'⟩ := shift.returned locality ret
      exact (before o' (ret_under_generic ret' outer)).elim
    · exact (noExit _ rs halt).elim
  | step inst tail =>
    obtain ⟨v, next, shift'⟩ := shift.next locality inst
    obtain ⟨z, physical, run', _⟩ := instrs.run_step (Thread.step_append_next next outer) ag run input
    rw [go] at physical; cases physical
    exact .user run' shift' tail
  | @call _ _ _ args k f F site cont stack P keep inst siteOk ready every tail =>
    have both := shift.under outer
    have next := both.syscall (both.boundary rel.boundary) (step_append_kernel inst outer) siteOk
    obtain ⟨z, physical, ag', phase, regs, pending, num, live⟩ := ag.run_call instrs run next siteOk input
    rw [go] at physical; cases physical
    exact .pending keep ⟨ag', pending, num, live, phase.onlyTask only, rel.store ▸ shift.ready keep ready, phase⟩ every tail

private theorem GenericFirstCursor.reply {S : CallsSpec false} {c : S.Ctx}
    {tid outer x y n acc args F f site cont stack P regs k a}
    (noExit : ∀ u rs, ¬ S.exit c tid u rs)
    (call : CallAt instrs.lifting tid args F f site cont (stack ++ outer) P x regs k)
    (every : ∀ z v m, CallAt instrs.lifting tid args F f site cont stack P z v m → ReplyEvery instrs.knows tid z)
    (tail : ∀ z v m a y t, CallAt instrs.lifting tid args F f site cont stack P z v m →
      (linuxUserVM image instrs.knows).step z (.reply a) = .next y [] → Running y tid t →
      bareSuffix S c tid n (acc ++ genericRecordReply z.machine (.reply a)) t)
    (resumes : ∃ u, Running y tid u)
    (go : (linuxUserVM image instrs.knows).step x (.reply a) = .next y []) :
    GenericFirstCursor S c tid outer (acc ++ genericRecordReply x.machine (.reply a)) y := by
  obtain ⟨z, machine, short⟩ := shortCall call
  rcases (every _ _ _ short).every a with reject | ⟨back, t, accepted, runs, only, _⟩
  · have bad := step_reject.mp reject
    rw [machine, (step_next go).1] at bad; contradiction
  obtain ⟨actual, running⟩ := resumes
  have more := tail _ _ _ _ _ _ short accepted runs
  have notSig : t.stack ≠ [.restorer, .signal (.block f site cont stack)] := by
    intro hsig
    have clean := callSteps_clean (floor := sizeOf ([] : List (Frame KernelData)))
      more (short.agrees.reply accepted) runs only (by
        intro _ last endAt marked
        rcases endAt.returnOrStop with ⟨_, _, ⟨_, _, _, stackEq, _⟩, _, _⟩ | ⟨_, rs, halt, _⟩
        · have lt := signalMarked_size marked
          rw [stackEq] at lt
          exact (Nat.lt_irrefl _) lt
        · exact (noExit _ rs halt).elim)
    have hle : sizeOf ([] : List (Frame KernelData)) ≤ sizeOf stack := by
      cases stack <;> simp_wf <;> omega
    exact clean (hsig ▸ handler_marked hle)
  have frames := settled_frames_either short.pending call.pending accepted go machine runs running notSig
  rw [frames] at running
  rw [machine] at more
  exact .user running (.start _) more

private theorem GenericFirstCursor.trigger {S : CallsSpec false} {c : S.Ctx} {tid outer acc x y file answers}
    (cursor : GenericFirstCursor S c tid outer acc x) (ag : Agrees instrs.lifting x)
    (go : (linuxUserVM image instrs.knows).step x (.trigger file answers) = .next y []) :
    GenericFirstCursor S c tid outer acc y := by
  rcases ag.trigger_every file answers with reject | ⟨_, st, dl, tm, found, target, armed, next, _⟩
  · rw [reject] at go; contradiction
  rw [next] at go; cases go
  cases cursor with
  | @user src t n run shift tail =>
    have store : t.cursor.store = x.machine.external := (running_relation ag run).store
    have actual := run.expired file st dl tm
    rw [← store] at actual
    exact .user (t := t.withStore _) actual (shift.afterTimer tm (store.symm ▸ found) target armed) tail
  | pending keeps call every tail =>
    exact .pending keeps (call.expired instrs keeps tm found target armed) every tail

private theorem GenericFirstCursor.step {S : CallsSpec false} {c : S.Ctx}
    {layout : AllocatorLayout instrs} {mayFault : Bool} {j : GenericInvocation layout mayFault}
    {tid outer x y d acc} (tidEq : j.tid = tid) (noExit : ∀ u rs, ¬ S.exit c tid u rs)
    (cursor : GenericFirstCursor S c tid outer acc x) (full : GenericWalkState j x)
    (loc : ∀ t, Running x tid t → ExpiryLocal code t.cursor.body)
    (before : ∀ input t o, d = .run input → Running x tid t → ¬ ReturnThread image outer o t)
    (go : (linuxUserVM image instrs.knows).step x d = .next y []) :
    GenericFirstCursor S c tid outer (replyAfter acc x.machine d) y := by
  obtain ⟨ag, only, facts⟩ := full.environment
  rw [tidEq] at only
  cases cursor with
  | @user src t n run shift tail =>
    have here := GenericFirstCursor.user run shift tail
    obtain ⟨task, found, user⟩ := run.user
    cases d with
    | run input =>
      have localSrc : ExpiryLocal code src.cursor.body := by
        have actualLoc := loc _ run
        obtain ⟨_, _, rfl⟩ := shift
        exact actualLoc
      exact GenericFirstCursor.userRun noExit ag run only shift tail localSrc (fun o => before input _ o rfl run) go
    | schedule u =>
      by_cases chosen : u = tid
      · subst u; rw [ag.schedule_current run.current found (.inl user)] at go; cases go; exact here
      · have absent : x.machine.external.task? u = none := by
          cases lookup : x.machine.external.task? u with
          | none => rfl
          | some v => exact (chosen (only _ _ lookup)).elim
        rw [vm_reject (engine_schedule_absent absent)] at go; contradiction
    | reply a => rw [vm_reject (engine_reply_user a run.current found user)] at go; contradiction
    | resume u a =>
      have reject := engine_resume_notBlocked (s := x.machine) (p := Machine.Profile.platform) u a (by
        intro task' looked e wait blocked
        obtain rfl := only u task' looked
        rw [found] at looked; cases looked; rw [user] at blocked; contradiction)
      rw [vm_reject reject] at go; contradiction
    | trigger f a => exact here.trigger ag go
    | reapExternal pid => rw [vm_reject (engine_reap_noExternalZombie pid facts.zombies)] at go; contradiction
    | network id event => rw [vm_reject (engine_network_absent id event (facts.socketAbsent id))] at go; contradiction
    | externalPipeEnd _ => exact (externalPipeEnd_ne_next go).elim
  | pending keeps call every tail =>
    rcases call.pending.any ag d with reject | ⟨rfl, same⟩ | ⟨a, rfl⟩ | ⟨f, a, rfl, _⟩ | ⟨pid, rfl, _⟩ | ⟨id, event, rfl, _⟩ |
      ⟨_, rfl, _⟩
    · rw [go] at reject; contradiction
    · rw [same] at go; cases go; exact .pending keeps call every tail
    · exact GenericFirstCursor.reply noExit call every tail (tidEq ▸ full.repliedRunning go) go
    · exact (GenericFirstCursor.pending keeps call every tail).trigger ag go
    · rw [vm_reject (engine_reap_noExternalZombie pid facts.zombies)] at go; contradiction
    · rw [vm_reject (engine_network_absent id event (facts.socketAbsent id))] at go; contradiction
    · exact (externalPipeEnd_ne_next go).elim

private theorem GenericFirstCursor.atRet {S : CallsSpec false} {c : S.Ctx} {tid outer acc x t o}
    (noExit : ∀ u rs, ¬ S.exit c tid u rs)
    (cursor : GenericFirstCursor S c tid outer acc x)
    (ag : Agrees instrs.lifting x) (run : Running x tid t) (ret : ReturnThread image outer o t)
    (loc : ExpiryLocal code t.cursor.body)
    (stable : ∀ (out : Output Value KernelData Reg.count) rs, ExpiryKeeps (fun k => S.post c { out with store := k } rs)) :
    S.post c o acc := by
  cases cursor with
  | pending _ call _ _ => cases call.pending.position.symm.trans run.position
  | @user source actual n running shift tail =>
    have eqn := running.position.symm.trans run.position
    cases eqn
    obtain ⟨F, found, last, frames, done_⟩ := ret
    have zero : actual.stack = [] := by
      have num := congrArg List.length frames
      simp only [under, Thread.withStack_stack, List.length_append] at num
      exact List.length_eq_zero_iff.mp (by omega)
    have bare : ReturnThread image [] o actual := ⟨F, found, last, zero, done_⟩
    have localSrc : ExpiryLocal code source.cursor.body := by obtain ⟨_, _, rfl⟩ := shift; exact loc
    cases tail with
    | stop final =>
      rcases final.returnOrStop with ⟨out, rs, native, post, observed⟩ | ⟨_, rs, exit, _⟩
      · obtain ⟨k, _, real, post'⟩ := shift.returnedPost localSrc native post (stable out rs)
        obtain ⟨_, _, _, _, returned⟩ := real
        have eqn := Transfer.returned.inj (returned.symm.trans done_)
        rw [← eqn]
        rw [observed, List.nil_append, record_observed]
        exact post'
      · exact (noExit _ _ exit).elim
    | step inst _ =>
      obtain ⟨_, go, _⟩ := shift.next localSrc inst
      rw [bare.step] at go
      contradiction
    | call _ _ inst siteOk _ _ _ =>
      have both := shift.under outer
      have go := both.syscall (both.boundary (running_relation ag running).boundary) (step_append_kernel inst outer) siteOk
      have whole := (ret_under_generic bare outer).step
      rw [whole] at go
      exact False.elim (Thread.ret_ne_kernel outer o go)

/-- First matching physical RET carries the exact native reply log and post
    for ANY registered closure and ANY returning `CallsSpec false` (no
    `HeapTrace` required). -/
theorem genericFirstRet_of_walk {layout : AllocatorLayout instrs} {l entry start stack f}
    {S : CallsSpec false} {c : S.Ctx} {args t}
    (contract : SatisfiesCalls image f S) (pre : S.pre c args start.machine.external)
    (enter : Thread.enterFn image f args start.machine.external stack = some t)
    (run : Running start l.tid t) (only : OnlyTask start.machine l.tid)
    (walk : GenericWalked layout l entry start stack)
    (noExit : ∀ u rs, ¬ S.exit c l.tid u rs)
    (stable : ∀ (o : Output Value KernelData Reg.count) rs, ExpiryKeeps (fun k => S.post c { o with store := k } rs)) :
    FirstRetPost l entry start stack S c := by
  have bare : Thread.enterFn image f args start.machine.external [] = some (t.withStack []) := by
    rw [Thread.enterFn_stack (stack := stack) [], enter]; rfl
  obtain ⟨n, native⟩ := contract.callSteps pre bare
  have tail : bareSuffix S c l.tid n [] (t.withStack []) :=
    native instrs.knows instrs.lifting l.tid run.current only _ genericRecordReply []
  have init : GenericFirstCursor S c l.tid stack [] start :=
    .user (by simpa [under, ← Thread.enterFn_stack_eq enter] using run) (.start _) tail
  have full := walk
  obtain ⟨_, j, tid, _, _, states⟩ := walk
  have collect {now x} (inside : AllocatorInterior l instrs entry start stack now x) :
      ∃ a, NativeReplies l entry now a ∧ GenericFirstCursor S c l.tid stack a x := by
    induction inside with
    | entryState _ _ => exact ⟨[], .start, init⟩
    | @step p x y d prior before go ih =>
      obtain ⟨a, record, cursor⟩ := ih
      have next := cursor.step tid noExit (states prior).1
        (fun u ru => full.runningLocal prior ru)
        (fun input u o eqn ru ret => before ⟨input, u, o, eqn, ru, ret⟩) go
      refine ⟨_, record.step d, ?_⟩
      rw [prior.physical.2]
      exact next
  intro now x acc u o inside log runs ret
  obtain ⟨a, rec_, cursor⟩ := collect inside
  obtain rfl := replies_unique rec_ log
  exact cursor.atRet noExit (states inside).1.agrees runs ret (full.runningLocal inside runs) stable

private theorem prefix_log_generic {l entry start stack now x}
    (inside : AllocatorInterior l instrs entry start stack now x) : ∃ acc, NativeReplies l entry now acc := by
  induction inside with
  | entryState _ _ => exact ⟨[], .start⟩
  | step _ _ _ ih => obtain ⟨a, h⟩ := ih; exact ⟨_, h.step _⟩

private theorem generic_shifted_suffix {layout : AllocatorLayout instrs}
    {S : CallsSpec false} {l c entry start stack} {Trace : List (KernelState × Decision) → Prop}
    {n acc source}
    (walk : GenericWalked layout l entry start stack)
    (firstPost : FirstRetPost l entry start stack S c)
    (noExit : ∀ u rs, ¬ S.exit c l.tid u rs)
    (stable : ∀ (o : Output Value KernelData Reg.count) rs, ExpiryKeeps (fun k => S.post c { o with store := k } rs))
    (reindex : ∀ o rs seen, S.post c o rs → Trace seen → S.post c o seen)
    (tail : CallSteps instrs.lifting l.tid ReplyHistory ExpiryKeeps (NativeEnd l instrs S c stack) n acc source) :
    ∀ {now x actual}, AllocatorInterior l instrs entry start stack now x →
      Shifted source actual → Agrees instrs.lifting x → Running x l.tid actual → Trace acc →
      CallSteps instrs.lifting l.tid ReplyHistory ExpiryKeeps (NativeEnd l instrs S c stack) n acc actual := by
  induction tail with
  | @stop n acc src endAt =>
    intro now x actual inside shift ag run _
    have loc := walk.runningLocal inside run
    have original : ExpiryLocal code src.cursor.body := by obtain ⟨_, _, rfl⟩ := shift; exact loc
    exact .stop (shift.nativeEnd original endAt noExit stable)
  | @step n acc src u inst more ih =>
    intro now x actual inside shift ag run seen
    by_cases returns : ∃ o, ReturnThread image stack o actual
    · obtain ⟨o, ret⟩ := returns
      obtain ⟨rs, log⟩ := prefix_log_generic inside
      exact .stop (CallsEnd.of_returnThread ret (reindex o rs acc (firstPost inside log run ret) seen)
        (by change acc = [] ++ callsObserved recordReply acc; rw [List.nil_append, record_observed]))
    · have loc := walk.runningLocal inside run
      have original : ExpiryLocal code src.cursor.body := by obtain ⟨_, _, rfl⟩ := shift; exact loc
      obtain ⟨u', next, shift'⟩ := shift.next original inst
      obtain ⟨y, go, runs, ag'⟩ := instrs.run_step next ag run {}
      have before : ¬ AllocatorRetDecision l stack x (.run {}) := by
        rintro ⟨_, t, o, _, running, ret⟩
        cases running.position.symm.trans run.position
        exact returns ⟨_, ret⟩
      exact .step next (ih (inside.step before go) shift' ag' runs seen)
  | call P keep inst siteOk ready every resume _ =>
    intro now x actual inside shift ag run _
    have next := shift.syscall (shift.boundary (running_relation ag run).boundary) inst siteOk
    exact .call P keep next siteOk (shift.ready keep ready) every resume

/-- Timer-expiry restart preserving the remaining productive step budget for
    any registered closure and any prefix-closed trace invariant `Trace`. -/
theorem genericRestartRunning_of_firstRet {layout : AllocatorLayout instrs}
    {S : CallsSpec false} {l c entry start stack} {Trace : List (KernelState × Decision) → Prop}
    (walk : GenericWalked layout l entry start stack)
    (firstPost : FirstRetPost l entry start stack S c)
    (tracePrefix : ∀ o a b, S.post c o (a ++ b) → Trace a)
    (noExit : ∀ u rs, ¬ S.exit c l.tid u rs)
    (stable : ∀ (o : Output Value KernelData Reg.count) rs, ExpiryKeeps (fun k => S.post c { o with store := k } rs))
    (reindex : ∀ o rs seen, S.post c o rs → Trace seen → S.post c o seen) :
    RestartsRunning l entry start stack S c := by
  intro now x y file answers n acc u inside ag run only tail go
  have seen : Trace acc := by
    obtain ⟨rest, final, stop⟩ := complete_prefix tail ag run only
    rcases stop.returnOrStop with ⟨o, rs, _, post, observed⟩ | ⟨_, rs, exit, _⟩
    · change acc ++ rest = [] ++ callsObserved recordReply rs at observed
      rw [List.nil_append, record_observed] at observed
      subst rs
      exact tracePrefix o acc rest post
    · exact (noExit _ _ exit).elim
  have after_ := inside.step (fun ⟨_, _, _, eqn, _⟩ => nomatch eqn) go
  rcases ag.trigger_every file answers with reject | ⟨_, st, dl, tm, found, target, armed, accepted, _⟩
  · rw [reject] at go; contradiction
  rw [accepted] at go; cases go
  have store := (running_relation ag run).store
  have shifted := (Shifted.start u).afterTimer tm (store.symm ▸ found) target armed
  rw [store] at shifted
  have agree := ag.expired file st dl tm
  have running := run.expired file st dl tm
  exact ⟨agree, running, onlyTask_expiredKernel only file st dl tm,
    generic_shifted_suffix walk firstPost noExit stable reindex tail after_ shifted agree running seen⟩

/-- Convenience specialization using the contract's own reply-prefix closure. -/
theorem genericRestartRunning_of_postPrefix {layout : AllocatorLayout instrs}
    {S : CallsSpec false} {l c entry start stack}
    (walk : GenericWalked layout l entry start stack)
    (firstPost : FirstRetPost l entry start stack S c)
    (noExit : ∀ u rs, ¬ S.exit c l.tid u rs)
    (stable : ∀ (o : Output Value KernelData Reg.count) rs, ExpiryKeeps (fun k => S.post c { o with store := k } rs))
    (reindex : ∀ o rs a b o', S.post c o rs → S.post c o' (a ++ b) → S.post c o a) :
    RestartsRunning l entry start stack S c :=
  genericRestartRunning_of_firstRet (Trace := fun a => ∃ o' b, S.post c o' (a ++ b))
    walk firstPost (fun o _ b h => ⟨o, b, h⟩) noExit stable
    (fun o rs seen hpost ⟨o', b, hpre⟩ => reindex o rs seen b o' hpost hpre)

/-- Bundled first-return postcondition and timer-expiry restart witnesses for
    any registered closure (lightweight counterpart of `RankedReturn` that does
    not import the `malloc`/`calloc`/`free` public contracts). -/
structure GenericRankedReturn (l : Launch) (entry : List Decision) (start : State image)
    (stack : List (Frame KernelData)) (S : CallsSpec false) (c : S.Ctx) : Prop where
  post : FirstRetPost l entry start stack S c
  expiry : RestartsCursor l entry start stack S c
  running : RestartsRunning l entry start stack S c

/-- Full `GenericRankedReturn` (`FirstRetPost`, `RestartsCursor`, and
    `RestartsRunning`) for any registered closure and returning contract. -/
theorem genericRankedReturn_of_walk {layout : AllocatorLayout instrs}
    {l entry start stack f} {S : CallsSpec false} {c : S.Ctx} {args t}
    {Trace : List (KernelState × Decision) → Prop}
    (contract : SatisfiesCalls image f S) (pre : S.pre c args start.machine.external)
    (enter : Thread.enterFn image f args start.machine.external stack = some t)
    (run : Running start l.tid t) (only : OnlyTask start.machine l.tid)
    (walk : GenericWalked layout l entry start stack)
    (tracePrefix : ∀ o a b, S.post c o (a ++ b) → Trace a)
    (noExit : ∀ u rs, ¬ S.exit c l.tid u rs)
    (stable : ∀ (o : Output Value KernelData Reg.count) rs, ExpiryKeeps (fun k => S.post c { o with store := k } rs))
    (reindex : ∀ o rs seen, S.post c o rs → Trace seen → S.post c o seen) :
    GenericRankedReturn l entry start stack S c := by
  have firstPost : FirstRetPost l entry start stack S c :=
    genericFirstRet_of_walk contract pre enter run only walk noExit stable
  have restart : RestartsRunning l entry start stack S c :=
    genericRestartRunning_of_firstRet walk firstPost tracePrefix noExit stable reindex
  exact ⟨firstPost, RestartsRunning.cursor restart, restart⟩

/-- Running-thread timer-expiry restart anchored to the prefix's exact
    `NativeReplies` log, so returning contracts whose postcondition constrains
    the exact syscall event list (`fopen`, `fclose`, `fread`, `fseek`, `ftell`)
    restart without requiring trace reindexing. -/
def RestartsRunningLogged (l : Launch) (entry : List Decision) (start : State image)
    (stack : List (Frame KernelData)) (S : CallsSpec false) (c : S.Ctx) : Prop :=
  ∀ {now x y file answers n acc u}, AllocatorInterior l instrs entry start stack now x →
    NativeReplies l entry now acc →
    Agrees instrs.lifting x → Running x l.tid u → OnlyTask x.machine l.tid →
    CallSteps instrs.lifting l.tid ReplyHistory ExpiryKeeps (NativeEnd l instrs S c stack) n acc u →
    (linuxUserVM image instrs.knows).step x (.trigger file answers) = .next y [] →
    Agrees instrs.lifting y ∧ Running y l.tid (u.withStore y.machine.external) ∧ OnlyTask y.machine l.tid ∧
      CallSteps instrs.lifting l.tid ReplyHistory ExpiryKeeps (NativeEnd l instrs S c stack) n acc
        (u.withStore y.machine.external)

private theorem generic_shifted_suffix_logged {layout : AllocatorLayout instrs}
    {S : CallsSpec false} {l c entry start stack} {n acc source}
    (walk : GenericWalked layout l entry start stack)
    (firstPost : FirstRetPost l entry start stack S c)
    (noExit : ∀ u rs, ¬ S.exit c l.tid u rs)
    (stable : ∀ (o : Output Value KernelData Reg.count) rs, ExpiryKeeps (fun k => S.post c { o with store := k } rs))
    (tail : CallSteps instrs.lifting l.tid ReplyHistory ExpiryKeeps (NativeEnd l instrs S c stack) n acc source) :
    ∀ {now x actual}, AllocatorInterior l instrs entry start stack now x →
      NativeReplies l entry now acc →
      Shifted source actual → Agrees instrs.lifting x → Running x l.tid actual →
      CallSteps instrs.lifting l.tid ReplyHistory ExpiryKeeps (NativeEnd l instrs S c stack) n acc actual := by
  induction tail with
  | @stop n acc src endAt =>
    intro now x actual inside _ shift ag run
    have loc := walk.runningLocal inside run
    have original : ExpiryLocal code src.cursor.body := by obtain ⟨_, _, rfl⟩ := shift; exact loc
    exact .stop (shift.nativeEnd original endAt noExit stable)
  | @step n acc src u inst more ih =>
    intro now x actual inside log shift ag run
    by_cases returns : ∃ o, ReturnThread image stack o actual
    · obtain ⟨o, ret⟩ := returns
      exact .stop (CallsEnd.of_returnThread ret (firstPost inside log run ret)
        (by change acc = [] ++ callsObserved recordReply acc; rw [List.nil_append, record_observed]))
    · have loc := walk.runningLocal inside run
      have original : ExpiryLocal code src.cursor.body := by obtain ⟨_, _, rfl⟩ := shift; exact loc
      obtain ⟨u', next, shift'⟩ := shift.next original inst
      obtain ⟨y, go, runs, ag'⟩ := instrs.run_step next ag run {}
      have before : ¬ AllocatorRetDecision l stack x (.run {}) := by
        rintro ⟨_, t, o, _, running, ret⟩
        cases running.position.symm.trans run.position
        exact returns ⟨_, ret⟩
      have log' : NativeReplies l entry (now ++ [.run {}]) acc := by
        simpa only [replyAfter] using log.step (.run {})
      exact .step next (ih (inside.step before go) log' shift' ag' runs)
  | call P keep inst siteOk ready every resume _ =>
    intro now x actual inside _ shift ag run
    have next := shift.syscall (shift.boundary (running_relation ag run).boundary) inst siteOk
    exact .call P keep next siteOk (shift.ready keep ready) every resume

/-- Log-anchored timer-expiry restart for any registered closure and any
    returning `CallsSpec false` whose postcondition is `ExpiryKeeps`. -/
theorem genericRestartRunningLogged_of_firstRet {layout : AllocatorLayout instrs}
    {S : CallsSpec false} {l c entry start stack}
    (walk : GenericWalked layout l entry start stack)
    (firstPost : FirstRetPost l entry start stack S c)
    (noExit : ∀ u rs, ¬ S.exit c l.tid u rs)
    (stable : ∀ (o : Output Value KernelData Reg.count) rs, ExpiryKeeps (fun k => S.post c { o with store := k } rs)) :
    RestartsRunningLogged l entry start stack S c := by
  intro now x y file answers n acc u inside log ag run only tail go
  have after_ := inside.step (fun ⟨_, _, _, eqn, _⟩ => nomatch eqn) go
  have logAfter : NativeReplies l entry (now ++ [.trigger file answers]) acc := by
    simpa only [replyAfter] using log.step (.trigger file answers)
  rcases ag.trigger_every file answers with reject | ⟨_, st, dl, tm, found, target, armed, accepted, _⟩
  · rw [reject] at go; contradiction
  rw [accepted] at go; cases go
  have store := (running_relation ag run).store
  have shifted := (Shifted.start u).afterTimer tm (store.symm ▸ found) target armed
  rw [store] at shifted
  have agree := ag.expired file st dl tm
  have running := run.expired file st dl tm
  exact ⟨agree, running, onlyTask_expiredKernel only file st dl tm,
    generic_shifted_suffix_logged walk firstPost noExit stable tail after_ logAfter shifted agree running⟩

/-- Bundled first-return postcondition and log-anchored timer-expiry restart
    (requires no trace reindexing). -/
structure GenericRankedReturnLogged (l : Launch) (entry : List Decision) (start : State image)
    (stack : List (Frame KernelData)) (S : CallsSpec false) (c : S.Ctx) : Prop where
  post : FirstRetPost l entry start stack S c
  running : RestartsRunningLogged l entry start stack S c

theorem GenericRankedReturn.toLogged {l entry start stack S c}
    (r : GenericRankedReturn l entry start stack S c) :
    GenericRankedReturnLogged l entry start stack S c :=
  ⟨r.post, fun inside _ ag run only tail go => r.running inside ag run only tail go⟩

/-- Full `GenericRankedReturnLogged` (`FirstRetPost` + `RestartsRunningLogged`)
    for any registered closure and returning contract whose postcondition is
    `ExpiryKeeps`. -/
theorem genericRankedReturnLogged_of_walk {layout : AllocatorLayout instrs}
    {l entry start stack f} {S : CallsSpec false} {c : S.Ctx} {args t}
    (contract : SatisfiesCalls image f S) (pre : S.pre c args start.machine.external)
    (enter : Thread.enterFn image f args start.machine.external stack = some t)
    (run : Running start l.tid t) (only : OnlyTask start.machine l.tid)
    (walk : GenericWalked layout l entry start stack)
    (noExit : ∀ u rs, ¬ S.exit c l.tid u rs)
    (stable : ∀ (o : Output Value KernelData Reg.count) rs, ExpiryKeeps (fun k => S.post c { o with store := k } rs)) :
    GenericRankedReturnLogged l entry start stack S c := by
  have firstPost : FirstRetPost l entry start stack S c :=
    genericFirstRet_of_walk contract pre enter run only walk noExit stable
  exact ⟨firstPost, genericRestartRunningLogged_of_firstRet walk firstPost noExit stable⟩

end ProvableZdr.Mallocng.ScratchDepth.Interior
