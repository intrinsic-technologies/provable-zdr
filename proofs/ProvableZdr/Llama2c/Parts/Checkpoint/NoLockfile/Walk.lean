import ProvableZdr.Llama2c.Parts.Checkpoint.NoLockfile.BlockClosure
import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointReadObligations
import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointNativeStack
import ProvableZdr.Mallocng.ScratchDepth.Interior.ShiftedCursor
import ProvableZdr.Mallocng.ScratchDepth.Interior.GenericWalk

/-! Prefix-then-closure interior walk proving `u.fn ≠ "__lockfile" ∧ u.fn ≠ "__unlockfile"`
    for every running interior state of an invocation whose unlocked prologue enters
    `safeBlock`. -/

namespace ProvableZdr.Llama2c.Parts.Checkpoint.NoLockfile

open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM
open ProvableZdr.Llama2c.Composition ProvableZdr.Llama2c.Composition.Concrete ProvableZdr.Llama2c.Composition.CallLegs
open ProvableZdr.Llama2c.Img
open ProvableZdr.Llama2c.ReadCheckpoint.CheckpointReadObligations
open ProvableZdr.Llama2c.ReadCheckpoint.CheckpointNative
open ProvableZdr.Mallocng.ScratchDepth.Interior

/-- Deterministic syscall-free prefix of non-lockfile, non-returning steps
    reaching a thread inside `InSafeBlock`. -/
inductive UnlockedPrefix (outer : List (Frame KernelData)) : Thread KernelData → Prop where
  | done {t} (safe : InSafeBlock outer t) : UnlockedPrefix outer t
  | step {t u}
      (noLock : t.fn ≠ "__lockfile" ∧ t.fn ≠ "__unlockfile")
      (loc : ExpiryLocal code t.cursor.body)
      (notRet : ∀ o, ¬ ReturnThread image outer o t)
      (next : t.step image = .next u)
      (rest : UnlockedPrefix outer u) : UnlockedPrefix outer t

theorem UnlockedPrefix.noLock {outer t} (h : UnlockedPrefix outer t) :
    t.fn ≠ "__lockfile" ∧ t.fn ≠ "__unlockfile" := by
  cases h with
  | done safe => exact safeBlock_noLock safe.safe
  | step nl _ _ _ _ => exact nl

private theorem shifted_inSafeBlock {outer source actual}
    (shift : Shifted source actual) (h : InSafeBlock outer source) : InSafeBlock outer actual := by
  obtain ⟨_, _, rfl⟩ := shift
  exact ⟨h.safe, h.callers⟩

private theorem callsEnd_return {mayFault : Bool} {S : CallsSpec mayFault} {c : S.Ctx}
    {tid : Tid} {outer : List (Frame KernelData)} {acc t}
    (noExit : ∀ u rs, ¬ S.exit c tid u rs)
    (noFault : mayFault = true → ∀ u rs, ¬ S.fault instrs.knows c tid u rs)
    (hEnd : CallsEnd (K := instrs.knows) image S c outer tid genericRecordReply [] acc t) :
    ∃ o, ReturnThread image outer o t := by
  cases mayFault with
  | false =>
    rcases hEnd with ⟨F, o, _, fn, last, stack, ret, _⟩ | ⟨_, rs, exit, _⟩
    · exact ⟨o, F, fn, last, stack, ret⟩
    · exact (noExit _ rs exit).elim
  | true =>
    rcases hEnd with (⟨F, o, _, fn, last, stack, ret, _⟩ | ⟨_, rs, exit, _⟩) | ⟨_, rs, fault, _⟩
    · exact ⟨o, F, fn, last, stack, ret⟩
    · exact (noExit _ rs exit).elim
    · exact (noFault rfl _ rs fault).elim

/-- Interior state invariant: either still executing the deterministic unlocked
    prefix, or inside the static `safeBlock` closure (running or pending a syscall). -/
inductive NoLockState {mayFault : Bool} (S : CallsSpec mayFault) (c : S.Ctx)
    (tid : Tid) (outer : List (Frame KernelData)) (x : LinuxUserProofs.VM.State image) : Prop where
  | prefixUser {source actual n acc}
      (ag : Agrees instrs.lifting x)
      (run : Running x tid actual)
      (only : OnlyTask x.machine tid)
      (facts : CallFacts x.machine.external)
      (shift : Shifted source actual)
      (pref : UnlockedPrefix outer source)
      (tail : CallSteps instrs.lifting tid genericRecordReply ExpiryKeeps
        (CallsEnd (K := instrs.knows) image S c outer tid genericRecordReply []) n acc source) :
      NoLockState S c tid outer x
  | safeUser {source actual n acc}
      (ag : Agrees instrs.lifting x)
      (run : Running x tid actual)
      (only : OnlyTask x.machine tid)
      (facts : CallFacts x.machine.external)
      (shift : Shifted source actual)
      (safe : InSafeBlock outer actual)
      (tail : CallSteps instrs.lifting tid genericRecordReply ExpiryKeeps
        (CallsEnd (K := instrs.knows) image S c outer tid genericRecordReply []) n acc source) :
      NoLockState S c tid outer x
  | safePending {n acc args F f site cont stack P regs k}
      (facts : CallFacts x.machine.external)
      (keeps : ExpiryKeeps P)
      (call : CallAt instrs.lifting tid args F f site cont stack P x regs k)
      (siteOk : safeBlock f site = true)
      (contOk : safeBlock f cont = true)
      (callers : FrameReach (fun g b => safeBlock g b = true) outer stack)
      (every : ∀ y r k', CallAt instrs.lifting tid args F f site cont stack P y r k' →
        ReplyEvery instrs.knows tid y)
      (tail : ∀ y r k' answers z u, CallAt instrs.lifting tid args F f site cont stack P y r k' →
        (linuxUserVM image instrs.knows).step y (.reply answers) = .next z [] → Running z tid u →
        CallSteps instrs.lifting tid genericRecordReply ExpiryKeeps
          (CallsEnd (K := instrs.knows) image S c outer tid genericRecordReply []) n
          (acc ++ genericRecordReply y.machine (.reply answers)) u) :
      NoLockState S c tid outer x

private theorem safeUserRun {mayFault : Bool} {S : CallsSpec mayFault} {c : S.Ctx}
    {l : Launch} {outer : List (Frame KernelData)} {x y : LinuxUserProofs.VM.State image}
    {source actual : Thread KernelData} {n acc input}
    (noExit : ∀ u rs, ¬ S.exit c l.tid u rs)
    (noFault : mayFault = true → ∀ u rs, ¬ S.fault instrs.knows c l.tid u rs)
    (ag : Agrees instrs.lifting x) (run : Running x l.tid actual) (only : OnlyTask x.machine l.tid)
    (facts : CallFacts x.machine.external) (shift : Shifted source actual)
    (safe : InSafeBlock outer actual)
    (tail : CallSteps instrs.lifting l.tid genericRecordReply ExpiryKeeps
      (CallsEnd (K := instrs.knows) image S c outer l.tid genericRecordReply []) n acc source)
    (beforeRet : ¬ AllocatorRetDecision l outer x (.run input))
    (go : (linuxUserVM image instrs.knows).step x (.run input) = .next y []) :
    NoLockState S c l.tid outer y := by
  have rel := running_relation ag run
  have orig := shift.boundary rel.boundary
  have safeSrc : safeBlock source.fn source.label = true := by
    obtain ⟨_, _, rfl⟩ := shift; exact safe.safe
  have loc := cursorLocal_of_safeBlock orig safeSrc
  cases tail with
  | stop hEnd =>
    obtain ⟨o, ret⟩ := callsEnd_return noExit noFault hEnd
    obtain ⟨o', actRet⟩ := shift.returned loc ret
    exact (beforeRet ⟨input, actual, o', rfl, run, actRet⟩).elim
  | step inst rest =>
    obtain ⟨actual', next, shift'⟩ := shift.next loc inst
    obtain ⟨z, fired, run', ag'⟩ := instrs.run_step next ag run input
    rw [go] at fired; cases fired
    have store := thread_step_store next
    rw [rel.store, (running_relation ag' run').store] at store
    have only' : OnlyTask y.machine l.tid := fun i k h => only i k (by rw [store] at h; exact h)
    have facts' := CallFacts.next facts ag run ag' run' next
    have safe' := safe.step rel.boundary (fun o ret => beforeRet ⟨input, actual, o, rfl, run, ret⟩) next
    exact .safeUser ag' run' only' facts' shift' safe' rest
  | call P keeps inst siteOk ready every rest =>
    have next := shift.syscall orig inst siteOk
    obtain ⟨siteOk', contOk', callers'⟩ := safe.syscall rel.boundary next
    obtain ⟨z, fired, ag', phase, regs, pending, num, live⟩ := ag.run_call instrs run next siteOk input
    rw [go] at fired; cases fired
    have callAt : CallAt instrs.lifting l.tid _ _ _ _ _ _ P y regs x.machine.external :=
      ⟨ag', pending, num, live, phase.onlyTask only, rel.store ▸ shift.ready keeps ready, phase⟩
    exact .safePending (facts.phase phase) keeps callAt siteOk' contOk' callers' every rest

private theorem userNonRunStep {l : Launch} {x y : LinuxUserProofs.VM.State image}
    {source actual : Thread KernelData} {d : Decision}
    (ag : Agrees instrs.lifting x) (run : Running x l.tid actual) (only : OnlyTask x.machine l.tid)
    (facts : CallFacts x.machine.external) (shift : Shifted source actual)
    (noRun : ∀ i, d ≠ .run i)
    (go : (linuxUserVM image instrs.knows).step x d = .next y []) :
    ∃ actual', Agrees instrs.lifting y ∧ Running y l.tid actual' ∧ OnlyTask y.machine l.tid ∧
      CallFacts y.machine.external ∧ Shifted source actual' ∧
      (∀ outer, InSafeBlock outer actual → InSafeBlock outer actual') := by
  obtain ⟨task, found, user⟩ := run.user
  cases d with
  | run i => exact (noRun i rfl).elim
  | trigger fl a =>
    rcases ag.trigger_every fl a with rej | ⟨opened, st, dl, tm, hfound, target, armed, next, _⟩
    · rw [rej] at go; contradiction
    rw [next] at go; cases go
    have store := (running_relation ag run).store
    have run' := run.expired fl st dl tm
    rw [← store] at run'
    refine ⟨_, ag.expired fl st dl tm, run', onlyTask_expiredKernel only fl st dl tm,
      facts.expiry fl st dl tm, shift.afterTimer tm (store.symm ▸ hfound) target armed, ?_⟩
    intro outer hsafe; exact ⟨hsafe.safe, hsafe.callers⟩
  | schedule u =>
    by_cases same : u = l.tid
    · subst u
      rw [ag.schedule_current run.current found (.inl user)] at go
      cases go
      exact ⟨actual, ag, run, only, facts, shift, fun _ h => h⟩
    · have absent : x.machine.external.task? u = none := by
        cases lookup : x.machine.external.task? u with
        | none => rfl
        | some t => exact (same (only _ _ lookup)).elim
      rw [vm_reject (engine_schedule_absent absent)] at go; contradiction
  | reply a =>
    rw [vm_reject (engine_reply_user a run.current found user)] at go; contradiction
  | resume u a =>
    have rej := engine_resume_notBlocked (s := x.machine) (p := Machine.Profile.platform) u a (by
      intro task' looked e wait blocked
      obtain rfl := only u task' looked
      rw [found] at looked; cases looked; rw [user] at blocked; contradiction)
    rw [vm_reject rej] at go; contradiction
  | reapExternal pid =>
    rw [vm_reject (engine_reap_noExternalZombie pid facts.zombies)] at go; contradiction
  | network id ev =>
    rw [vm_reject (engine_network_absent id ev (facts.socketAbsent id))] at go; contradiction
  | externalPipeEnd _ => exact (engine_externalPipeEnd_ne_next (step_next go).1).elim

private theorem noLockStep {mayFault : Bool} {S : CallsSpec mayFault} {c : S.Ctx}
    {l : Launch} {outer : List (Frame KernelData)} {x y : LinuxUserProofs.VM.State image} {d : Decision}
    (noExit : ∀ u rs, ¬ S.exit c l.tid u rs)
    (noFault : mayFault = true → ∀ u rs, ¬ S.fault instrs.knows c l.tid u rs)
    (replyOk : ∀ {n acc x' z g site cont stk regs answers u},
      Agrees instrs.lifting x' → PendingCall x' l.tid g site cont stk regs →
      CallFacts x'.machine.external →
      (linuxUserVM image instrs.knows).step x' (.reply answers) = .next z [] →
      Running z l.tid u → OnlyTask z.machine l.tid →
      CallSteps instrs.lifting l.tid genericRecordReply ExpiryKeeps
        (CallsEnd (K := instrs.knows) image S c outer l.tid genericRecordReply []) n
        (acc ++ genericRecordReply x'.machine (.reply answers)) u →
      CallFacts z.machine.external)
    (state : NoLockState S c l.tid outer x)
    (beforeRet : ¬ AllocatorRetDecision l outer x d)
    (go : (linuxUserVM image instrs.knows).step x d = .next y []) :
    NoLockState S c l.tid outer y := by
  cases state with
  | prefixUser ag run only facts shift pref tail =>
    cases d with
    | run input =>
      cases pref with
      | done hsafe =>
        exact safeUserRun noExit noFault ag run only facts shift
          (shifted_inSafeBlock shift hsafe) tail beforeRet go
      | step _ loc notRet hnext rest =>
        cases tail with
        | stop hEnd =>
          obtain ⟨o, ret⟩ := callsEnd_return noExit noFault hEnd
          exact (notRet o ret).elim
        | step inst tail' =>
          rw [hnext] at inst; cases inst
          obtain ⟨actual', next, shift'⟩ := shift.next loc hnext
          obtain ⟨z, fired, run', ag'⟩ := instrs.run_step next ag run input
          rw [go] at fired; cases fired
          have rel := running_relation ag run
          have store := thread_step_store next
          rw [rel.store, (running_relation ag' run').store] at store
          have only' : OnlyTask y.machine l.tid := fun i k h => only i k (by rw [store] at h; exact h)
          have facts' := CallFacts.next facts ag run ag' run' next
          exact .prefixUser ag' run' only' facts' shift' rest tail'
        | call _ _ inst _ _ _ _ =>
          rw [hnext] at inst; cases inst
    | _ =>
      obtain ⟨_, ag', run', only', facts', shift', _⟩ :=
        userNonRunStep ag run only facts shift (by intro i h; cases h) go
      exact .prefixUser ag' run' only' facts' shift' pref tail
  | safeUser ag run only facts shift safe tail =>
    cases d with
    | run input =>
      exact safeUserRun noExit noFault ag run only facts shift safe tail beforeRet go
    | _ =>
      obtain ⟨_, ag', run', only', facts', shift', keepSafe⟩ :=
        userNonRunStep ag run only facts shift (by intro i h; cases h) go
      exact .safeUser ag' run' only' facts' shift' (keepSafe outer safe) tail
  | safePending facts keeps call siteOk contOk callers every tail =>
    rcases call.pending.any call.agrees d with rej | ⟨_, same⟩ | ⟨a, rfl⟩ | ⟨fl, a, rfl, _⟩ | ⟨pid, rfl, _⟩ | ⟨id, ev, rfl, _⟩ |
        ⟨_, rfl, _⟩
    · rw [go] at rej; contradiction
    · rw [same] at go; cases go
      exact .safePending facts keeps call siteOk contOk callers every tail
    · rcases (every _ _ _ call).every a with rej | ⟨z, u, step, run, only, _⟩
      · rw [go] at rej; contradiction
      rw [go] at step; cases step
      have more := tail _ _ _ a y u call go run
      have facts' := replyOk call.agrees call.pending facts go run only more
      have ag' := call.agrees.reply go
      have safeU : InSafeBlock outer u := by
        rcases replyLanding call.pending go run with ⟨b, hb, en⟩ | hsig
        · obtain ⟨_, _, _, _, rfl⟩ := Thread.enter_eq_some en
          exact ⟨hb.elim (fun h => h ▸ contOk) (fun h => h ▸ siteOk), callers⟩
        · have clean := suffixClean (floor := sizeOf outer) more ag' run only (fun hEnd marked => by
            obtain ⟨_, _, _, _, stackEq, _⟩ := callsEnd_return noExit noFault hEnd
            have lt := markedSize marked
            rw [stackEq] at lt
            exact (Nat.lt_irrefl _) lt)
          exact (clean (hsig ▸ handlerMarked (frameReach_size_le callers))).elim
      exact .safeUser ag' run only facts' (.start u) safeU more
    · rcases call.agrees.trigger_every fl a with rej | ⟨_, st, dl, tm, hfound, target, armed, next, _⟩
      · rw [rej] at go; contradiction
      rw [next] at go; cases go
      exact .safePending (facts.expiry fl st dl tm) keeps
        (call.expired instrs keeps tm hfound target armed) siteOk contOk callers every tail
    · rw [vm_reject (engine_reap_noExternalZombie pid facts.zombies)] at go; contradiction
    · rw [vm_reject (engine_network_absent id ev (facts.socketAbsent id))] at go; contradiction
    · exact (engine_externalPipeEnd_ne_next (step_next go).1).elim

/-- Every running interior state of an admitted call with an `UnlockedPrefix`
    avoids `__lockfile` and `__unlockfile`. -/
theorem noLockOfPrefix
    {l : Launch} {f : Sym} {mayFault : Bool} {S : CallsSpec mayFault} {c : S.Ctx}
    {v : Regs} {ds : List Decision} {x : LinuxUserProofs.VM.State image}
    {t : Thread KernelData} {outer : List (Frame KernelData)}
    (contract : SatisfiesCalls image f S)
    (pre : S.pre c v x.machine.external)
    (noExit : ∀ u rs, ¬ S.exit c l.tid u rs)
    (noFault : mayFault = true → ∀ u rs, ¬ S.fault instrs.knows c l.tid u rs)
    (replyOk : ∀ {n acc y z g site cont stk regs answers u},
      Agrees instrs.lifting y → PendingCall y l.tid g site cont stk regs →
      CallFacts y.machine.external →
      (linuxUserVM image instrs.knows).step y (.reply answers) = .next z [] →
      Running z l.tid u → OnlyTask z.machine l.tid →
      CallSteps instrs.lifting l.tid genericRecordReply ExpiryKeeps
        (CallsEnd (K := instrs.knows) image S c outer l.tid genericRecordReply []) n
        (acc ++ genericRecordReply y.machine (.reply answers)) u →
      CallFacts z.machine.external)
    (entry : CallEntry l f v ds x t outer)
    (pref : UnlockedPrefix outer t) :
    ∀ {p y u}, AllocatorInterior l instrs ds x outer (ds ++ p) y → Running y l.tid u →
      u.fn ≠ "__lockfile" ∧ u.fn ≠ "__unlockfile" := by
  obtain ⟨n, hbud⟩ := contract (S.size c)
  obtain ⟨t', en, seg⟩ := hbud c v x.machine.external (Nat.le_refl _) pre outer
  cases Option.some.inj (en.symm.trans entry.enter)
  obtain ⟨_, prog, _, start_⟩ := seg instrs.knows instrs.lifting l.tid entry.running.current entry.only _ genericRecordReply []
  have game := prog.callSteps n [] t start_
  obtain ⟨_, _, one, _, _⟩ := entry.kernel.staged
  have facts0 : CallFacts x.machine.external :=
    ⟨entry.kernel.quiet.current, entry.kernel.noKvm, entry.kernel.socketAbsent, one.zombies⟩
  have init : NoLockState S c l.tid outer x :=
    .prefixUser entry.agrees entry.running entry.only facts0 (.start t) pref game
  have inv : ∀ {now y}, AllocatorInterior l instrs ds x outer now y → NoLockState S c l.tid outer y := by
    intro now y inside
    induction inside with
    | entryState => exact init
    | step _ beforeRet go ih => exact noLockStep noExit noFault replyOk ih beforeRet go
  intro p y u inside runU
  cases inv inside with
  | prefixUser _ run _ _ shift pref' _ =>
    have same := runU.thread_eq run
    subst same
    obtain ⟨_, _, rfl⟩ := shift
    exact pref'.noLock
  | safeUser _ run _ _ _ safe _ =>
    have same := runU.thread_eq run
    subst same
    exact safeBlock_noLock safe.safe
  | safePending _ _ call _ _ _ _ _ =>
    cases runU.position.symm.trans call.pending.position

end ProvableZdr.Llama2c.Parts.Checkpoint.NoLockfile
