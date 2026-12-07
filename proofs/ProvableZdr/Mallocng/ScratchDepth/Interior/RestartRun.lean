import ProvableZdr.Mallocng.ScratchDepth.Interior.FirstWalk

namespace ProvableZdr.Mallocng.ScratchDepth.Interior
open X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open ProvableZdr.Llama2c.Composition ProvableZdr.Llama2c.Composition.CallLegs ProvableZdr.Llama2c.Img

private theorem prefix_log {l entry start stack now x}
    (inside : AllocatorInterior l instrs entry start stack now x) : ∃ acc, NativeReplies l entry now acc := by
  induction inside with
  | entryState _ _ => exact ⟨[],.start⟩
  | step _ _ _ ih => obtain ⟨a,h⟩ := ih; exact ⟨_,h.step _⟩

private theorem cursor_trace {S : CallsSpec false} {l c stack selected rule n acc source x}
    (trace : ∀ o rs, S.post c o rs → HeapTrace selected rule rs) (noExit : ∀ u rs, ¬ S.exit c l.tid u rs)
    (tail : CallSteps instrs.lifting l.tid ReplyHistory ExpiryKeeps (NativeEnd l instrs S c stack) n acc source)
    (ag : Agrees instrs.lifting x) (run : Running x l.tid source) (only : OnlyTask x.machine l.tid) :
    HeapTrace selected rule acc := by
  obtain ⟨rest,final,stop⟩ := complete_prefix tail ag run only
  rcases stop.returnOrStop with ⟨o,rs,_,post,observed⟩ | ⟨_,rs,exit,_⟩
  · change acc ++ rest = [] ++ callsObserved recordReply rs at observed
    rw [List.nil_append,record_observed] at observed
    subst rs
    have all := trace _ _ post
    exact ⟨fun r mem => all.replies r (List.mem_append_left _ mem),fun r mem => all.allowed r (List.mem_append_left _ mem)⟩
  · exact (noExit _ _ exit).elim

/-- Native instructions replay at the expired store up to the next syscall or
    the matching physical RET. A syscall retains its own reply continuation. -/
private theorem shifted_suffix {S : CallsSpec false} {l c entry start stack selected rule n acc source}
    (walk : Walked l entry start stack) (firstPost : FirstRetPost l entry start stack S c)
    (noExit : ∀ u rs, ¬ S.exit c l.tid u rs)
    (stable : ∀ (o : Output Value KernelData Reg.count) rs, ExpiryKeeps (fun k => S.post c {o with store := k} rs))
    (reindex : ∀ o rs seen, S.post c o rs → HeapTrace selected rule seen → S.post c o seen)
    (tail : CallSteps instrs.lifting l.tid ReplyHistory ExpiryKeeps (NativeEnd l instrs S c stack) n acc source) :
    ∀ {now x actual}, AllocatorInterior l instrs entry start stack now x →
      Shifted source actual → Agrees instrs.lifting x → Running x l.tid actual → HeapTrace selected rule acc →
      CallSteps instrs.lifting l.tid ReplyHistory ExpiryKeeps (NativeEnd l instrs S c stack) n acc actual := by
  induction tail with
  | @stop n acc src endAt =>
    intro now x actual inside shift ag run _
    have loc := walk.runningLocal inside run
    have original : ExpiryLocal code src.cursor.body := by obtain ⟨_,_,rfl⟩ := shift; exact loc
    exact .stop (shift.nativeEnd original endAt noExit stable)
  | @step n acc src u inst more ih =>
    intro now x actual inside shift ag run seen
    by_cases returns : ∃ o, ReturnThread image stack o actual
    · obtain ⟨o,ret⟩ := returns
      obtain ⟨rs,log⟩ := prefix_log inside
      exact .stop (CallsEnd.of_returnThread ret (reindex o rs acc (firstPost inside log run ret) seen)
        (by change acc = [] ++ callsObserved recordReply acc; rw [List.nil_append,record_observed]))
    · have loc := walk.runningLocal inside run
      have original : ExpiryLocal code src.cursor.body := by obtain ⟨_,_,rfl⟩ := shift; exact loc
      obtain ⟨u',next,shift'⟩ := shift.next original inst
      obtain ⟨y,go,runs,ag'⟩ := instrs.run_step next ag run {}
      have before : ¬ AllocatorRetDecision l stack x (.run {}) := by
        rintro ⟨_,t,o,_,running,ret⟩
        cases running.position.symm.trans run.position
        exact returns ⟨_,ret⟩
      exact .step next (ih (inside.step before go) shift' ag' runs seen)
  | call P keep inst siteOk ready every resume _ =>
    intro now x actual inside shift ag run _
    have next := shift.syscall (shift.boundary (running_relation ag run).boundary) inst siteOk
    exact .call P keep next siteOk (shift.ready keep ready) every resume

/-- An accepted timer restarts the same native call cursor at the actual
    expired VM, for user, pending and final-return positions. -/
def RestartsCursor (l : Launch) (entry : List Decision) (start : State image) (stack : List (Frame KernelData))
    (S : CallsSpec false) (c : S.Ctx) : Prop :=
  ∀ {now x y file answers acc}, AllocatorInterior l instrs entry start stack now x →
    NativeCursor l instrs (NativeEnd l instrs S c stack) acc x →
    (linuxUserVM image instrs.knows).step x (.trigger file answers) = .next y [] →
    NativeCursor l instrs (NativeEnd l instrs S c stack) acc y

/-- The running case keeps the productive decision budget and identifies
    the actual refreshed thread in the successor VM. -/
def RestartsRunning (l : Launch) (entry : List Decision) (start : State image) (stack : List (Frame KernelData))
    (S : CallsSpec false) (c : S.Ctx) : Prop :=
  ∀ {now x y file answers n acc u}, AllocatorInterior l instrs entry start stack now x →
    Agrees instrs.lifting x → Running x l.tid u → OnlyTask x.machine l.tid →
    CallSteps instrs.lifting l.tid ReplyHistory ExpiryKeeps (NativeEnd l instrs S c stack) n acc u →
    (linuxUserVM image instrs.knows).step x (.trigger file answers) = .next y [] →
    Agrees instrs.lifting y ∧ Running y l.tid (u.withStore y.machine.external) ∧ OnlyTask y.machine l.tid ∧
      CallSteps instrs.lifting l.tid ReplyHistory ExpiryKeeps (NativeEnd l instrs S c stack) n acc
        (u.withStore y.machine.external)

theorem restartRunning_of_firstRet {S : CallsSpec false} {l c entry start stack selected rule}
    (walk : Walked l entry start stack) (firstPost : FirstRetPost l entry start stack S c)
    (trace : ∀ o rs, S.post c o rs → HeapTrace selected rule rs) (noExit : ∀ u rs, ¬ S.exit c l.tid u rs)
    (stable : ∀ (o : Output Value KernelData Reg.count) rs, ExpiryKeeps (fun k => S.post c {o with store := k} rs))
    (reindex : ∀ o rs seen, S.post c o rs → HeapTrace selected rule seen → S.post c o seen) :
    RestartsRunning l entry start stack S c := by
  intro now x y file answers n acc u inside ag run only tail go
  have seen := cursor_trace trace noExit tail ag run only
  have after_ := inside.step (fun ⟨_,_,_,eqn,_⟩ => nomatch eqn) go
  rcases ag.trigger_every file answers with reject | ⟨_,st,dl,tm,found,target,armed,accepted,_⟩
  · rw [reject] at go; contradiction
  rw [accepted] at go; cases go
  have store := (running_relation ag run).store
  have shifted := (Shifted.start u).afterTimer tm (store.symm ▸ found) target armed
  rw [store] at shifted
  have agree := ag.expired file st dl tm
  have running := run.expired file st dl tm
  exact ⟨agree,running,onlyTask_expiredKernel only file st dl tm,
    shifted_suffix walk firstPost noExit stable reindex tail after_ shifted agree running seen⟩

theorem RestartsRunning.cursor {S : CallsSpec false} {l c entry start stack}
    (restart : RestartsRunning l entry start stack S c) : RestartsCursor l entry start stack S c := by
  intro now x y file answers acc inside cursor go
  apply cursor.afterTrigger go
  intro n u ag run only tail
  obtain ⟨ag',run',only',tail'⟩ := restart inside ag run only tail go
  exact .running ag' run' only' tail'

theorem restart_of_firstRet {S : CallsSpec false} {l c entry start stack selected rule}
    (walk : Walked l entry start stack) (firstPost : FirstRetPost l entry start stack S c)
    (trace : ∀ o rs, S.post c o rs → HeapTrace selected rule rs) (noExit : ∀ u rs, ¬ S.exit c l.tid u rs)
    (stable : ∀ (o : Output Value KernelData Reg.count) rs, ExpiryKeeps (fun k => S.post c {o with store := k} rs))
    (reindex : ∀ o rs seen, S.post c o rs → HeapTrace selected rule seen → S.post c o seen) :
    RestartsCursor l entry start stack S c :=
  RestartsRunning.cursor (restartRunning_of_firstRet walk firstPost trace noExit stable reindex)

end ProvableZdr.Mallocng.ScratchDepth.Interior
