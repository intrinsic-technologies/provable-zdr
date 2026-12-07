import ProvableZdr.Llama2c.Musl.Stdio.LibrarySites
import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointNativeStack

namespace ProvableZdr.Llama2c.ReadCheckpoint.CheckpointNative
open X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Composition Composition.Concrete Composition.CallLegs Mallocng.ScratchDepth.Interior Img
open CheckpointLibraryPC (certificate)

abbrev Suffix {α : Type} (tid : Tid) (obs : KernelState → Decision → List α)
    (Q : List α → Thread KernelData → Prop) := CallSteps instrs.lifting tid obs ExpiryKeeps Q

/-- The active game retains its source cursor through timer deliveries. A pending
    call retains the native continuation for the actual accepted reply. -/
inductive Cursor {α : Type} (tid : Tid) (obs : KernelState → Decision → List α)
    (Q : List α → Thread KernelData → Prop) (x : State image) : Prop where
  | user {source actual n acc} (ag : Agrees instrs.lifting x) (run : Running x tid actual)
      (only : OnlyTask x.machine tid) (shift : Shifted source actual) (tail : Suffix tid obs Q n acc source)
  | pending {n acc args F f site cont stack P regs k} (keeps : ExpiryKeeps P)
      (call : CallAt instrs.lifting tid args F f site cont stack P x regs k)
      (reply : ∀ y r k', CallAt instrs.lifting tid args F f site cont stack P y r k' → ReplyEvery instrs.knows tid y)
      (tail : ∀ y r k' answers z u, CallAt instrs.lifting tid args F f site cont stack P y r k' →
        (linuxUserVM image instrs.knows).step y (.reply answers) = .next z [] → Running z tid u →
        Suffix tid obs Q n (acc ++ obs y.machine (.reply answers)) u)

theorem Cursor.agrees {α tid obs Q x} (h : Cursor (α := α) tid obs Q x) : Agrees instrs.lifting x := by
  cases h with
  | user ag _ _ _ _ => exact ag
  | pending _ call _ _ => exact call.agrees

theorem Cursor.only {α tid obs Q x} (h : Cursor (α := α) tid obs Q x) : OnlyTask x.machine tid := by
  cases h with
  | user _ _ one _ _ => exact one
  | pending _ call _ _ => exact call.alone

theorem Cursor.trigger {α tid obs Q x y file answers} (h : Cursor (α := α) tid obs Q x)
    (go : (linuxUserVM image instrs.knows).step x (.trigger file answers) = .next y []) : Cursor tid obs Q y := by
  rcases h.agrees.trigger_every file answers with reject | ⟨opened,st,dl,tm,found,target,armed,next,_⟩
  · rw [reject] at go; contradiction
  rw [next] at go; cases go
  cases h with
  | user ag run only shift tail =>
    have store := (running_relation ag run).store
    have run' := run.expired file st dl tm
    rw [←store] at run'
    exact .user (ag.expired file st dl tm) run' (onlyTask_expiredKernel only file st dl tm)
      (shift.afterTimer tm (store.symm ▸ found) target armed) tail
  | pending keeps call reply tail =>
    exact .pending keeps (call.expired instrs keeps tm found target armed) reply tail

private theorem callersSize {outer stack} (h : Callers certificate.Member outer stack) :
    sizeOf outer ≤ sizeOf stack := by
  induction h with
  | root => exact Nat.le_refl _
  | call _ _ ih => exact Nat.le_trans ih (by simp_wf)

/-- The syscall must land back in the saved call graph when the remaining native
    game returns over the same opaque caller stack. This also admits a syscall retry. -/
theorem replyLocation {α tid outer x y args F f site cont stack P regs k answers u n acc}
    {obs : KernelState → Decision → List α} {Q : List α → Thread KernelData → Prop}
    (loc : certificate.Location tid outer x)
    (call : CallAt instrs.lifting tid args F f site cont stack P x regs k)
    (go : (linuxUserVM image instrs.knows).step x (.reply answers) = .next y [])
    (run : Running y tid u) (only : OnlyTask y.machine tid) (tail : Suffix tid obs Q n acc u)
    (end_ : ∀ {a t}, Q a t → ∃ o, ReturnThread image outer o t) : certificate.Location tid outer y := by
  obtain ⟨member,frames⟩ := loc.suspended call.pending.position
  rcases replyLanding call.pending go run with ⟨b,_,en⟩ | signal
  · obtain ⟨_,_,_,_,rfl⟩ := Thread.enter_eq_some en
    exact .user run ⟨member,frames⟩
  · have clear := suffixClean (floor := sizeOf outer) tail (call.agrees.reply go) run only (by
      intro a t h marked
      obtain ⟨_,_,_,_,stackEq,_⟩ := end_ h
      have lt := markedSize marked
      rw [stackEq] at lt
      exact (Nat.lt_irrefl _) lt)
    exact (clear (signal ▸ handlerMarked (callersSize frames))).elim

abbrev LocalCursors := ∀ {t root s}, ThreadAt instrs root t s → certificate.Member t.fn → ExpiryLocal code t.cursor.body

private theorem quietDecision {l stop x y d} (F : CallerFrame l instrs stop) (held : F.holds x)
    (go : (linuxUserVM image instrs.knows).step x d = .next y [])
    (external : External d) (other : ∀ f a, d ≠ .trigger f a) : False := by
  rcases F.quiet held external with reject | ⟨f,a,_,eqn,_⟩
  · rw [vm_reject reject] at go; contradiction
  · exact other f a eqn

variable {α : Type} {l : Launch} {obs : KernelState → Decision → List α}
  {Q : List α → Thread KernelData → Prop} {outer : List (Frame KernelData)} {stop : KernelState → Prop}

private theorem userRun {x y n acc actual source input}
    (locality : LocalCursors)
    (end_ : ∀ {a t}, Q a t → ∃ o, ReturnThread image outer o t)
    (loc : certificate.Location l.tid outer x) (ag : Agrees instrs.lifting x)
    (run : Running x l.tid actual) (only : OnlyTask x.machine l.tid)
    (shift : Shifted source actual) (tail : Suffix l.tid obs Q n acc source)
    (before : ¬ AllocatorRetDecision l outer x (.run input))
    (go : (linuxUserVM image instrs.knows).step x (.run input) = .next y []) :
    Cursor l.tid obs Q y ∧ certificate.Location l.tid outer y := by
  have rel := running_relation ag run
  have orig := shift.boundary rel.boundary
  have member := (loc.running run).fn
  have srcMember : certificate.Member source.fn := by obtain ⟨_,_,rfl⟩ := shift; exact member
  have local_ := locality orig srcMember
  have within : ∀ o, ¬ ReturnThread image outer o actual := fun o ret => before ⟨_,_,o,rfl,run,ret⟩
  cases tail with
  | stop h =>
    obtain ⟨o,ret⟩ := end_ h
    obtain ⟨o',actualRet⟩ := shift.returned local_ ret
    exact (within o' actualRet).elim
  | step inst rest =>
    obtain ⟨u,next,shift'⟩ := shift.next local_ inst
    have where_ := CheckpointLibraryPC.runNext loc ag run within next go
    obtain ⟨z,step,run',agree⟩ := instrs.run_step next ag run input
    rw [go] at step; cases step
    have store := thread_step_store next
    rw [rel.store,(running_relation agree run').store] at store
    have one : OnlyTask y.machine l.tid := fun i k h => only i k (by rw [store] at h; exact h)
    exact ⟨.user agree run' one shift' rest,where_⟩
  | @call _ _ _ args k f F site cont stack P keep inst siteOk ready every rest =>
    have next := shift.syscall orig inst siteOk
    have where_ := CheckpointLibraryPC.runSyscall loc ag run next siteOk go
    obtain ⟨z,step,ag',phase,regs,pending,num,live⟩ := ag.run_call instrs run next siteOk input
    rw [go] at step; cases step
    have call : CallAt instrs.lifting l.tid args F f site cont stack P y regs x.machine.external :=
      ⟨ag',pending,num,live,phase.onlyTask only,rel.store ▸ shift.ready keep ready,phase⟩
    exact ⟨.pending keep call every rest,where_⟩

private theorem advance {x y d} (locality : LocalCursors)
    (end_ : ∀ {a t}, Q a t → ∃ o, ReturnThread image outer o t)
    (F : CallerFrame l instrs stop) (held : F.holds x)
    (cur : Cursor l.tid obs Q x) (loc : certificate.Location l.tid outer x)
    (before : ¬ AllocatorRetDecision l outer x d)
    (go : (linuxUserVM image instrs.knows).step x d = .next y []) :
    Cursor l.tid obs Q y ∧ certificate.Location l.tid outer y := by
  cases cur with
  | user ag run only shift tail =>
    have here := Cursor.user ag run only shift tail
    obtain ⟨task,found,user⟩ := run.user
    cases d with
    | run input => exact userRun locality end_ loc ag run only shift tail before go
    | trigger f a => exact ⟨here.trigger go,loc.trigger ag go⟩
    | schedule u =>
      by_cases same : u = l.tid
      · subst u; rw [ag.schedule_current run.current found (.inl user)] at go; cases go; exact ⟨here,loc⟩
      · have absent : x.machine.external.task? u = none := by
          cases lookup : x.machine.external.task? u with
          | none => rfl
          | some t => exact (same (only _ _ lookup)).elim
        rw [vm_reject (engine_schedule_absent absent)] at go; contradiction
    | reply a => rw [vm_reject (engine_reply_user a run.current found user)] at go; contradiction
    | resume u a =>
      have reject := engine_resume_notBlocked (s := x.machine) (p := Machine.Profile.platform) u a (by
        intro task' looked e wait blocked
        obtain rfl := only u task' looked
        rw [found] at looked; cases looked; rw [user] at blocked; contradiction)
      rw [vm_reject reject] at go; contradiction
    | reapExternal pid => exact (quietDecision F held go trivial (by rintro _ _ h; cases h)).elim
    | network id ev => exact (quietDecision F held go trivial (by rintro _ _ h; cases h)).elim
    | externalPipeEnd _ => exact (externalPipeEnd_ne_next go).elim
  | pending keeps call every rest =>
    have here := Cursor.pending keeps call every rest
    rcases call.pending.any call.agrees d with reject | ⟨_,same⟩ | ⟨a,rfl⟩ | ⟨f,a,rfl,_⟩ | ⟨pid,rfl,_⟩ | ⟨id,ev,rfl,_⟩ |
      ⟨_,rfl,_⟩
    · rw [go] at reject; contradiction
    · rw [same] at go; cases go; exact ⟨here,loc⟩
    · rcases (every _ _ _ call).every a with reject | ⟨z,u,step,run,only,_⟩
      · rw [go] at reject; contradiction
      rw [go] at step; cases step
      have more := rest _ _ _ a y u call go run
      exact ⟨.user (call.agrees.reply go) run only (.start _) more,replyLocation loc call go run only more end_⟩
    · exact ⟨here.trigger go,loc.trigger call.agrees go⟩
    · exact (quietDecision F held go trivial (by rintro _ _ h; cases h)).elim
    · exact (quietDecision F held go trivial (by rintro _ _ h; cases h)).elim
    · exact (externalPipeEnd_ne_next go).elim

/-- Locate every accepted prefix up to the invocation's first RET. The caller selects its physical stop. -/
theorem locationsBefore {entry start t n acc} (locality : LocalCursors)
    (F : CallerFrame l instrs stop) (held : F.holds start)
    (ag : Agrees instrs.lifting start) (run : Running start l.tid t) (only : OnlyTask start.machine l.tid)
    (outside : ∀ {x}, certificate.Location l.tid outer x → Agrees instrs.lifting x → ¬ stop x.machine)
    (loc : certificate.Location l.tid outer start)
    (game : Suffix l.tid obs Q n acc t) (end_ : ∀ {a t}, Q a t → ∃ o, ReturnThread image outer o t)
    {now x} (inside : AllocatorInterior l instrs entry start outer now x) :
    F.holds x ∧ Cursor l.tid obs Q x ∧ certificate.Location l.tid outer x := by
  induction inside with
  | entryState _ _ => exact ⟨held,.user ag run only (.start t) game,loc⟩
  | step prior before go ih =>
    obtain ⟨h,cur,at_⟩ := ih
    exact ⟨F.kept h (outside at_ cur.agrees) go,advance locality end_ F h cur at_ before go⟩

end ProvableZdr.Llama2c.ReadCheckpoint.CheckpointNative
