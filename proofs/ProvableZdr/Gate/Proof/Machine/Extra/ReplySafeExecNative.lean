import ProvableZdr.Gate.Proof.Machine.Extra.ReplySafeExecCommit

namespace ProvableZdr.Gate.Proof.Extra.KernelStop.ReplyCases.ExecStop
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs Syscalls
open Walk Execs Sub.ExecIsolation

def Dropped (cred : Credentials) : Prop :=
  cred.uid ≠ 0 ∧ cred.euid ≠ 0 ∧ cred.capabilities.bits = 0 ∧
    cred.permittedCapabilities.bits = 0 ∧ cred.ambientCapabilities.bits = 0

def LayoutCovered (k : KernelData) (t : Task) : Prop :=
  ∀ minor proc, Driver.validDynamicMinor minor = true →
    k.hostFacts.settings.configuration = .known (loaderConfig minor) → k.currentProcess? = some proc →
    (∀ choice : Loader.Choice, choice.Possible Llama2c.Deploy.program → ∀ reason,
      Loader.failure Llama2c.Deploy.program Llama2c.input (execLaunch k (loaderConfig minor) t proc) choice
        ≠ some (.unsupported reason)) ∧
    ∀ n, n ≤ 4096 → Loader.argumentCopyMayFail (execLaunch k (loaderConfig minor) t proc) n = false

/-! ## A walk of `Execve.execute` that classifies its stops -/

/-- Every stop of `op`, run from a context whose kernel is `k`, is quiet. -/
def ExecQuiet {α : Type} (k : KernelData) (op : SysM α) : Prop :=
  ∀ ⦃ctx : Context⦄ ⦃why : Stop⦄, ctx.kernel = k → op.run ctx = .error why → Boot.QuietStop why

/-- A step from kernel `k`: its stops are quiet, and a result satisfies `P` and ends at kernel `k'`. -/
def ExecStep {α : Type} (k k' : KernelData) (P : α → Prop) (op : SysM α) : Prop :=
  ∀ ⦃ctx : Context⦄, ctx.kernel = k →
    (∀ why, op.run ctx = .error why → Boot.QuietStop why) ∧
      ∀ v last, op.run ctx = .ok (v,last) → last.kernel = k' ∧ P v

namespace ExecStep

theorem of_run {α : Type} {k k' : KernelData} {op : SysM α} {v0 : α}
    (ran : ∀ ctx : Context, ctx.kernel = k → ∃ last, op.run ctx = .ok (v0,last) ∧ last.kernel = k') :
    ExecStep k k' (· = v0) op := by
  intro ctx at0
  obtain ⟨last,run,kept⟩ := ran ctx at0
  refine ⟨fun why bad => ?_, fun v last' ok => ?_⟩
  · rw [run] at bad; cases bad
  · rw [run] at ok
    obtain ⟨hv,hl⟩ := Prod.mk.inj (Except.ok.inj ok)
    rw [← hv, ← hl]
    exact ⟨kept,rfl⟩

theorem of_ok {α : Type} {k : KernelData} {op : SysM α}
    (ran : ∀ ctx : Context, ∃ v last, op.run ctx = .ok (v,last) ∧ last.kernel = ctx.kernel) :
    ExecStep k k (fun _ => True) op := by
  intro ctx at0
  obtain ⟨v,last,run,kept⟩ := ran ctx
  refine ⟨fun why bad => ?_, fun v' last' ok => ?_⟩
  · rw [run] at bad; cases bad
  · rw [run] at ok
    obtain ⟨-,hl⟩ := Prod.mk.inj (Except.ok.inj ok)
    rw [← hl]
    exact ⟨kept.trans at0,trivial⟩

theorem ret {α : Type} {k : KernelData} (x : α) : ExecStep k k (· = x) (pure x : SysM α) :=
  of_run fun ctx at0 => ⟨ctx,rfl,at0⟩

theorem task {k : KernelData} {t : Task} (held : k.currentTask? = some t) :
    ExecStep k k (· = t) getCurrentTask :=
  of_run fun ctx at0 => ⟨ctx,by simp [getCurrentTask,StateT.run_bind,at0,held] <;> rfl,at0⟩

theorem current {k : KernelData} {tid : Tid} (held : k.current = some tid) :
    ExecStep k k (· = tid) getCurrent :=
  of_run fun ctx at0 => ⟨ctx,by simp [getCurrent,StateT.run_bind,at0,held] <;> rfl,at0⟩

theorem process {k : KernelData} {p : Process} (held : k.currentProcess? = some p) :
    ExecStep k k (· = p) getProcess :=
  of_run fun ctx at0 => ⟨ctx,by simp [getProcess,StateT.run_bind,at0,held] <;> rfl,at0⟩

theorem space {k : KernelData} {sp : AddressSpace} (held : k.currentSpace? = some sp) :
    ExecStep k k (· = sp) getAddressSpace :=
  of_run fun ctx at0 => ⟨ctx,by simp [getAddressSpace,StateT.run_bind,at0,held] <;> rfl,at0⟩

theorem require {α : Type} {k : KernelData} {r : Recorded α} {v : α} {fact : MissingFact}
    (held : r = .known v) : ExecStep k k (· = v) (r.require fact) :=
  of_run fun ctx at0 => ⟨ctx,by rw [held]; rfl,at0⟩

theorem discarded {α : Type} {k : KernelData} {op : SysM α}
    (ran : ∀ ctx : Context, (Functor.discard op : SysM PUnit).run ctx = .ok ((),ctx)) :
    ExecStep k k (· = ()) (Functor.discard op : SysM PUnit) :=
  of_run fun ctx at0 => ⟨ctx,ran ctx,at0⟩

/-- A write of the caller's row. -/
theorem modify {k k' : KernelData} {tid : Tid} {old : Task} {g : Task → Task}
    (current : k.current = some tid) (found : k.task? tid = some old) (eq : k.setTask tid (g old) = k') :
    ExecStep k k' (· = ()) (modifyCurrentTask g) := by
  refine of_run fun ctx at0 => ⟨{ctx with kernel := ctx.kernel.setTask tid (g old)},?_,?_⟩
  · have cur : ctx.kernel.current = some tid := by rw [at0]; exact current
    have fnd : ctx.kernel.task? tid = some old := by rw [at0]; exact found
    simp [modifyCurrentTask,StateT.run_bind,getCurrent,getCurrentTask,KernelData.currentTask?,cur,fnd,
      StateT.run_get,modifyKernel,setKernel] <;> rfl
  · show ctx.kernel.setTask tid (g old) = k'
    rw [at0]; exact eq

/-- The RLIMIT_NPROC flag `execve` clears once the path is copied. -/
theorem clear {k : KernelData} {tid : Tid} {old : Task} (current : k.current = some tid)
    (found : k.task? tid = some old) :
    ExecStep k (k.setTask tid (LinuxLemmas.Execve.limitCleared old)) (· = ())
      (modifyCurrentTask (fun task => { task with credentials.processLimitFlag := .clear })) :=
  modify current found rfl

theorem choice {k : KernelData} (executable : Loader.Executable) :
    ExecStep k k (fun ch => ch.Possible executable) (Execve.Choice.read executable) := by
  intro ctx at0
  exact ⟨fun why bad => choiceQuiet bad, fun v last ok =>
    ⟨(LinuxLemmas.Execve.Reads.choice executable ok).trans at0, LinuxLemmas.Execve.Values.choice_possible ok⟩⟩

end ExecStep

namespace ExecQuiet

theorem bind {α β : Type} {k k' : KernelData} {P : α → Prop} {a : SysM α} {f : α → SysM β}
    (first : ExecStep k k' P a) (rest : ∀ v, P v → ExecQuiet k' (f v)) : ExecQuiet k (a >>= f) := by
  intro ctx why at0 bad
  obtain ⟨stops,oks⟩ := first at0
  rw [StateT.run_bind] at bad
  cases ran : a.run ctx with
  | error e =>
    rw [ran] at bad
    cases bad
    exact stops _ ran
  | ok pair =>
    obtain ⟨v,mid⟩ := pair
    rw [ran] at bad
    obtain ⟨km,pv⟩ := oks v mid ran
    exact rest v pv km bad

theorem bind_eq {α β : Type} {k k' : KernelData} {a : SysM α} {f : α → SysM β} (v0 : α)
    (first : ExecStep k k' (· = v0) a) (rest : ExecQuiet k' (f v0)) : ExecQuiet k (a >>= f) :=
  bind first (fun _ same => by subst same; exact rest)

/-- A step whose results run on to a tail that never stops. -/
theorem then_ret {α β : Type} {k : KernelData} {a : SysM α} {f : α → SysM β}
    (first : ExecQuiet k a) (rest : ∀ v k', ExecQuiet k' (f v)) : ExecQuiet k (a >>= f) := by
  intro ctx why at0 bad
  rw [StateT.run_bind] at bad
  cases ran : a.run ctx with
  | error e =>
    rw [ran] at bad
    cases bad
    exact first at0 ran
  | ok pair =>
    obtain ⟨v,mid⟩ := pair
    rw [ran] at bad
    exact rest v mid.kernel rfl bad

theorem ret {α : Type} {k : KernelData} (x : α) : ExecQuiet k (pure x : SysM α) := by
  intro ctx why _ bad; cases bad

theorem quiet {α : Type} {k : KernelData} {err : Stop} (q : Boot.QuietStop err) :
    ExecQuiet k (throw err : SysM α) := by
  intro ctx why _ bad; cases bad; exact q

theorem quiet_bind {α β : Type} {k : KernelData} {err : Stop} (q : Boot.QuietStop err) (f : α → SysM β) :
    ExecQuiet k ((throw err : SysM α) >>= f) := by
  intro ctx why _ bad; cases bad; exact q

theorem branch {α : Type} {k : KernelData} (c : Prop) [Decidable c] (yes no : SysM α)
    (left : c → ExecQuiet k yes) (right : ¬ c → ExecQuiet k no) : ExecQuiet k (if c then yes else no) := by
  split
  · exact left ‹_›
  · exact right ‹_›

/-- A test decided true or false. Tried before `execve_let`, it takes the arm through the join
point's `let`, so the arm runs the join point's body with its argument. -/
theorem branch_true {α : Type} {k : KernelData} {c : Prop} [Decidable c] {yes no : SysM α}
    (holds : c) (left : ExecQuiet k yes) : ExecQuiet k (if c then yes else no) := by
  rwa [if_pos holds]

theorem branch_false {α : Type} {k : KernelData} {c : Prop} [Decidable c] {yes no : SysM α}
    (fails : ¬ c) (right : ExecQuiet k no) : ExecQuiet k (if c then yes else no) := by
  rwa [if_neg fails]

theorem flag_possible {α : Type} {k : KernelData} {t : Task} (flag : t.credentials.processLimitFlag = .possible)
    {yes no : SysM α} (left : ExecQuiet k yes) :
    ExecQuiet k (if (t.credentials.processLimitFlag == .possible) = true then yes else no) :=
  branch_true (by rw [flag]; decide) left

theorem flag_clear {α : Type} {k : KernelData} {t : Task} (flag : t.credentials.processLimitFlag = .clear)
    {yes no : SysM α} (right : ExecQuiet k no) :
    ExecQuiet k (if (t.credentials.processLimitFlag == .possible) = true then yes else no) :=
  branch_false (by rw [flag]; decide) right

theorem share {α β : Type} {k : KernelData} {v : β → SysM α} {b : (β → SysM α) → SysM α}
    (each : ∀ y, ExecQuiet k (v y)) (body : ∀ j, (∀ y, ExecQuiet k (j y)) → ExecQuiet k (b j)) :
    ExecQuiet k (b v) :=
  body v each

theorem getContext {α : Type} {k : KernelData} (f : Context → SysM α)
    (rest : ∀ c : Context, c.kernel = k → ExecQuiet k (f c)) : ExecQuiet k (get >>= f) := by
  intro ctx why at0 bad
  rw [StateT.run_bind] at bad
  exact rest ctx at0 at0 bad

theorem refused {k : KernelData} (e : Nat) (m : String) :
    ExecQuiet k (LinuxLemmas.Execve.refuse (.refused e m)) := by
  intro ctx why _ bad; cases bad

/-- A loader failure that is neither unsupported nor fatal returns its errno. -/
theorem refuseSome {k : KernelData} {F : Option Loader.Failure} {reason : Loader.Failure}
    (no : ∀ m, F ≠ some (.unsupported m)) (heq : F = some reason)
    (notKilled : ∀ m, reason = .killed m → False) : ExecQuiet k (LinuxLemmas.Execve.refuse reason) := by
  intro ctx why _ bad
  cases reason with
  | refused e m => cases bad
  | unsupported m => exact absurd heq (no m)
  | killed m => exact (notKilled m rfl).elim

theorem complete {k : KernelData} {work : PendingExec}
    (never : ∀ c : Context, c.kernel = k → ∀ why, (Execve.complete work).run c ≠ .error why) :
    ExecQuiet k (Execve.complete work) := by
  intro c why at0 bad
  exact (never c at0 why bad).elim

end ExecQuiet

private theorem ifNext_run (err : Errno) (c : Context) : ∃ failed last,
    (readIfNext (.error err)).run c = .ok (failed,last) ∧ last.kernel = c.kernel := by
  unfold readIfNext peekAnswer?
  cases left : c.answers with
  | nil => exact ⟨false,c,by simp [StateT.run_bind,StateT.run_get,left] <;> rfl,rfl⟩
  | cons head tail =>
    by_cases same : head = .error err
    · subst head
      have read : readAnswer.run c = .ok (.error err,{c with answers := tail}) := by
        simp [readAnswer,StateT.run_get,StateT.run_bind,left,StateT.run_set] <;> rfl
      have skip : (discard readAnswer : SysM PUnit).run c = .ok (PUnit.unit,{c with answers := tail}) := by
        change (do let (_,next) ← readAnswer.run c; pure (PUnit.unit,next)) = _
        rw [read]; rfl
      exact ⟨true,{c with answers := tail},by
        simp only [StateT.run_bind,StateT.run_get,StateT.run_pure,pure_bind,left,List.head?_cons,
          bne_self_eq_false,Bool.false_eq_true,ite_false,↓reduceIte]
        first | (rw [skip]; rfl) | (simp only [StateT.run_bind,skip]; rfl),rfl⟩
    · exact ⟨false,c,by simp [StateT.run_bind,StateT.run_get,left,same] <;> rfl,rfl⟩

private theorem peek_run (ctx : Context) : ∃ v last,
    (peekError? : SysM (Option Errno)).run ctx = .ok (v,last) ∧ last.kernel = ctx.kernel := by
  rcases ctx with ⟨k,answers,evs,fg,cpu⟩
  cases answers with
  | nil => exact ⟨_,_,rfl,rfl⟩
  | cons a rest => cases a <;> exact ⟨_,_,rfl,rfl⟩

set_option hygiene false in
/-- A test of the walk below that its facts decide false. -/
local macro "native_false" : tactic => `(tactic| first
  | (simp only [modeOff,binfmt,noKvmT,uidT,euidT,effT,permT,ambT,membersT,LinuxLemmas.Execve.program_static,
      Option.isSome_none,Option.any_none,List.filter_cons,List.filter_nil,List.any_nil,bne_self_eq_false,
      beq_iff_eq,Bool.or_eq_true,Bool.and_false,Bool.false_and,Bool.or_false,Bool.false_or,Bool.not_true,
      Bool.false_eq_true,↓reduceIte,or_false,false_or,not_false_eq_true]; done)
  | fail "undecided")

set_option hygiene false in
/-- A test of the walk below that its facts decide true. -/
local macro "native_true" : tactic => `(tactic| first
  | (simp only [membersT,List.filter_cons,List.filter_nil,bne_self_eq_false,Bool.false_eq_true,↓reduceIte,
      List.isEmpty_nil]; done)
  | fail "undecided")

set_option hygiene false in
/-- One step of the walk of `Execve.execute` that classifies its stops. -/
local macro "native_step" : tactic => `(tactic| first
  | with_reducible exact ExecQuiet.ret _
  | with_reducible exact ExecQuiet.quiet (.environment _)
  | with_reducible exact ExecQuiet.quiet (.input _)
  | with_reducible exact ExecQuiet.quiet_bind (.environment _) _
  | with_reducible exact ExecQuiet.quiet_bind (.input _) _
  | with_reducible exact ExecQuiet.refused _ _
  | with_reducible exact ExecQuiet.then_ret (ExecQuiet.refused _ _) (fun _ _ => ExecQuiet.ret _)
  | with_reducible exact completeNever _
  | with_reducible exact ExecQuiet.then_ret (completeNever _) (fun _ _ => ExecQuiet.ret _)
  | execve_jp
  | with_reducible refine ExecQuiet.flag_possible flagEq ?_
  | with_reducible refine ExecQuiet.flag_clear flagEq ?_
  | with_reducible refine ExecQuiet.branch_false (by native_false) ?_
  | with_reducible refine ExecQuiet.branch_true (by native_true) ?_
  | execve_let
  | with_reducible refine ExecQuiet.bind_eq _ (ExecStep.task taskPre) ?_
  | with_reducible refine ExecQuiet.bind_eq _ (ExecStep.task taskPost) ?_
  | with_reducible refine ExecQuiet.bind_eq _ (ExecStep.current currentPost) ?_
  | with_reducible refine ExecQuiet.bind_eq _ (ExecStep.process procPost) ?_
  | with_reducible refine ExecQuiet.bind_eq _ (ExecStep.space space) ?_
  | with_reducible refine ExecQuiet.bind_eq _ (ExecStep.require conf) ?_
  | with_reducible refine ExecQuiet.bind_eq _ (ExecStep.require stackT) ?_
  | with_reducible refine ExecQuiet.bind_eq _ clearStep ?_
  | with_reducible refine ExecQuiet.bind_eq _ refreshStep ?_
  | with_reducible refine ExecQuiet.bind_eq _ checkStep ?_
  | with_reducible refine ExecQuiet.bind_eq _ (ExecStep.ret _) ?_
  | with_reducible refine ExecQuiet.bind (ExecStep.of_ok peek_run) (fun _ _ => ?_)
  | ((with_reducible refine ExecQuiet.bind (ExecStep.of_ok pathAllocation) (fun allocation _ => ?_));
      cases allocation)
  | with_reducible refine ExecQuiet.bind (ExecStep.of_ok (ifNext_run _)) (fun _ _ => ?_)
  | ((with_reducible refine ExecQuiet.bind openStep (fun _ opened => ?_));
      rcases opened with rfl | ⟨_,_,rfl⟩)
  | ((with_reducible refine ExecQuiet.bind (inputStep _ copyQuiet) (fun _ copied => ?_));
      rcases copied with rfl | rfl)
  | with_reducible refine ExecQuiet.bind (ExecStep.choice _) (fun _ possible => ?_)
  | refine ExecQuiet.bind_eq _ (ExecStep.discarded (fun _ => rfl)) ?_
  | ((with_reducible refine ExecQuiet.getContext _ (fun _ kernelHeld => ?_)); rw [kernelHeld])
  | rw [copiedPath]
  | rw [oom]
  | rw [atFile]
  | rw [decoded]
  | exact ExecQuiet.refuseSome (coveredHere _ possible) ‹_› ‹_›
  | exact ExecQuiet.then_ret (ExecQuiet.refuseSome (coveredHere _ possible) ‹_› ‹_›) (fun _ _ => ExecQuiet.ret _)
  | dsimp (config := { zeta := false }) only
  | with_reducible refine ExecQuiet.branch _ _ _ (fun _ => ?_) (fun _ => ?_)
  | split)

set_option maxHeartbeats 8000000 in
/-- Classification of every native stop at the saved exec call (lean-x86's `execve`):
the RLIMIT_NPROC refusal is an environment stop, malformed loader choices are input stops, every
other step returns or does not stop, and the image commit never stops. -/
theorem nativeQuiet {h s w tid answers why} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (call : KernelData.PendingSyscall s.external tid) (turn : engineTurn s (.reply answers) = false)
    (nr : Engine.syscallNumber call.entry.context = 59)
    (ids : Dropped call.task.credentials) (covered : LayoutCovered s.external call.task)
    (ctx : Context) (base : ctx.kernel = s.external)
    (bad : (Execve.execute (Engine.syscallArguments call.entry.context)).run ctx = .error why) :
    Boot.QuietStop why := by
  obtain ⟨sel,row,phase⟩ := pendingSyscall_lookup call
  obtain ⟨sp,space,copiedPath,checked,input⟩ := inputAt inv src call turn nr
  obtain ⟨minor,valid,conf⟩ := settingsAt inv src
  obtain ⟨proc,limit,group,stack⟩ := resourcesAt inv src call (loaderConfig minor)
  obtain ⟨contents,atFile,decoded⟩ := engineExecutable inv
  obtain ⟨coveredFailure,coveredCopy⟩ := covered minor proc valid conf group
  obtain ⟨uid,euid,eff,perm,amb⟩ := ids
  have task0 : s.external.currentTask? = some call.task := by simp [KernelData.currentTask?,sel,row]
  have grp0 : s.external.process? call.task.process = some proc := by
    simpa only [KernelData.currentProcess?,task0,Option.bind_some] using group
  have members := Procs.ExitGroupCall.members src.machine.procs.choose_spec.leaders row
  have noKvm : s.external.driverLeavesUnspecified (.execve call.task.space) = false := by
    simp [KernelData.driverLeavesUnspecified,src.machine.pid1.noKvm.vms]
  have oom : Files.copyPath sp s.external.backing (Engine.syscallArguments call.entry.context).arg1.toNat
      .outOfMemory = .error .outOfMemory := rfl
  have binfmt : (loaderConfig minor).host.binfmtMisc = false := rfl
  have modeOff : ((metadata .regular 0o555).mode &&& FileMode.S_ISUID != 0 ||
      (metadata .regular 0o555).mode &&& (FileMode.S_ISGID ||| FileMode.S_IXGRP) ==
        (FileMode.S_ISGID ||| FileMode.S_IXGRP)) = false := by decide +kernel
  have checkStep : ExecStep s.external s.external (· = ())
      (checkUserString (Engine.syscallArguments call.entry.context).arg1.toNat Files.pathMax) :=
    ExecStep.of_run fun c at0 => ⟨c,checked c at0,at0⟩
  -- The open, the argument copy and the commit, from the call's kernel or the cleared one.
  have opens {k : KernelData}
      (at_ : k = s.external ∨ k = s.external.setTask tid (LinuxLemmas.Execve.limitCleared call.task)) :
      ExecStep k k (fun r => r = .ok (⟨4,metadata .regular 0o555⟩ : Files.StatResult.FoundFile) ∨
          ∃ e m, r = .error (.refused e m))
        (ExceptT.run (LinuxLemmas.Execve.openExecutable enginePath none)) := by
    intro c at0
    obtain ⟨res,last,ran,kept,vals,fails⟩ := openAt inv src call nr c (by rw [at0]; exact at_)
    refine ⟨fun why bad => ?_, fun v last' ok => ?_⟩
    · cases ran.symm.trans bad
    · obtain ⟨hv,hl⟩ := Prod.mk.inj (Except.ok.inj (ran.symm.trans ok))
      rw [← hv, ← hl]
      refine ⟨kept.trans at0,?_⟩
      cases res with
      | ok f => exact .inl (congrArg Except.ok (vals f rfl))
      | error e =>
        obtain ⟨n,m,eq⟩ := fails e rfl
        exact .inr ⟨n,m,congrArg Except.error eq⟩
  have copies {k : KernelData}
      (at_ : k = s.external ∨ k = s.external.setTask tid (LinuxLemmas.Execve.limitCleared call.task))
      (lim : Nat) {mayFail : Nat → Bool} (quiet : ∀ n, n ≤ 4096 → mayFail n = false) :
      ExecStep k k (fun r => r = .error .E2BIG ∨ r = .ok Llama2c.input)
        (ExceptT.run (LinuxLemmas.Execve.input enginePath (Engine.syscallArguments call.entry.context).arg2.toNat
          (Engine.syscallArguments call.entry.context).arg3.toNat lim mayFail)) := by
    intro c at0
    obtain ⟨last,kept,res⟩ := input c (by rw [at0]; exact at_) lim mayFail
    have kept' : last.kernel = k := kept.trans at0
    rcases res with e2big | ⟨-,n,le,grows⟩ | loaded
    · refine ⟨fun why bad => ?_, fun v last' ok => ?_⟩
      · cases e2big.symm.trans bad
      · obtain ⟨hv,hl⟩ := Prod.mk.inj (Except.ok.inj (e2big.symm.trans ok))
        rw [← hv, ← hl]
        exact ⟨kept',.inl rfl⟩
    · rw [quiet n le] at grows; cases grows
    · refine ⟨fun why bad => ?_, fun v last' ok => ?_⟩
      · cases loaded.symm.trans bad
      · obtain ⟨hv,hl⟩ := Prod.mk.inj (Except.ok.inj (loaded.symm.trans ok))
        rw [← hv, ← hl]
        exact ⟨kept',.inr rfl⟩
  have completes {k : KernelData}
      (at_ : k = s.external ∨ k = s.external.setTask tid (LinuxLemmas.Execve.limitCleared call.task))
      (work : PendingExec) : ExecQuiet k (Execve.complete work) :=
    ExecQuiet.complete fun c held why => commitTotal inv src call nr work c (by rw [held]; exact at_) why
  have fresh : Rseq.scheduleRefresh call.task = call.task := VM.scheduleRefresh_eq
    (by rw [src.machine.childCalls.rseq tid call.task row,src.extra.prefixRest.noNotify tid call.task row]; rfl)
  cases flagEq : call.task.credentials.processLimitFlag with
  | possible =>
    -- The flag is cleared after the path copy: the rest runs from the cleared row.
    have taskPre := task0
    have taskPost : (s.external.setTask tid (LinuxLemmas.Execve.limitCleared call.task)).currentTask? =
        some (LinuxLemmas.Execve.limitCleared call.task) := by
      show (s.external.setTask tid (LinuxLemmas.Execve.limitCleared call.task)).current.bind
        (s.external.setTask tid (LinuxLemmas.Execve.limitCleared call.task)).task? = _
      rw [show (s.external.setTask tid (LinuxLemmas.Execve.limitCleared call.task)).current = some tid from sel,
        Option.bind_some,task?_setTask,if_pos rfl]
    have rowL : (s.external.setTask tid (LinuxLemmas.Execve.limitCleared call.task)).task? tid =
        some (LinuxLemmas.Execve.limitCleared call.task) := by
      rw [task?_setTask,if_pos rfl]
    have currentPost : (s.external.setTask tid (LinuxLemmas.Execve.limitCleared call.task)).current = some tid := sel
    have procPost : (s.external.setTask tid (LinuxLemmas.Execve.limitCleared call.task)).currentProcess? = some proc := by
      rw [KernelData.currentProcess?,taskPost,Option.bind_some]
      exact grp0
    have freshL : Rseq.scheduleRefresh (LinuxLemmas.Execve.limitCleared call.task) = LinuxLemmas.Execve.limitCleared call.task :=
      VM.scheduleRefresh_eq (by
        simp only [LinuxLemmas.Execve.limitCleared]
        rw [src.machine.childCalls.rseq tid call.task row,src.extra.prefixRest.noNotify tid call.task row]; rfl)
    have clearStep := ExecStep.clear sel row
    have refreshStep : ExecStep (s.external.setTask tid (LinuxLemmas.Execve.limitCleared call.task))
        (s.external.setTask tid (LinuxLemmas.Execve.limitCleared call.task)) (· = ())
        (modifyCurrentTask Rseq.scheduleRefresh) :=
      ExecStep.modify currentPost rowL (by rw [freshL]; exact setTask_of_found rowL)
    have openStep := opens (.inr rfl)
    have inputStep := copies (.inr rfl)
    have completeNever := completes (.inr rfl)
    have stackT : (LinuxLemmas.Execve.launchFor s.external (loaderConfig minor)
        (LinuxLemmas.Execve.limitCleared call.task) proc).keptStackLimit = .known limit := stack
    have copyQuiet : ∀ n, n ≤ 4096 → Loader.argumentCopyMayFail (LinuxLemmas.Execve.launchFor s.external
        (loaderConfig minor) (LinuxLemmas.Execve.limitCleared call.task) proc) n = false := coveredCopy
    have coveredHere : ∀ ch : Loader.Choice, ch.Possible Llama2c.Deploy.program → ∀ m,
        Loader.failure Llama2c.Deploy.program Llama2c.input (LinuxLemmas.Execve.launchFor s.external
          (loaderConfig minor) (LinuxLemmas.Execve.limitCleared call.task) proc) ch ≠ some (.unsupported m) :=
      coveredFailure
    have uidT : (LinuxLemmas.Execve.limitCleared call.task).credentials.uid ≠ 0 := uid
    have euidT : (LinuxLemmas.Execve.limitCleared call.task).credentials.euid ≠ 0 := euid
    have effT : (LinuxLemmas.Execve.limitCleared call.task).credentials.capabilities.bits = 0 := eff
    have permT : (LinuxLemmas.Execve.limitCleared call.task).credentials.permittedCapabilities.bits = 0 := perm
    have ambT : (LinuxLemmas.Execve.limitCleared call.task).credentials.ambientCapabilities.bits = 0 := amb
    have membersT : s.external.threadsInOrder (LinuxLemmas.Execve.limitCleared call.task).process =
        [(tid,call.task)] := members
    have noKvmT : s.external.driverLeavesUnspecified
        (.execve (LinuxLemmas.Execve.limitCleared call.task).space) = false := noKvm
    have walk : ExecQuiet s.external (Execve.execute (Engine.syscallArguments call.entry.context)) := by
      unfold Execve.execute
      repeat' native_step
    exact walk base bad
  | clear =>
    -- The flag is already clear: the call never writes the row before the rseq refresh.
    have taskPre := task0
    have taskPost := task0
    have currentPost := sel
    have procPost := group
    have refreshStep : ExecStep s.external s.external (· = ()) (modifyCurrentTask Rseq.scheduleRefresh) :=
      ExecStep.modify sel row (by rw [fresh]; exact setTask_of_found row)
    have openStep := opens (.inl rfl)
    have inputStep := copies (.inl rfl)
    have completeNever := completes (.inl rfl)
    have stackT : (LinuxLemmas.Execve.launchFor s.external (loaderConfig minor) call.task proc).keptStackLimit =
        .known limit := stack
    have copyQuiet : ∀ n, n ≤ 4096 → Loader.argumentCopyMayFail (LinuxLemmas.Execve.launchFor s.external
        (loaderConfig minor) call.task proc) n = false := coveredCopy
    have coveredHere : ∀ ch : Loader.Choice, ch.Possible Llama2c.Deploy.program → ∀ m,
        Loader.failure Llama2c.Deploy.program Llama2c.input (LinuxLemmas.Execve.launchFor s.external
          (loaderConfig minor) call.task proc) ch ≠ some (.unsupported m) :=
      coveredFailure
    have uidT := uid
    have euidT := euid
    have effT := eff
    have permT := perm
    have ambT := amb
    have membersT := members
    have noKvmT := noKvm
    have walk : ExecQuiet s.external (Execve.execute (Engine.syscallArguments call.entry.context)) := by
      unfold Execve.execute
      repeat' native_step
    exact walk base bad

theorem stoppedAt {h s w tid answers why} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (call : KernelData.PendingSyscall s.external tid) (pending : s.external.pendingSyscall? tid = some call)
    (turn : engineTurn s (.reply answers) = false) (nr : Engine.syscallNumber call.entry.context = 59)
    (ids : Dropped call.task.credentials) (covered : LayoutCovered s.external call.task)
    (bad : execute s.external 59 (Engine.syscallArguments call.entry.context) answers (Engine.cpuInfo P) = .error why) :
    Boot.QuietStop why :=
  dispatch inv src call pending turn nr (fun _ => nativeQuiet inv src call turn nr ids covered _ rfl) bad

end ProvableZdr.Gate.Proof.Extra.KernelStop.ReplyCases.ExecStop
