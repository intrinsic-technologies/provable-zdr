import ProvableZdr.Llama2c.MapWeights.KilledGame
import ProvableZdr.Llama2c.MapWeights.ImmediateStore
import ProvableZdr.Llama2c.MapWeights.TerminalExpiry
import ProvableZdr.Llama2c.BuildTokenizer.BuildNull
import ProvableZdr.Llama2c.BuildTokenizer.Machine.FaultTimers
import ProvableZdr.Llama2c.BuildTokenizer.Machine.ReadEntry
import ProvableZdr.Llama2c.BuildTokenizer.Machine.GuardSpan

/-! Generalized default-SIGSEGV store-fault exit for `build_tokenizer` (both the
NULL vocabulary-table store at `0x4044a4` in block 17 and NULL-destination
`fread` faults inside `NullRead`), plus the 3-step timer-aware span of block 17
when `tables.vocab = 0`. -/

namespace ProvableZdr.Llama2c.BuildTokenizer.Machine

open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Spec.Llama2c Composition Concrete CallLegs Llama2c.Main.BuildTokenizerSampler Llama2c.Main.Exit
open Mallocng ScratchDepth.Interior Img Llama2c.MapWeights.FaultExit
open Composition.CallLegs.LocalExpiry

set_option maxRecDepth 16000

private theorem timersAppend {a b c : KernelData} (first : TimersExpired a b) (last : TimersExpired b c) :
    TimersExpired a c := by
  induction first with
  | refl => exact last
  | expire tm found target armed _ ih => exact .expire tm found target armed (ih last)

/-- A represented failing store cursor whose fault certificate, site safety, and
    instruction decoding survive any number of timer expiries. -/
structure TokStoreCursor (l : Launch) (u : Thread KernelData) : Prop where
  cert : ∀ {t}, Shifted u t → Nonempty (StoreFaultThread instrs.knows image l.tid t)
  site : ∀ {y : State image} {t}, Agrees instrs.lifting y → Running y l.tid t → Shifted u t →
    SiteState l y.machine
  observed : ∀ {y : State image} {t}, Agrees instrs.lifting y → Running y l.tid t → Shifted u t →
    ∀ i, Observed l y.machine (.run i)

theorem TokStoreCursor.shifted {l u t} (h : TokStoreCursor l u) (hist : Shifted u t) :
    TokStoreCursor l t := by
  obtain ⟨k, pre, rfl⟩ := hist
  have trans {actual : Thread KernelData} (s : Shifted (u.withStore k) actual) : Shifted u actual := by
    obtain ⟨out, times, rfl⟩ := s
    exact ⟨out, timersAppend pre times, rfl⟩
  exact ⟨fun s => h.cert (trans s), fun ag run s => h.site ag run (trans s),
    fun ag run s => h.observed ag run (trans s)⟩

/-- Machine and kernel facts at a faulting store in `build_tokenizer` or its callees. -/
structure TokStoreState (l : Launch) (x : State image) : Prop where
  safe : Safe l.initial x.machine l.tid l.ports
  agree : Agrees instrs.lifting x
  only : OnlyTask x.machine l.tid
  quiet : Quiet x.machine.external
  process : ∀ t, x.machine.external.task? l.tid = some t → t.process = l.tid.toProcessId
  sockets : ∀ id, x.machine.external.socket? id = none
  cursor : ∃ u, Running x l.tid u ∧ TokStoreCursor l u

private theorem killedEvent {l : Launch} {pid : ProcessId} (owner : pid = l.tid.toProcessId) :
    ExitedAmong l.initial l.tid [.exit pid (.killed Signal.SIGSEGV true)] := by
  obtain ⟨program, choice, _, _, loaded⟩ := l.ok.loaded
  obtain ⟨interpreter, built⟩ := load_eq_build program input l.launch choice l.tid loaded
  obtain ⟨task, found, _, _, group, _⟩ := build_task program input l.launch choice l.tid interpreter
  rw [← built] at found
  refine ⟨task, _, [], found, .inr (.inr ⟨Signal.SIGSEGV, by decide, true, rfl⟩), by simp, ?_⟩
  simp only [List.nil_append, owner, group]

private inductive TokStoreRun (l : Launch) (x : State image) (i : StepInputs) : Prop where
  | exited {y es} (go : (linuxUserVM image instrs.knows).step x (.run i) = .next y es)
      (done_ : (Ladder.exitStatus? es).isSome = true) (events : ExitedAmong l.initial l.tid es)
      (safe : Safe l.initial y.machine l.tid l.ports)
      (count : armedCount y.machine.external = armedCount x.machine.external)
      (gone : ∀ id, y.machine.external.task? id = none)
  | staged {y es} (go : (linuxUserVM image instrs.knows).step x (.run i) = .next y es)
      (valid : (Ladder.exitStatus? es).isSome = false) (traps : Traps l.initial l.tid es)
      (live : stageLive l y.machine 4)
      (count : armedCount y.machine.external = armedCount x.machine.external)

private theorem TokStoreState.run {l x} (h : TokStoreState l x) (i : StepInputs) : TokStoreRun l x i := by
  obtain ⟨u, run, cert⟩ := h.cursor
  obtain ⟨f⟩ := cert.cert (.start _)
  have memory := (h.agree.running run).1
  have single := memory ▸ f.alone
  obtain ⟨task, found, user⟩ := run.user
  obtain rfl := Option.some.inj (found.symm.trans single.found)
  have quiet := (h.quiet _ _ single.found).signals
  have ev := killedEvent (l := l) (h.process f.task single.found)
  by_cases clear : f.task.clearChildTid = 0
  · obtain ⟨y, go, safe, count, gone⟩ := immediateStore h.agree run f h.safe user quiet clear i
    apply TokStoreRun.exited go rfl _ safe count gone
    obtain ⟨start, status, traps, found, allowed, kept, atEnd⟩ := ev
    refine ⟨start, status, .trap l.tid (pushTrapAt f.form.addr) :: traps, found, allowed, ?_, ?_⟩
    · intro e he
      rcases List.mem_cons.mp he with rfl | old
      · exact ⟨_, rfl⟩
      · exact kept _ old
    · exact congrArg (List.cons (.trap l.tid (pushTrapAt f.form.addr))) atEnd
  · obtain ⟨y, go, _, _, kernel, _, ag, _, staged⟩ := f.staged h.agree run clear i
    apply TokStoreRun.staged go rfl
    · obtain ⟨start, _, _, first, _⟩ := ev
      exact ⟨start, first, fun e he => ⟨_, List.mem_singleton.mp he⟩⟩
    · exact ⟨y, x.machine, f.task, f.proc, f.form.addr, .enter, rfl, ag,
        ⟨h.safe, single, user, quiet, h.sockets, ev⟩, staged, Nat.le_refl _⟩
    · rw [kernel]
      exact observedCount (observedAtStart user quiet)

private theorem TokStoreState.observed {l x} (h : TokStoreState l x) (i : StepInputs) :
    Observed l x.machine (.run i) := by
  obtain ⟨t, run, cert⟩ := h.cursor
  exact cert.observed h.agree run (.start _) i

private theorem TokStoreState.advance {l x} (h : TokStoreState l x) : Composition.Advance x.machine := by
  let i : StepInputs := {}
  cases h.run i with
  | exited go done_ _ _ _ =>
    exact ⟨[.run i], .inl (by simp only [Ladder.trace, (step_next go).1, done_, ite_true])⟩
  | staged go valid _ _ _ =>
    refine ⟨[.run i], .inr ⟨by simp only [Ladder.trace, (step_next go).1, valid, Bool.false_eq_true, ite_false], ?_⟩⟩
    decide

private theorem TokStoreState.other {l x} (h : TokStoreState l x) {d}
    (env : ∀ file a, d ≠ .trigger file a) (passive : NoOutsidePipeActions d) (notRun : ∀ i, d ≠ .run i) :
    Engine.step P x.machine d = .reject ∨
      (∃ t, d = .schedule t ∧ Engine.step P x.machine d = .next x.machine []) := by
  obtain ⟨t, run, cert⟩ := h.cursor
  obtain ⟨task, hit, user⟩ := run.user
  cases d with
  | schedule id =>
    by_cases same : id = l.tid
    · subst id
      exact .inr ⟨l.tid, rfl, (step_next (h.agree.schedule_current run.current hit (.inl user))).1⟩
    · apply Or.inl (engine_schedule_absent _)
      cases p : x.machine.external.task? id with
      | none => rfl
      | some task => exact (same (h.only id task p)).elim
  | reply a => exact .inl (engine_reply_user a run.current hit user)
  | resume id a =>
    apply Or.inl (engine_resume_notBlocked id a _)
    intro u found entry wait blocked
    obtain rfl := h.only id u found
    cases Option.some.inj (hit.symm.trans found)
    rw [user] at blocked; contradiction
  | reapExternal pid =>
    obtain ⟨f⟩ := cert.cert (.start _)
    have single := (h.agree.running run).1 ▸ f.alone
    exact .inl (engine_reap_noExternalZombie pid single.zombies)
  | network id ev => exact .inl (engine_network_absent id ev (h.sockets id))
  | trigger file a => exact (env file a rfl).elim
  | run i => exact (notRun i rfl).elim
  | externalPipeEnd _ => exact passive.elim

private theorem TokStoreState.expiry {l x k file answers} (h : TokStoreState l x)
    (accept : Engine.step P x.machine (.trigger file answers) = .next k []) :
    ∃ y, y.machine = k ∧ TokStoreState l y := by
  rcases h.agree.trigger_every file answers with rejected | ⟨timer, st, dl, tm, found, target, armed, go, _⟩
  · rw [step_reject.mp rejected] at accept; cases accept
  · rw [(step_next go).1] at accept; cases accept
    obtain ⟨u, run, cert⟩ := h.cursor
    refine ⟨_, rfl, safeAfterExpiry dl tm h.safe found target, h.agree.expired _ _ _ _,
      onlyTask_expiredKernel h.only _ _ _ _, h.quiet, h.process, h.sockets, _, run.expired _ _ _ _, ?_⟩
    have store := (h.agree.running run).1
    have sh := (Shifted.start u).afterTimer tm (by rw [store]; exact found) target armed
    rw [store] at sh
    exact cert.shifted sh

private def tokFaultLive (l : Launch) (s : KernelState) (n : Nat) : Prop :=
  stageLive l s n ∨ ∃ x : State image, x.machine = s ∧ TokStoreState l x ∧ 5 ≤ n

private def tokFaultInvariant (l : Launch) (stop : KernelState → Prop) : ExpiryInvariant l stop where
  live := tokFaultLive l
  facts := by
    rintro s n (stage | ⟨x, rfl, h, _⟩) before
    · exact (stagedInvariant l stop).facts stage before
    · obtain ⟨_, run, _⟩ := h.cursor
      exact StateFacts.of_running h.agree run
  turn := by
    rintro s n (stage | ⟨x, rfl, h, room⟩)
    · rcases (stagedInvariant l stop).turn stage with done_ | ⟨safe, advance, each⟩
      · exact .inl done_
      · refine .inr ⟨safe, advance, fun d env passive => ?_⟩
        have step := each d env passive
        by_cases external : RejectExternal d = true
        · simpa only [external, ite_true] using step
        · simp only [external, Bool.false_eq_true, ite_false] at step ⊢
          exact step.extend (extra := 0) (fun _ _ hs => .inl hs)
    · refine .inr ⟨h.safe, h.advance, fun d env passive => ?_⟩
      by_cases run : ∃ i, d = .run i
      · obtain ⟨i, rfl⟩ := run
        have obs := h.observed i
        cases h.run i with
        | exited go done_ events safe _ gone =>
          simp only [RejectExternal, Bool.false_eq_true, ite_false, Composition.Step, (step_next go).1, done_, ite_true]
          exact ⟨obs.1, obs.2, events, safe, Composition.PendingCallAllowed.of_absent (gone _)⟩
        | staged go valid traps stage _ =>
          simp only [RejectExternal, Bool.false_eq_true, ite_false, Composition.Step, (step_next go).1, valid]
          exact ⟨obs.1, obs.2, .inr traps, 4, .inl stage, by change 5 ≤ n; exact room⟩
      · rcases h.other env passive (fun i eq => run ⟨i, eq⟩) with reject | ⟨t, rfl, idle⟩
        · split <;> simp only [Composition.Step, reject]
        · simp only [RejectExternal, Bool.false_eq_true, ite_false, Composition.Step, idle, Ladder.exitStatus?,
            List.findSome?_nil, Option.isSome_none]
          exact ⟨by simp [Composition.callAt], by simp [Composition.decodeAt], .inl trivial, n,
            .inr ⟨x, rfl, h, room⟩, by simp [Ladder.productive]⟩
  count := by
    rintro s n d t es (stage | ⟨x, rfl, h, _⟩) env next
    · exact (stagedInvariant l stop).count stage env next
    · by_cases run : ∃ i, d = .run i
      · obtain ⟨i, rfl⟩ := run
        cases h.run i with
        | exited go _ _ _ count | staged go _ _ _ count =>
          rw [(step_next go).1] at next; cases next; exact Nat.le_of_eq count
      · rcases h.other env (noOutsidePipeActions_of_ne fun _ hid => by
            subst hid; exact engine_externalPipeEnd_ne_next next) (fun i eq => run ⟨i, eq⟩) with
          reject | ⟨_, rfl, idle⟩
        · rw [reject] at next; cases next
        · rw [idle] at next; cases next; exact Nat.le_refl _
  expiry := by
    rintro s n file answers t (stage | ⟨x, rfl, h, room⟩) next
    · exact .inl ((stagedInvariant l stop).expiry stage next)
    · obtain ⟨y, eq, point⟩ := h.expiry next
      exact .inr ⟨y, eq, point, room⟩

/-- From any certified faulting store, the SIGSEGV trap and staged cleanup finish
    with both the machine game and full site coverage. -/
theorem finishTokStore {l : Launch} {x : State image} (h : TokStoreState l x)
    (stop : KernelState → Prop) :
    ToCut l stop x.machine (5 + armedCount x.machine.external) ∧ SiteTrace l x.machine := by
  have atStore : tokFaultLive l x.machine 5 := .inr ⟨x, rfl, h, Nat.le_refl _⟩
  refine ⟨ExpiryContinuation.toCut ⟨tokFaultInvariant l stop, 5, atStore, Nat.le_refl _⟩, ?_⟩
  apply SiteTrace.ofExpiryInvariant (tokFaultInvariant l (fun _ => False)) _ atStore
  rintro _ _ (stage | ⟨y, rfl, point, _⟩)
  · exact stageSite stage
  · obtain ⟨t, run, cert⟩ := point.cursor
    exact cert.site point.agree run (.start _)

/-- Indexed continuation form of `finishTokStore` at prefix `ds`. -/
theorem finishTokStoreIndexed {l : Launch} {dest : Cut} {stop : KernelState → Prop}
    {ds : List Decision} {x : State image} (state : atPrefix l ds = x.machine)
    (h : TokStoreState l x) :
    IndexedToCut l dest stop ds x.machine (5 + armedCount x.machine.external) := by
  obtain ⟨game, sites⟩ := finishTokStore h stop
  exact ⟨game, fun tail valid => .inl ((state.symm ▸ sites).factAfter valid)⟩

/-! ### Converting `KernelFacts` to `FaultProcess` and `VectorNull.LowPages` -/

theorem kernelFacts_faultProcess {l : Launch} {s : KernelState}
    (kernel : KernelFacts l s) (cur : s.external.current = some l.tid) :
    Llama2c.BuildTokenizer.FaultProcess s.external l.tid := by
  obtain ⟨task, proc, a, groupExit, forced⟩ := kernel.staged
  refine ⟨task, proc, ⟨a.found, a.group, a.alone, a.robust, a.outsideInit, a.children,
    a.modeled, a.external, a.notifying, a.zombies⟩, groupExit, forced, ?_⟩
  intro lim hlim
  have curProc : s.external.currentProcess? = some proc := by
    simp [KernelData.currentProcess?, KernelData.currentTask?, cur, a.found, a.group]
  exact kernel.dataLimit.soft curProc hlim

theorem kernelFacts_lowPages {l : Launch} {s : KernelState} (kernel : KernelFacts l s) :
    Llama2c.BuildTokenizer.VectorNull.LowPages (Memory.space s.external) :=
  ⟨kernel.low.header, kernel.low.nonStack⟩

/-! ### Block 17 NULL vocabulary-table store fault (`0x4044a4`) -/

/-- Block 17 on a given store. -/
noncomputable abbrev tableFaultThread (v : Regs) (m : KernelData) : Thread KernelData :=
  Build.block 17 Fn.build_tokenizer.b17 v m entryStack

private theorem b17Len : ((Fn.build_tokenizer.ir place_build_tokenizer).counts 17).length = 6 := by
  decide +kernel

private theorem tableFaultInside {v m t j} (path : StepsN image j (tableFaultThread v m) t)
    (lt : j < 3) (apart : Basic.Space.FilesApart m) :
    t.fn = "build_tokenizer" ∧ ExpiryLocal code t.cursor.body ∧ Thread.pc image t ≠ some 0x4044a4 ∧
      Files m t.cursor.store := by
  have inside : (tableFaultThread v m).index + j <
      ((Fn.build_tokenizer.ir place_build_tokenizer).counts (tableFaultThread v m).label).length := by
    change 0 + j < ((Fn.build_tokenizer.ir place_build_tokenizer).counts 17).length
    rw [b17Len]; omega
  obtain ⟨fn, label, index, loc⟩ := localInsideBlock path Build.lookup inside (Locality.b17 _ _)
  have files := insideBlock path Build.lookup inside fieldBodies.2.2.2 ⟨apart, rfl, fun _ _ _ _ => rfl⟩
  refine ⟨fn, loc, ?_, files.2⟩
  rw [builderPc fn, label, index,
    show (tableFaultThread v m).label = 17 from rfl,
    show (tableFaultThread v m).index = 0 from rfl]
  have : j = 0 ∨ j = 1 ∨ j = 2 := by omega
  rcases this with rfl | rfl | rfl <;> decide +kernel

private theorem tableFaultEnd {v m t} (null : Llama2c.word v 14 = 0)
    (hole : (Memory.space m).mappingAt? 0 = none)
    (path : StepsN image 3 (tableFaultThread v m) t) :
    Thread.pc image t = some 0x4044a4 ∧ t.cursor.store = m ∧ t.step image = .stuck ∧
      Llama2c.BuildTokenizer.Represented.WordAt t 14 0 ∧ t.fn = "build_tokenizer" ∧
      t.label = 17 ∧ t.index = 3 ∧ ExpiryLocal code t.cursor.body := by
  obtain ⟨u, steps, pc, _, mem, r14, stuck, fn, label, index⟩ :=
    Build.tableStore v m entryStack null hole
  have rest := Musl.Fmt.Scan.stepsPrefix' path steps (Nat.le_refl _)
  simp only [Nat.sub_self] at rest
  cases rest
  have inside : (tableFaultThread v m).index + 3 <
      ((Fn.build_tokenizer.ir place_build_tokenizer).counts (tableFaultThread v m).label).length := by
    change 0 + 3 < ((Fn.build_tokenizer.ir place_build_tokenizer).counts 17).length
    rw [b17Len]; omega
  have loc := (localInsideBlock steps Build.lookup inside (Locality.b17 _ _)).2.2.2
  exact ⟨pc, mem, stuck, (Llama2c.BuildTokenizer.Represented.table fn label index r14 null (mem ▸ hole)).1,
    fn, label, index, loc⟩

private theorem tableFaultNext {v m t j} (null : Llama2c.word v 14 = 0)
    (hole : (Memory.space m).mappingAt? 0 = none)
    (path : StepsN image j (tableFaultThread v m) t) (lt : j < 3) :
    ∃ t', t.step image = .next t' := by
  obtain ⟨u, steps, _⟩ := Build.tableStore v m entryStack null hole
  exact firstInstruction (Musl.Fmt.Scan.stepsPrefix' path steps (by omega)) (by omega)

/-- A reached state of block 17's 3-instruction prefix before the null-table fault at `0x4044a4`. -/
def TableFaultPos (l : Launch) (start : List Decision) (x : State image) (v : Regs)
    (now : List Decision) (y : State image) : Prop :=
  (∃ p, now = start ++ p ∧ OutsidePrefix l start p) ∧ atPrefix l now = y.machine ∧
  ∃ k t j, TimersExpired x.machine.external k ∧ StepsN image j (tableFaultThread v k) t ∧ j ≤ 3 ∧
    AtThread l.tid y t ∧ OnlyTask y.machine l.tid

private theorem storedTableFault {v k t j} {y : State image} {tid}
    (path : StepsN image j (tableFaultThread v k) t) (active : AtThread tid y t) :
    y.machine.external = {k with backing := y.machine.external.backing} := by
  rw [← active.relation.store]
  exact stepsN_store path

private theorem timersSpace {a b : KernelData} (times : TimersExpired a b) :
    Memory.space b = Memory.space a := by
  have h := congrArg Memory.space (timers_rest times)
  exact h

private noncomputable def tableFaultSpan {l entry x v}
    (src : GuardSource l x) (null : Llama2c.word v 14 = 0)
    (hole : (Memory.space x.machine.external).mappingAt? 0 = none) (start : List Decision) :
    Span l instrs .tokenizerBack (RowStop l .tokenizer (atPrefix l entry)) 0x4044a4 where
  holds := TableFaultPos l start x v
  physical h := h.2.1
  safe h run away := by
    obtain ⟨_, _, k, t, j, times, path, le, active, _⟩ := h
    obtain rfl := runningUnique run active.running
    have lt : j < 3 := by
      rcases Nat.lt_or_ge j 3 with lt | ge
      · exact lt
      · obtain rfl : j = 3 := by omega
        have holeK : (Memory.space k).mappingAt? 0 = none := by
          rw [timersSpace times]; exact hole
        exact (away (tableFaultEnd null holeK path).1).elim
    have kernel := kernelRetimed src.kernel src.phys times
    have phys := PhysicalFacts.timers src.phys times
    have mem := storedTableFault path active
    obtain ⟨_, _, _, files⟩ := tableFaultInside path lt kernel.filesApart
    exact safeBacking phys.safe mem (by rw [← active.relation.store]; exact files.2.2)
  network h run away id event := by
    obtain ⟨_, _, k, t, j, times, path, le, active, _⟩ := h
    obtain rfl := runningUnique run active.running
    have kernel := kernelRetimed src.kernel src.phys times
    have mem := storedTableFault path active
    exact engine_network_absent id event (by rw [mem]; exact kernel.socketAbsent id)
  zombies h run away := by
    obtain ⟨_, _, k, t, j, times, path, le, active, _⟩ := h
    obtain rfl := runningUnique run active.running
    have kernel := kernelRetimed src.kernel src.phys times
    have mem := storedTableFault path active
    obtain ⟨_, _, staged, _, _⟩ := kernel.staged
    exact staged.zombies.of_processes (by rw [mem])
  sites h _ run away := by
    obtain ⟨_, state, k, t, j, times, path, le, active, _⟩ := h
    obtain rfl := runningUnique run active.running
    have lt : j < 3 := by
      rcases Nat.lt_or_ge j 3 with lt | ge
      · exact lt
      · obtain rfl : j = 3 := by omega
        have holeK : (Memory.space k).mappingAt? 0 = none := by
          rw [timersSpace times]; exact hole
        exact (away (tableFaultEnd null holeK path).1).elim
    have kernel := kernelRetimed src.kernel src.phys times
    exact builderSiteFacts active state.symm (tableFaultInside path lt kernel.filesApart).1
  boundary h done_ := by
    have rip : (Machine.ThreadContext.capture _).RIP = 0x401220 := done_.1.1.1.rip
    obtain ⟨_, state, k, t, j, times, path, le, active, _⟩ := h
    have fn : t.fn = "build_tokenizer" := by
      rcases Nat.lt_or_ge j 3 with lt | ge
      · exact (tableFaultInside path lt (kernelRetimed src.kernel src.phys times).filesApart).1
      · obtain rfl : j = 3 := by omega
        have holeK : (Memory.space k).mappingAt? 0 = none := by
          rw [timersSpace times]; exact hole
        exact (tableFaultEnd null holeK path).2.2.2.2.1
    exact (builderNotAtBack active state.symm fn (state ▸ rip)).elim
  keepRun := by
    intro now y z i u h _ run away go
    obtain ⟨⟨p, rfl, outside⟩, state, k, t, j, times, path, le, active, only⟩ := h
    obtain rfl := runningUnique run active.running
    have holeK : (Memory.space k).mappingAt? 0 = none := by
      rw [timersSpace times]; exact hole
    have lt : j < 3 := by
      rcases Nat.lt_or_ge j 3 with lt | ge
      · exact lt
      · obtain rfl : j = 3 := by omega
        exact (away (tableFaultEnd null holeK path).1).elim
    have kernel := kernelRetimed src.kernel src.phys times
    have fn := (tableFaultInside path lt kernel.filesApart).1
    obtain ⟨t', step⟩ := tableFaultNext null holeK path lt
    obtain ⟨after_, alone⟩ := active.afterRun only step go
    have away' := builderRequestNone active state.symm fn
    obtain ⟨outside', state'⟩ := outside.next (by rw [state]; exact (step_next go).1) (by rw [state]; exact away')
    exact ⟨⟨p ++ [.run i], by rw [List.append_assoc], outside'⟩, by rw [List.append_assoc]; exact state',
      k, t', j + 1, times, path.trans (.succ step (.zero _)), by omega, after_, alone⟩
  keepSchedule := by
    intro now y d u h _ run away go
    obtain ⟨⟨p, rfl, outside⟩, state, k, t, j, times, path, le, active, only⟩ := h
    obtain rfl := runningUnique run active.running
    have holeK : (Memory.space k).mappingAt? 0 = none := by
      rw [timersSpace times]; exact hole
    have lt : j < 3 := by
      rcases Nat.lt_or_ge j 3 with lt | ge
      · exact lt
      · obtain rfl : j = 3 := by omega
        exact (away (tableFaultEnd null holeK path).1).elim
    have fn := (tableFaultInside path lt (kernelRetimed src.kernel src.phys times).filesApart).1
    have away' := builderRequestNone active state.symm fn
    obtain ⟨outside', state'⟩ := outside.next (by rw [state]; exact (step_next go).1) (by rw [state]; exact away')
    exact ⟨⟨p ++ [.schedule d], by rw [List.append_assoc], outside'⟩, by rw [List.append_assoc]; exact state',
      k, u, j, times, path, by omega, active, only⟩
  keepTrigger := by
    intro now y z fl a u h _ run away go
    obtain ⟨⟨p, rfl, outside⟩, state, k, t, j, times, path, le, active, only⟩ := h
    obtain rfl := runningUnique run active.running
    have holeK : (Memory.space k).mappingAt? 0 = none := by
      rw [timersSpace times]; exact hole
    have lt : j < 3 := by
      rcases Nat.lt_or_ge j 3 with lt | ge
      · exact lt
      · obtain rfl : j = 3 := by omega
        exact (away (tableFaultEnd null holeK path).1).elim
    have apart := (kernelRetimed src.kernel src.phys times).filesApart
    have fn := (tableFaultInside path lt apart).1
    have away' := builderRequestNone active state.symm fn
    obtain ⟨outside', state'⟩ := outside.next (by rw [state]; exact (step_next go).1) (by rw [state]; exact away')
    rcases active.agrees.trigger_every fl a with no | ⟨opened, st, dl, tm, found, kind, armed, go', _⟩
    · rw [go] at no; cases no
    rw [go'] at go
    cases go
    have same : y.machine.external.openFiles = k.openFiles := by rw [storedTableFault path active]
    have path' := expiredPath path (fun pre short => (tableFaultInside pre (by omega) apart).2.1) fl st dl tm
    have runs : Running (expiredState y fl st dl tm) l.tid (u.withStore (expiredKernel u.cursor.store fl st dl tm)) := by
      rw [active.relation.store]; exact active.running.expired ..
    exact ⟨⟨p ++ [.trigger fl a], by rw [List.append_assoc], outside'⟩, by rw [List.append_assoc]; exact state',
      _, _, j, times.appendExpiry tm (same ▸ found) kind armed, path', by omega,
      ⟨active.agrees.expired fl st dl tm, runs⟩, onlyTask_expiredKernel only fl st dl tm⟩
  decode := by
    intro now y z i u h _ run away go
    obtain ⟨_, _, k, t, j, times, path, le, active, _⟩ := h
    obtain rfl := runningUnique run active.running
    have holeK : (Memory.space k).mappingAt? 0 = none := by
      rw [timersSpace times]; exact hole
    have lt : j < 3 := by
      rcases Nat.lt_or_ge j 3 with lt | ge
      · exact lt
      · obtain rfl : j = 3 := by omega
        exact (away (tableFaultEnd null holeK path).1).elim
    refine ⟨by simp [Composition.callAt], ?_⟩
    intro q member
    obtain rfl := List.mem_singleton.mp member
    exact builderDecoded active (tableFaultInside path lt (kernelRetimed src.kernel src.phys times).filesApart).1

/-- When `tables.vocab = 0` at block 17 (`word v 14 = 0`) and page 0 is unmapped,
    block 17 advances 3 instructions to `0x4044a4`, faults with SIGSEGV, and
    closes the row to `IndexedToCut`. -/
theorem tableFaultWalk {l entry start x v}
    (kernel : KernelFacts l x.machine) (phys : Calls.AllocatorReplies.PhysicalFacts l x.machine)
    (null : Llama2c.word v 14 = 0) (hole : (Memory.space x.machine.external).mappingAt? 0 = none)
    (ex : (Ladder.trace P l.initial start).ending = .exhausted) (state : atPrefix l start = x.machine)
    (ag : Agrees instrs.lifting x) (run : Running x l.tid (tableFaultThread v x.machine.external))
    (only : OnlyTask x.machine l.tid) :
    IndexedToCut l .tokenizerBack (RowStop l .tokenizer (atPrefix l entry)) start x.machine
      (8 + 2 * armedCount l.initial.external) := by
  have src : GuardSource l x := ⟨kernel, phys⟩
  obtain ⟨u0, steps0, pc0, _⟩ := Build.tableStore v x.machine.external entryStack null hole
  have held : TableFaultPos l start x v start x :=
    ⟨⟨[], by simp, OutsidePrefix.start ex⟩, state, x.machine.external, _, 0, .refl _, .zero _, by decide, ⟨ag, run⟩, only⟩
  have walk := Walk.ofSteps steps0 (fun pre short => (tableFaultInside pre short kernel.filesApart).2.1)
  have walked := (tableFaultSpan (entry := entry) src null hole start).indexedThen
    (b := 5 + armedCount l.initial.external)
    (fun {now y th} hpos agY runY onlyY pcY => by
      obtain ⟨_, stateY, k, t, j, times, path, le, activeY, onlyY'⟩ := hpos
      obtain rfl := runningUnique runY activeY.running
      have holeK : (Memory.space k).mappingAt? 0 = none := by
        rw [timersSpace times]; exact hole
      rcases Nat.lt_or_ge j 3 with lt | ge
      · exact ((tableFaultInside path lt (kernelRetimed kernel phys times).filesApart).2.2.1 pcY).elim
      obtain rfl : j = 3 := by omega
      obtain ⟨pcT, memT, stuckT, r14T, fnT, labelT, indexT, locT⟩ := tableFaultEnd null holeK path
      have storeY : y.machine.external = k := activeY.relation.store.symm.trans memT
      have kernelY : KernelFacts l y.machine := (kernelRetimed kernel phys times).sameStore storeY
      have physY : Calls.AllocatorReplies.PhysicalFacts l y.machine :=
        (PhysicalFacts.timers phys times).backing (by rw [storeY]) ⟨by rw [storeY], fun _ _ _ _ => by rw [storeY]⟩
          (by rw [storeY]; exact (PhysicalFacts.timers phys times).space.allocated)
          (by rw [storeY]; exact (PhysicalFacts.timers phys times).apart)
      have curT : th.cursor.store.current = some l.tid := by
        rw [activeY.relation.store]; exact runY.current
      have onlyT : ∀ id u, th.cursor.store.task? id = some u → id = l.tid := by
        rw [activeY.relation.store]; exact onlyY
      have fpT : Llama2c.BuildTokenizer.FaultProcess th.cursor.store l.tid := by
        rw [activeY.relation.store]; exact kernelFacts_faultProcess kernelY runY.current
      have lowT : Llama2c.BuildTokenizer.VectorNull.LowPages (Memory.space th.cursor.store) := by
        rw [activeY.relation.store]; exact kernelFacts_lowPages kernelY
      have cursor : TokStoreCursor l th := by
        refine ⟨?_, ?_, ?_⟩
        · rintro _ ⟨k', times', rfl⟩
          have spaceEq : Memory.space k' = Memory.space th.cursor.store := timersSpace times'
          have hole' : (Memory.space k').mappingAt? 0 = none := spaceEq ▸ memT ▸ holeK
          have stuck' : (th.withStore k').step image = .stuck :=
            Llama2c.MapWeights.stuckInsideExpiry th (fnT ▸ Build.lookup)
              (by rw [labelT, indexT, b17Len]; decide) locT stuckT times'
          have cur' : CallsTaskEntry k' l.tid :=
            (show CallsTaskEntry th.cursor.store l.tid from ⟨curT, onlyT⟩).of_tasks
              (by have h := congrArg KernelData.current (timers_rest times'); exact h)
              (by have h := congrArg KernelData.tasks (timers_rest times'); exact h)
          have fp' : Llama2c.BuildTokenizer.FaultProcess k' l.tid := fpT.afterTimers times'
          have low' : Llama2c.BuildTokenizer.VectorNull.LowPages (Memory.space k') := spaceEq ▸ lowT
          have r14' : Llama2c.BuildTokenizer.Represented.WordAt (th.withStore k') 14 0 := r14T
          exact Build.tableCertificate pcT r14' stuck' hole' cur' fp' low'
        · intro z t' agZ runZ sh
          obtain ⟨k', _, rfl⟩ := sh
          exact SiteState.ofPC 0x4044a4 (ripOfPc agZ runZ pcT) (by decide)
        · intro z t' agZ runZ sh i
          obtain ⟨k', _, rfl⟩ := sh
          refine ⟨by simp [Composition.callAt], fun q hq => ?_⟩
          obtain rfl := List.mem_singleton.mp hq
          exact builderDecoded ⟨agZ, runZ⟩ fnT
      have st : TokStoreState l y :=
        ⟨physY.safe, agY, onlyY, kernelY.quiet, kernelY.taskProcess, kernelY.socketAbsent, ⟨th, runY, cursor⟩⟩
      exact indexedToCutWeaken (finishTokStoreIndexed stateY st) (by have := kernelY.armedBound; omega))
    _ ⟨_, _, held, ag, run, only, walk, pc0⟩ (Nat.le_refl _)
  exact indexedToCutWeaken walked (by have := kernel.armedBound; omega)

end ProvableZdr.Llama2c.BuildTokenizer.Machine
