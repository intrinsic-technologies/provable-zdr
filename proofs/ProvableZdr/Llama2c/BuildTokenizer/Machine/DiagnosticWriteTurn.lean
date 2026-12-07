import ProvableZdr.Llama2c.BuildTokenizer.Machine.DiagnosticEndpoints
import ProvableZdr.Llama2c.Main.Exit.BlockList
import ProvableZdr.Llama2c.Main.Exit.Ready
import ProvableZdr.Llama2c.Main.Exit.StreamSpan
import ProvableZdr.Llama2c.Main.Exit.StreamCall
import ProvableZdr.Llama2c.Musl.Stdio.PipeWrite.Callback
import ProvableZdr.Llama2c.Pipe.Device

/-! Shared reflection helpers for the tokenizer's two fatal stderr diagnostics
(`ShortReadExit` from block 22 and `FailedOpenExit` from block 24).

* `DiagnosticFinishAt` parameterizes `DiagnosticFinish` by its instruction
  budget (the original `DiagnosticFinish` is `DiagnosticFinishAt 165`, which
  holds at blocks 23 and 25 after the diagnostic returns).
* `Span.toCutTimers` reflects a native `Span` into `ExitPath` while threading
  `TimersExpired` to the endpoint store.
* `streamCallTimers` reflects the physical `syscall` instruction at
  `__stdio_write` b11 while recording pre-syscall expiries and the entry
  `PhaseChanged`.
* `stderrWritePending` reflects the pending fd-2 `writev` reply via
  `PipeWrite.callback` and `PipeWrite.diagnosticTurn` into `ExitPath`. -/

namespace ProvableZdr.Llama2c.BuildTokenizer.Machine

open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserPrelude LinuxUser.Syscalls LinuxUserProofs LinuxUserProofs.VM
open Img Musl.Stdio PipeWrite Spec Spec.Llama2c Composition Composition.CallLegs Llama2c.Main.Exit

set_option maxRecDepth 22000
set_option maxHeartbeats 1600000

/-- Generalized diagnostic finish with an explicit instruction budget before
    armed-timer expiries. `DiagnosticFinish` is `DiagnosticFinishAt 165`. -/
def DiagnosticFinishAt (budget : Nat) (l : Launch) (ds : List Decision) (entry now : KernelState) : Prop :=
  IndexedToCut l .tokenizerBack (Back Concrete.carry l .tokenizer entry) ds now (budget + armedCount now.external) ∧
  ∀ tail, let tr := Ladder.trace P now tail
    Llama2c.Safe l.initial tr.state l.tid l.ports ∧
      (tr.events = [] ∨ Llama2c.ExitPrefixAmong l.initial l.tid tr.events)

theorem diagnosticFinishAt_of_exitPath {budget l ds entry} {s : KernelState}
    (path : ExitPath l s (budget + armedCount s.external))
    (at_ : Concrete.atPrefix l ds = s) :
    DiagnosticFinishAt budget l ds entry s := by
  obtain ⟨game, sites, clean⟩ := diagnosticFinish path at_ (Back Concrete.carry l .tokenizer entry)
  exact ⟨⟨game, fun suffix ex => .inl (sites suffix ex)⟩, clean⟩

theorem timersTrans {a b c : KernelData} (ab : TimersExpired a b) (bc : TimersExpired b c) :
    TimersExpired a c := by
  induction ab with
  | refl => exact bc
  | expire tm hf ht hs _ ih => exact .expire tm hf ht hs (ih bc)

theorem timersSnoc {a b : KernelData} (ab : TimersExpired a b)
    {file : OpenFileId} {opened : OpenFile} {st : Timerfd.State} {dl : Deadline} (tm : TimeState)
    (hf : b.openFiles.openFiles.get? file = some opened) (ht : opened.target = .timerfd st)
    (hs : st.timer = .armed dl) :
    TimersExpired a (expiredKernel b file st dl tm) :=
  timersTrans ab (.expire tm hf ht hs (.refl _))

theorem phaseExpired {a b : KernelData} {tid} (h : PhaseChanged a b tid)
    (file : OpenFileId) (st : Timerfd.State) (dl : Deadline) (tm : TimeState) :
    PhaseChanged (expiredKernel a file st dl tm) (expiredKernel b file st dl tm) tid := by
  obtain ⟨task, phase, found, hw, hw', rfl⟩ := h
  exact ⟨task, phase, found, hw, hw', rfl⟩

theorem nativeStoreBacking {a b : KernelData} (h : NativeStore a b) :
    ∃ back, b = { a with backing := back } ∧ b.backing.nextPage = a.backing.nextPage := by
  induction h with
  | same => exact ⟨_, rfl, rfl⟩
  | write ptr val _ =>
    obtain ⟨back, eq⟩ := (KeptBytes.store _ ptr val).eq
    exact ⟨back, eq, nextPage_memStore ..⟩
  | trans _ _ left right =>
    obtain ⟨b1, e1, n1⟩ := left
    obtain ⟨b2, e2, n2⟩ := right
    exact ⟨b2, by rw [e2, e1], n2.trans n1⟩

theorem shutdownWalkOpenFiles {n t u} (walk : ShutdownWalk (· = u) n t) :
    u.cursor.store.openFiles = t.cursor.store.openFiles := by
  induction walk with
  | stop eq => rw [eq]
  | move _ _ _ store _ ih =>
    obtain ⟨_, eq, _⟩ := nativeStoreBacking store
    exact ih.trans (by rw [eq])

private theorem shutdownWalkExpireExact {n t u} (walk : ShutdownWalk (· = u) n t)
    (f st dl tm) :
    ShutdownWalk (· = u.withStore (expiredKernel u.cursor.store f st dl tm)) n
      (t.withStore (expiredKernel t.cursor.store f st dl tm)) := by
  induction walk with
  | stop eq => rw [eq]; exact .stop rfl
  | move decode locality go store _ ih =>
    exact .move (decode.expired ..) locality (Llama2c.Main.BuildTokenizerSampler.stepExpiredOfLocal locality go f st dl tm)
      (store.expire ..) ih

/-- Run a certified native `Span` into `ExitPath`, maintaining `Q` across
    native stores and timer expiries and delivering `TimersExpired` from the
    original endpoint store to the reached machine store. -/
theorem spanToCutTimers {l : Launch} {Q : KernelState → Prop}
    (written : ∀ {s t}, Q s → NativeStore s.external t.external → Q t)
    (expired : ∀ {s file timer st} dl tm, Q s →
      s.external.openFiles.openFiles.get? file = some timer → timer.target = .timerfd st →
      Q {s with external := expiredKernel s.external file st dl tm})
    {n t u suffix} (span : Span n t u)
    (resume : ∀ {y : State image}, Agrees instrs.lifting y →
      Running y l.tid (u.withStore y.machine.external) →
      TravelReady l y.machine → Q y.machine →
      TimersExpired u.cursor.store y.machine.external →
      ExitPath l y.machine (suffix + armedCount y.machine.external))
    {x : State image} (ag : Agrees instrs.lifting x) (run : Running x l.tid t)
    (ready : TravelReady l x.machine) (held : Q x.machine) :
    ExitPath l x.machine (n + suffix + armedCount x.machine.external) := by
  obtain ⟨k, le, walk⟩ := span
  have go (budget : Nat) : ∀ {k x t u_cur},
      ShutdownWalk (· = u_cur) k t →
      u_cur = u.withStore u_cur.cursor.store →
      TimersExpired u.cursor.store u_cur.cursor.store →
      Agrees instrs.lifting x → Running x l.tid t →
      TravelReady l x.machine → Q x.machine →
      k + suffix + armedCount x.machine.external ≤ budget →
      ExitPath l x.machine budget := by
    induction budget with
    | zero =>
      intro k x t u_cur walk same exp ag run ready held room
      cases walk with
      | stop eq =>
        cases eq
        obtain ⟨task, hit, user⟩ := run.user
        have st : t.cursor.store = x.machine.external :=
          ((ag.tasks l.tid _ run.position).user hit user).2.2.2.2.2
        rw [st] at same exp
        exact (resume ag (same ▸ run) ready held exp).weaken (by omega)
      | move => omega
    | succ b ih =>
      intro k x t u_cur walk same exp ag run ready held room
      cases walk with
      | stop eq =>
        cases eq
        obtain ⟨task, hit, user⟩ := run.user
        have st : t.cursor.store = x.machine.external :=
          ((ag.tasks l.tid _ run.position).user hit user).2.2.2.2.2
        rw [st] at same exp
        exact (resume ag (same ▸ run) ready held exp).weaken (by omega)
      | @move k t mid pc loc next mem tail =>
        obtain ⟨task, was, user⟩ := run.user
        have before := ((ag.tasks l.tid _ run.position).user was user).2.2.2.2.2
        obtain ⟨_, enabled, _⟩ := instrs.run_step next ag run {}
        obtain ⟨p, at_, lo, hi, clean, site⟩ := pc
        apply ExitPath.turn (SiteState.running ag run at_ site)
          (StateFacts.of_running ag run) ready.safe
          (advanceOfProductive (step_next enabled).1 rfl)
        intro d passive
        rcases ag.lone_running instrs run ready.only next d with rej | ⟨rfl, sched⟩ |
          ⟨i, y, rfl, go_, runs, agrees, one, _⟩ | ⟨file, as, rfl, _⟩ | ⟨pid, rfl, _⟩ | ⟨id, ev, rfl, _⟩ | ⟨_, rfl, _⟩
        · exact .inl (.inl (step_reject.mp rej))
        · exact .inl (.inr ⟨_, rfl, (step_next sched).1⟩)
        · obtain ⟨_, found, phase⟩ := runs.user
          have after_ := ((agrees.tasks l.tid _ runs.position).user found phase).2.2.2.2.2
          obtain ⟨later, count⟩ := ready.after (before ▸ after_ ▸ mem) one
          exact .inr ⟨_, (step_next go_).1, shutdownObservedAt ag run at_ lo hi clean i,
            ih tail same exp agrees runs later (written held (before ▸ after_ ▸ mem)) (by rw [count]; omega)⟩
        · rcases ag.trigger_every file as with rejected | ⟨opened, st, dl, tm, found, target, armed, go_, spent⟩
          · exact .inl (.inl (step_reject.mp rejected))
          · have ofiles := shutdownWalkOpenFiles (ShutdownWalk.move ⟨p, at_, lo, hi, clean, site⟩ loc next mem tail)
            have foundAt : u_cur.cursor.store.openFiles.openFiles.get? file = some opened := by
              rw [ofiles, before]; exact found
            have moved := shutdownWalkExpireExact (ShutdownWalk.move ⟨p, at_, lo, hi, clean, site⟩ loc next mem tail) file st dl tm
            rw [before] at moved
            have same' : u_cur.withStore (expiredKernel u_cur.cursor.store file st dl tm) =
                u.withStore (u_cur.withStore (expiredKernel u_cur.cursor.store file st dl tm)).cursor.store := by
              conv => lhs; rw [same]
              obtain ⟨fn, bl, ix, ⟨val, body, m⟩, rs⟩ := u; rfl
            have exp' : TimersExpired u.cursor.store
                (u_cur.withStore (expiredKernel u_cur.cursor.store file st dl tm)).cursor.store :=
              timersSnoc exp tm foundAt target armed
            exact .inr ⟨_, (step_next go_).1, ⟨by simp [Composition.callAt], by simp [Composition.decodeAt]⟩,
              ih moved same' exp' (ag.expired ..) (run.expired ..)
                ⟨Llama2c.Main.BuildTokenizerSampler.safeAfterExpiry dl tm ready.safe found target,
                  ready.exit.expired, onlyTask_expiredKernel ready.only file st dl tm,
                  ready.owner, ready.absent, ready.files⟩
                (expired dl tm held found target) (by omega)⟩
        · obtain ⟨_, _, alone, _⟩ := ready.exit.alone
          exact .inl (.inl (engine_reap_noExternalZombie pid alone.zombies))
        · exact .inl (.inl (engine_network_absent id ev (ready.absent id)))
        · exact passive.elim
  exact go (n + suffix + armedCount x.machine.external) walk
    (by obtain ⟨fn, bl, ix, ⟨val, body, m⟩, rs⟩ := u; rfl) (.refl _) ag run ready held (by omega)

/-- Preserve `Concrete.KernelStore` across native stores. -/
theorem kernelStoreAfterNative {s t : KernelState} (h : Concrete.KernelStore s)
    (store : NativeStore s.external t.external) : Concrete.KernelStore t := by
  obtain ⟨back, eq, next⟩ := nativeStoreBacking store
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [eq]; exact ⟨h.noKvm.files, h.noKvm.vms⟩
  · rw [eq]; exact h.noHandler
  · rw [eq]; exact h.space
  · rw [eq]; exact h.process
  · rw [next, eq]; exact h.allocatedFiles
  · rw [next, eq]; exact h.allocatedMappings
  · rw [eq]; exact h.filesApart

/-- Preserve `Concrete.KernelStore` across timer expiry. -/
theorem kernelStoreExpired {s : KernelState} (h : Concrete.KernelStore s) (file st dl tm) :
    Concrete.KernelStore {s with external := expiredKernel s.external file st dl tm} :=
  ⟨noKvm_expiredKernel h.noKvm file st dl tm,
   fun t a bad => h.noHandler t a ((handlerAt_expiredKernel file st dl tm).mp bad),
   h.space, h.process, h.allocatedFiles, h.allocatedMappings, h.filesApart⟩

/-- Preserve `Concrete.KernelStore` across a task phase change. -/
theorem kernelStorePhase {s t : KernelState} {tid : Tid} (h : Concrete.KernelStore s)
    (ch : PhaseChanged s.external t.external tid) (cur : s.external.current = some tid) :
    Concrete.KernelStore t := by
  have mem := ch.memory cur
  have hspace : Memory.space t.external = Memory.space s.external := congrArg (·.getD {}) mem.1
  have ch' := ch
  obtain ⟨task, mode, was, _, _, eq⟩ := ch
  have proc : t.external.currentProcess? = s.external.currentProcess? := by
    simp only [KernelData.currentProcess?, KernelData.currentTask?, eq]
    change (s.external.current.bind (s.external.setTask tid {task with phase := mode}).task?).bind _ = _
    simp only [cur, Option.bind_some, task?_setTask, ↓reduceIte, was]
    rfl
  refine ⟨ch'.noKvm h.noKvm, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro u a bad
    apply h.noHandler u a
    rw [eq] at bad
    refine (HandlerAt.congr (k := s.external.setTask tid {task with phase := mode})
      (k₀ := s.external) ?_ rfl).mp bad
    by_cases hu : tid = u
    · subst hu; rw [task?_setTask, ite_eq_left rfl, was]; rfl
    · rw [task?_setTask, ite_eq_right hu]
  · rw [mem.1]; exact h.space
  · rw [proc]; exact h.process
  · rw [eq]; exact h.allocatedFiles
  · rw [hspace, mem.2]; exact h.allocatedMappings
  · intro x mp p hit wr bk
    rw [hspace] at hit
    change p ∉ t.external.fileSystem.pages
    rw [eq]
    exact h.filesApart x mp p hit wr bk

/-- Execute a `SysCall` instruction (such as `__stdio_write` b11) under
    `ExitPath`, maintaining `StreamKernel`, `Concrete.KernelStore`, and the
    expiry history from `reference` to the pre-syscall store. -/
theorem streamCallTimers {l : Launch} {used : Nat} {u : Thread KernelData} {f F site cont rs}
    {args : Regs} (sys : SysCall image f F site cont)
    (step : ∀ m, (u.withStore m).step image = .kernel args m (.block f site cont rs))
    (pc : ∀ m, OrdinaryPC (u.withStore m)) {reference : KernelData} {suffix} {Q : Regs → Prop}
    (capture : ∀ regs : Regs, callNumber regs = callNumber args →
      (∀ i (hi : i < Reg.count), Live (F.live site) i → regs[i] = args[i]) → Q regs)
    (after_ : ∀ {y : State image} {regs prior}, Agrees instrs.lifting y → TravelReady l y.machine →
      StreamKernel l used y.machine → Concrete.KernelStore y.machine →
      PendingCall y l.tid f site cont rs regs → Q regs →
      TimersExpired reference prior → PhaseChanged prior y.machine.external l.tid →
      ExitPath l y.machine (suffix + armedCount y.machine.external))
    (budget : Nat) {x : State image} (ag : Agrees instrs.lifting x)
    (running : Running x l.tid (u.withStore x.machine.external))
    (ready : TravelReady l x.machine) (kernel : StreamKernel l used x.machine)
    (store : Concrete.KernelStore x.machine)
    (times : TimersExpired reference x.machine.external)
    (room : 1 + suffix + armedCount x.machine.external ≤ budget) : ExitPath l x.machine budget := by
  induction budget generalizing x with
  | zero => omega
  | succ n ih =>
    obtain ⟨_, enabled, _⟩ := ag.run_call instrs running (step _) sys {}
    obtain ⟨addr, rip, lo, hi, clean, saddr⟩ := pc x.machine.external
    apply ExitPath.turn (SiteState.running ag running rip saddr)
      (StateFacts.of_running ag running) ready.safe
      (advanceOfProductive (step_next enabled).1 rfl)
    intro d passive
    rcases ag.lone_call instrs running ready.only (step _) sys d with rejected | ⟨rfl, sched⟩ |
      ⟨i, y, rfl, go, ay, _, ph, regs, pending, num, live⟩ | ⟨file, as, rfl, _⟩ | ⟨pid, rfl, _⟩ | ⟨id, ev, rfl, _⟩ | ⟨_, rfl, _⟩
    · exact .inl (.inl (step_reject.mp rejected))
    · exact .inl (.inr ⟨_, rfl, (step_next sched).1⟩)
    · obtain ⟨_, _, hit, phase, _⟩ := pending.entry
      have safe := pendingSafe (s := x.machine) ph ready.safe hit phase
      have vr := ready.phase ph running.current
        (safeAtKernel (s := {x.machine with external := y.machine.external}) (t := y.machine) rfl safe)
      refine .inr ⟨_, (step_next go).1, shutdownObservedAt ag running rip lo hi clean i, ?_⟩
      exact (after_ ay vr (kernel.phase ph running.current) (kernelStorePhase store ph running.current)
        pending (capture regs num live) times ph).weaken (by rw [ph.armedCount]; omega)
    · rcases ag.trigger_every file as with reject | ⟨opened, st, dl, tm, hit, target, armed, go, spent⟩
      · exact .inl (.inl (step_reject.mp reject))
      · exact .inr ⟨_, (step_next go).1, ⟨by simp [Composition.callAt], by simp [Composition.decodeAt]⟩,
          ih (ag.expired ..) (running.expired ..) (ready.expired dl tm hit target)
            (kernel.expired dl tm hit target) (kernelStoreExpired store file st dl tm)
            (timersSnoc times tm hit target armed) (by omega)⟩
    · obtain ⟨_, _, alone, _⟩ := ready.exit.alone
      exact .inl (.inl (engine_reap_noExternalZombie pid alone.zombies))
    · exact .inl (.inl (engine_network_absent id ev (ready.absent id)))
    · exact passive.elim

private theorem wakeLookup {l : Launch} {s : KernelState} (safe : Safe l.initial s l.tid l.ports)
    (q : LinuxUser.Pipe) (fd : DescriptorNumber) :
    descriptorFile? {s with external := Pipe.afterWrite s.external l.ports.sink q} l.tid fd =
      descriptorFile? s l.tid fd := by
  have lookup (x : KernelState) :
      descriptorFile? x l.tid fd = (descriptionId? x l.tid fd).bind x.external.openFiles.openFiles.get? := by
    cases task : x.external.task? l.tid with
    | none => simp [descriptorFile?, descriptionId?, task]
    | some t =>
      cases table : x.external.fileTable? t.fileTable with
      | none => simp [descriptorFile?, descriptionId?, task, table]
      | some tbl => cases sel : tbl.descriptors[fd]? <;> simp [descriptorFile?, descriptionId?, task, table, sel]
  rw [lookup, lookup]
  change (descriptionId? s l.tid fd).bind (Pipe.afterWrite s.external l.ports.sink q).openFiles.openFiles.get? = _
  cases sel : descriptionId? s l.tid fd with
  | none => rfl
  | some id =>
    simp only [Option.bind_some]
    simp only [Pipe.afterWrite, KernelData.notifyPipeReaders, OpenFileTable.mapEpolls,
      Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_map]
    cases orig : s.external.openFiles.openFiles[id]? with
    | none => rfl
    | some ofile =>
      have prev : descriptorFile? s l.tid fd = some ofile := by
        rw [lookup, sel, Option.bind_some, Std.TreeMap.get?_eq_getElem?, orig]
      rcases safe.opened fd ofile prev with ⟨_, hp⟩ | ⟨_, hp⟩ | ⟨hp, _⟩
      · simp [hp, OpenTarget.testEpoll]
      · simp [hp, OpenTarget.testEpoll]
      · rcases hp with hp | hp <;> simp [hp, OpenTarget.testEpoll]

private theorem afterStderrWrite {l : Launch} {s t : KernelState} {e as r raw k bs}
    (pending : PendingPipe l s e) (ready : TravelReady l s)
    (pipePost : @PipeReturned l s e r as t)
    (effect : PipeWrite.Effect s.external l.ports.sink bs raw k)
    (phase : PhaseChanged k t.external l.tid) :
    TravelReady l t ∧ armedCount t.external = armedCount s.external := by
  have effCase : k = s.external ∨ ∃ q, k = Pipe.afterWrite s.external l.ports.sink q := by
    cases effect <;> first | exact .inl rfl | exact .inr ⟨_, rfl⟩
  have effMem := effect.memory
  have curK : k.current = some l.tid := effMem.1.trans pending.1
  have phaseMem := phase.memory curK
  have spaceEq : t.external.currentSpace? = s.external.currentSpace? := phaseMem.1.trans effMem.2.2.2.2.2.2
  have ks : Memory.space t.external = Memory.space s.external := congrArg (·.getD {}) spaceEq
  have phase' := phase
  obtain ⟨task, mode, was, _, _, eqT⟩ := phase
  have wasS : s.external.task? l.tid = some task := by
    simpa only [KernelData.task?, effMem.2.1] using was
  have nowT : t.external.task? l.tid = some {task with phase := mode} := by
    rw [eqT]; simp [task?_setTask]
  have refs (fd : DescriptorNumber) : descriptorFile? t l.tid fd = descriptorFile? s l.tid fd := by
    have held : descriptorFile? t l.tid fd = descriptorFile? {s with external := k} l.tid fd := by
      unfold descriptorFile?
      rw [eqT]
      simp only [task?_setTask, ↓reduceIte, was]
      rfl
    rcases effCase with rfl | ⟨q, rfl⟩
    · exact held
    · exact held.trans (wakeLookup ready.safe q fd)
  have fileSys : t.external.fileSystem = s.external.fileSystem := by
    rw [eqT]; rcases effCase with rfl | ⟨q, rfl⟩ <;> rfl
  have backing : t.external.backing = s.external.backing := phaseMem.2.trans effMem.2.2.2.2.1
  have safe : Safe l.initial t l.tid l.ports := by
    refine ⟨pipePost.completions, ⟨fileSys.trans ready.safe.files.1, ?_⟩,
      fun fd f hf => ready.safe.opened fd f (refs fd ▸ hf), ?_, pipePost.ttys,
      pipePost.bounded ready.safe.bounded⟩
    · intro pg hpg off hoff
      rw [backing]
      exact ready.safe.files.2 pg hpg off hoff
    · intro u sp hit present
      obtain rfl := Option.some.inj (hit.symm.trans nowT)
      apply ready.safe.mapped task sp wasS
      rw [eqT] at present
      change k.space? task.space = some sp at present
      simpa only [KernelData.space?, effMem.2.2.1] using present
  have exitK : LinuxUserProofs.VM.ExitReady k l.tid := by
    rcases effCase with rfl | ⟨q, rfl⟩
    · exact ready.exit
    · exact readyAfterWrite ready.exit _ _
  have exitT : LinuxUserProofs.VM.ExitReady t.external l.tid := exitK.phaseChanged phase'
  have onlyK : OnlyTask {s with external := k} l.tid := by
    intro id u hf
    exact ready.only id u (by simpa only [KernelData.task?, effMem.2.1] using hf)
  have onlyT : OnlyTask t l.tid :=
    PhaseChanged.onlyTask (m := {s with external := k}) (m' := t) phase' onlyK
  have ownerT : ∀ u, t.external.task? l.tid = some u → u.process = l.tid.toProcessId := by
    intro u hit
    obtain rfl := Option.some.inj (hit.symm.trans nowT)
    exact ready.owner task wasS
  have absentT : ∀ id, t.external.socket? id = none := by
    intro id
    rw [eqT]
    rcases effCase with rfl | ⟨q, rfl⟩ <;> exact ready.absent id
  have filesT : Basic.Space.FilesApart t.external := by
    intro x mp p hit wr bk
    change (Memory.space t.external).mappingAt? x = some mp at hit
    rw [ks] at hit
    change p ∉ t.external.fileSystem.pages
    rw [fileSys]
    exact ready.files x mp p hit wr bk
  have countT : armedCount t.external = armedCount s.external :=
    phase'.armedCount.trans effect.timers
  exact ⟨⟨safe, exitT, onlyT, ownerT, absentT, filesT⟩, countT⟩

/-- Reflect a pending stderr `writev` at `__stdio_write` b11 into `ExitPath`.
    Both accepted writes and error answers resume at `__stdio_write` b12 with
    the same `PipeWrite.Post`, `ExecWithin 39`, `TravelReady`, pending
    packet facts, and `Buffers`. -/
theorem stderrWritePending {l : Launch} {used : Nat} {writer : Call} {rs regs sp p len trailing suffix}
    (input : WriteRequest.Input writer 2) (source : WriteRequest.Source writer sp)
    (scratch : WriteRequest.Scratch writer) (env : PipeWrite.Environment writer 2 l.ports.sink)
    (retLow : writer.ret.toNat < Memory.userLimit)
    (shape : WriteRequest.entries writer = Llama2c.ReadCheckpoint.diagnosticBuffers p len trailing)
    (short : len ≤ 22)
    (req : WriteRequest.Request writer 2 (WriteRequest.iovAddr writer) (WriteRequest.iovCount writer)
      (WriteRequest.buffered writer + WriteRequest.count writer) regs)
    (reserve : ∀ {s : KernelState} {prior}, s.external.current = some l.tid →
      TimersExpired (WriteRequest.prepared writer) prior → PhaseChanged prior s.external l.tid →
      (Llama2c.pipeBytes s l.ports.sink).length + stdoutPending s + len ≤ Spec.Llama2c.outMax)
    (next : ∀ {y z : State image} {raw kernel w o answers},
      Agrees instrs.lifting z →
      Running z l.tid (WriteRequest.block 12 Fn.__stdio_write.b12 w z.machine.external rs) →
      TravelReady l z.machine →
      (∃ e task, y.machine.external.task? l.tid = some task ∧ task.phase = .syscall e ∧
        pipeNumber e = SYS_writev ∧ (pipeArgs e).arg1 = 2 ∧
        (pipeArgs e).arg2 = WriteRequest.iovAddr writer ∧ (pipeArgs e).arg3 = WriteRequest.iovCount writer) →
      WriteRequest.Buffers writer y.machine.external sp (WriteRequest.outputBytes writer) →
      CallReturns instrs.lifting y answers l.tid "__stdio_write" 12 rs
        (Fn.__stdio_write.b12 place___stdio_write) kernel w z →
      ExecWithin image 39 (WriteRequest.block 12 Fn.__stdio_write.b12 w z.machine.external []) o →
      PipeWrite.Post writer 2 l.ports.sink l.tid y.machine raw kernel z.machine.external w o →
      ExitPath l z.machine (suffix + armedCount z.machine.external))
    (budget : Nat) {x : State image} {prior : KernelData}
    (ag : Agrees instrs.lifting x) (ready : TravelReady l x.machine)
    (kernel : StreamKernel l used x.machine) (store : Concrete.KernelStore x.machine)
    (pending : PendingCall x l.tid "__stdio_write" 11 12 rs regs)
    (times : TimersExpired (WriteRequest.prepared writer) prior)
    (phase : PhaseChanged prior x.machine.external l.tid)
    (room : 1 + suffix + armedCount x.machine.external ≤ budget) :
    ExitPath l x.machine budget := by
  induction budget generalizing x prior with
  | zero => omega
  | succ b ih =>
    obtain ⟨task, e, found, sys, nr, args, _⟩ := pending.entry
    have number : pipeNumber e = SYS_writev := congrArg BitVec.toNat (nr.trans req.number)
    have fd : (pipeArgs e).arg1 = 2 := (congrArg RawArguments.arg1 args).trans req.descriptor
    have vec : (pipeArgs e).arg2 = WriteRequest.iovAddr writer := (congrArg RawArguments.arg2 args).trans req.iovec
    have arity : (pipeArgs e).arg3 = WriteRequest.iovCount writer := (congrArg RawArguments.arg3 args).trans req.length
    have pipe : PendingPipe l x.machine e := ⟨pending.current, ⟨task, found, sys⟩, .inr (.inr number)⟩
    obtain ⟨buffers, _⟩ := env.pending source input times phase pending.current req
    obtain ⟨r, turn⟩ := PipeWrite.diagnosticTurn (ProvableZdr.Llama2c.Pipe.device l) pipe kernel.pipes ready.safe
      kernel.quiet buffers store number fd vec arity shape short (reserve pending.current times phase)
    obtain ⟨_, each⟩ := PipeWrite.callback ag ready.only pending times phase req input source scratch env retLow
    obtain ⟨answers, y, enabled⟩ := turn.enabled
    apply ExitPath.turn (SiteState.ofKernel found (by rw [sys]; intro h; cases h))
      (StateFacts.of_syscall_other found sys (by
        rw [syscallNumber_toNat_eq]; change pipeNumber e ≠ 0 ∧ pipeNumber e ≠ 19; rw [number]; decide) (by
        rw [syscallNumber_toNat_eq]
        change CallArgsOk x.machine (pipeNumber e) (pipeArgs e)
        rw [number]
        refine CallArgsOk.of_argsOk ?_ (by decide)
        have count : (pipeArgs e).arg3.toNat ≤ 2 := by
          rw [arity]; unfold WriteRequest.iovCount; split <;> decide
        simp [Spec.Llama2c.argsOk, Spec.Llama2c.SYS_read, Spec.Llama2c.SYS_write, Spec.Llama2c.SYS_open,
          Spec.Llama2c.SYS_close, Spec.Llama2c.SYS_lseek, Spec.Llama2c.SYS_mmap, Spec.Llama2c.SYS_mprotect,
          Spec.Llama2c.SYS_munmap, Spec.Llama2c.SYS_brk, Spec.Llama2c.SYS_ioctl, Spec.Llama2c.SYS_readv,
          Spec.Llama2c.SYS_writev, Spec.Llama2c.fdIn, fd, count]))
      ready.safe (advanceOfProductive enabled rfl)
    intro d passive
    rcases pending.any ag d with rejected | ⟨rfl, sched⟩ | ⟨as, rfl⟩ | ⟨file, as, rfl, _⟩ | ⟨pid, rfl, _⟩ | ⟨id, ev, rfl, _⟩ | ⟨_, rfl, _⟩
    · exact .inl (.inl (step_reject.mp rejected))
    · exact .inl (.inr ⟨_, rfl, (step_next sched).1⟩)
    · rcases each as with reject | ⟨raw, k, w, z, o, returned, walk39, post⟩
      · exact .inl (.inl (step_reject.mp reject))
      · have stepEq : Engine.step P x.machine (.reply as) = .next z.machine [] := (step_next returned.step).1
        have pipePost : PipeReturned r as z.machine := (turn.accepted stepEq).2
        have observe : Observed l x.machine (.reply as) := by
          obtain ⟨record, _, seen, _, _, _, ok, _⟩ := pipePost.completed
          refine ⟨?_, by simp [Composition.decodeAt]⟩
          intro q hq
          obtain ⟨j, hj, rfl⟩ := Option.map_eq_some_iff.mp (Option.mem_toList.mp hq)
          cases Option.some.inj (hj.symm.trans seen)
          exact ok
        obtain ⟨travelZ, countZ⟩ := afterStderrWrite pipe ready pipePost post.effect post.phase
        have suffix_ := next returned.agrees returned.running travelZ
          ⟨e, task, found, sys, number, fd, vec, arity⟩ buffers returned walk39 post
        exact .inr ⟨_, stepEq, observe, suffix_.weaken (by rw [countZ]; omega)⟩
    · rcases ag.trigger_every file as with rejected | ⟨opened, st, dl, tm, foundT, target, armed, go, spent⟩
      · exact .inl (.inl (step_reject.mp rejected))
      · have openEq : prior.openFiles = x.machine.external.openFiles := by
          obtain ⟨_, _, _, _, _, eq⟩ := phase
          rw [eq]; rfl
        have foundP : prior.openFiles.openFiles.get? file = some opened := by
          rw [openEq]; exact foundT
        exact .inr ⟨_, (step_next go).1, ⟨by simp [Composition.callAt], by simp [Composition.decodeAt]⟩,
          ih (ag.expired ..) (ready.expired dl tm foundT target) (kernel.expired dl tm foundT target)
            (kernelStoreExpired store file st dl tm) (pending.expired ..)
            (timersSnoc times tm foundP target armed) (phaseExpired phase file st dl tm) (by omega)⟩
    · obtain ⟨_, _, alone, _⟩ := ready.exit.alone
      exact .inl (.inl (engine_reap_noExternalZombie pid alone.zombies))
    · exact .inl (.inl (engine_network_absent id ev (ready.absent id)))
    · exact passive.elim

/-- The physical `__stdio_write` b11 instruction address is an ordinary PC. -/
theorem writerSyscallPC (v m rs) : OrdinaryPC (WriteRequest.block 11 Fn.__stdio_write.b11 v m rs) := by
  have placed : image.entry "__stdio_write" = some ⟨Fn.__stdio_write.fn, place___stdio_write⟩ :=
    Image.ofList_entry (code := code) namesNodup (e := ⟨Fn.__stdio_write.fn, place___stdio_write⟩)
      (i := Img.entries.findIdx (fun e => e.fn.name == "__stdio_write")) rfl
  refine ⟨0x40f0d3, ?_, by decide, by decide, by shutdown_decoder, .inl (by decide)⟩
  change (image.entry "__stdio_write").map _ = _; rw [placed]; rfl

/-- The physical `__stdio_write` b11 `step` takes the same kernel transition
    on any store `k`. -/
theorem writerSyscallStep {v m rs args}
    (step : (WriteRequest.block 11 Fn.__stdio_write.b11 v m rs).blockStep image =
      .kernel args m (.block "__stdio_write" 11 12 rs)) (k : KernelData) :
    (WriteRequest.block 11 Fn.__stdio_write.b11 v k rs).step image =
      .kernel args k (.block "__stdio_write" 11 12 rs) := by
  apply KernelStep.instruction WriteRequest.syscallSite
  rw [Thread.blockStep_enter WriteRequest.lookup, Fn.__stdio_write.b11_eval, Thread.transfer_call_sys] at step ⊢
  cases step; rfl

end ProvableZdr.Llama2c.BuildTokenizer.Machine
