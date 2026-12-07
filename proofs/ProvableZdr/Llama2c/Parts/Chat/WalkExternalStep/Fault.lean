import ProvableZdr.Llama2c.Parts.ChatNativeRules
import ProvableZdr.Llama2c.MapWeights.ImmediateStore
import ProvableZdr.Llama2c.MapWeights.KilledGame
import ProvableZdr.Llama2c.Main.Exit.Syscall

namespace ProvableZdr.Llama2c.Parts.Chat.WalkExternalStep
open Llama2c.ChatLoop ProvableZdr.Llama2c.MapWeights.FaultExit
open Certificates.ChatCode.RegisteredExt Certificates.ChatCode.ReachExt
open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserPrelude LinuxUser.Syscalls LinuxUserProofs LinuxUserProofs.VM
open Spec Spec.Llama2c Composition Composition.Concrete Composition.CallLegs
open Mallocng Llama2c.BuildTokenizer Llama2c.Main

set_option maxRecDepth 24000
set_option maxHeartbeats 4000000
private def faultPCs : List (BitVec 64) := [0x404a04, 0x404817, 0x4048fe, 0x401950, 0x401987]

private theorem faultPc {l u rs} (h : ChatFault l Img.instrs.knows l.tid u rs) :
    ∃ pc ∈ faultPCs, Thread.pc Img.image u = some pc := by
  rcases h.2.2.1 with (h | h | h) | ⟨site, h, _⟩
  · exact ⟨_, by decide, h.pcAt⟩
  · exact ⟨_, by decide, h.pcAt⟩
  · exact ⟨_, by decide, h.pcAt⟩
  · exact ⟨site.pc, by cases site <;> decide, h.pcAt⟩

private theorem faultDecodeObserved {l x u rs}
    (ag : Agrees Img.instrs.lifting x) (run : Running x l.tid u)
    (fault : ChatFault l Img.instrs.knows l.tid u rs) (i : StepInputs) :
    Observed l x.machine (.run i) := by
  obtain ⟨pc, mem, atPc⟩ := faultPc fault
  simp only [faultPCs, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl <;>
    apply Exit.ordinaryObserved ag run atPc (by decide) (by decide) _ i
  all_goals
    delta Startup.Instruction.ordinary X86.Decode.selectForm X86.Syntax.Form.ofNames
    simp only [← Array.findSome?_toList]
    decide +kernel

structure ChatFaultState (l : Launch) (x : State Img.image) : Prop where
  safe : Safe l.initial x.machine l.tid l.ports
  pipe : PipeFrame l x.machine
  agree : Agrees Img.instrs.lifting x
  only : OnlyTask x.machine l.tid
  quiet : Quiet x.machine.external
  process : ∀ t, x.machine.external.task? l.tid = some t → t.process = l.tid.toProcessId
  sockets : ∀ id, x.machine.external.socket? id = none
  low : LaunchState.LowPages (Memory.space x.machine.external)
  armedBound : armedCount x.machine.external ≤ armedCount l.initial.external
  cursor : ∃ u rs, Running x l.tid u ∧ ChatFault l Img.instrs.knows l.tid u rs ∧
    ExpiryLocal Img.code u.cursor.body

private theorem killedEvent {l : Launch} {pid : ProcessId} (owner : pid = l.tid.toProcessId) :
    ExitedAmong l.initial l.tid [.exit pid (.killed Signal.SIGSEGV true)] := by
  obtain ⟨program, choice, _, _, loaded⟩ := l.ok.loaded
  obtain ⟨interpreter, built⟩ := load_eq_build program Llama2c.input l.launch choice l.tid loaded
  obtain ⟨task, found, _, _, group, _⟩ := build_task program Llama2c.input l.launch choice l.tid interpreter
  rw [← built] at found
  refine ⟨task, _, [], found, .inr (.inr ⟨Signal.SIGSEGV, by decide, true, rfl⟩), by simp, ?_⟩
  simp only [List.nil_append, owner, group]

inductive ChatFaultRun (l : Launch) (x : State Img.image) (i : StepInputs) : Prop where
  | exited {y es} (go : (linuxUserVM Img.image Img.instrs.knows).step x (.run i) = .next y es)
      (done_ : (Ladder.exitStatus? es).isSome = true) (events : ExitedAmong l.initial l.tid es)
      (safe : Safe l.initial y.machine l.tid l.ports)
      (count : armedCount y.machine.external = armedCount x.machine.external)
      (gone : ∀ id, y.machine.external.task? id = none)
  | staged {y es} (go : (linuxUserVM Img.image Img.instrs.knows).step x (.run i) = .next y es)
      (valid : (Ladder.exitStatus? es).isSome = false) (traps : Traps l.initial l.tid es)
      (live : stageLive l y.machine 4)
      (count : armedCount y.machine.external = armedCount x.machine.external)
      (nonempty : es ≠ [])

theorem ChatFaultState.run {l x} (h : ChatFaultState l x) (i : StepInputs) :
    ChatFaultRun l x i := by
  obtain ⟨u, _, run, fault, _⟩ := h.cursor
  obtain ⟨f⟩ := fault.2.1
  have memory := (h.agree.running run).1
  have single := memory ▸ f.alone
  obtain ⟨task, found, user⟩ := run.user
  obtain rfl := Option.some.inj (found.symm.trans single.found)
  have quiet := (h.quiet _ _ single.found).signals
  have ev := killedEvent (l := l) (h.process f.task single.found)
  by_cases clear : f.task.clearChildTid = 0
  · obtain ⟨y, go, safe, count, gone⟩ := immediateStore h.agree run f h.safe user quiet clear i
    apply ChatFaultRun.exited go rfl _ safe count gone
    obtain ⟨start, status, traps, found, allowed, kept, atEnd⟩ := ev
    refine ⟨start, status, .trap l.tid (pushTrapAt f.form.addr) :: traps, found, allowed, ?_, ?_⟩
    · intro e he
      rcases List.mem_cons.mp he with rfl | old
      · exact ⟨_, rfl⟩
      · exact kept _ old
    · exact congrArg (List.cons (.trap l.tid (pushTrapAt f.form.addr))) atEnd
  · obtain ⟨y, go, _, _, kernel, _, ag, _, staged⟩ := f.staged h.agree run clear i
    apply ChatFaultRun.staged go rfl
    · obtain ⟨start, _, _, first, _⟩ := ev
      exact ⟨start, first, fun e he => ⟨_, List.mem_singleton.mp he⟩⟩
    · exact ⟨y, x.machine, f.task, f.proc, f.form.addr, .enter, rfl, ag,
        ⟨h.safe, single, user, quiet, h.sockets, ev⟩, staged, Nat.le_refl _⟩
    · rw [kernel]
      exact observedCount (observedAtStart user quiet)
    · exact List.cons_ne_nil _ _

theorem ChatFaultState.observed {l x} (h : ChatFaultState l x) (i : StepInputs) :
    Observed l x.machine (.run i) := by
  obtain ⟨u, _, run, hF, _⟩ := h.cursor
  exact faultDecodeObserved h.agree run hF i

theorem ChatFaultState.advance {l x} (h : ChatFaultState l x) : Composition.Advance x.machine := by
  let i : StepInputs := {}
  cases h.run i with
  | exited go done_ _ _ _ =>
    exact ⟨[.run i], .inl (by simp only [Ladder.trace, (step_next go).1, done_, ite_true])⟩
  | staged go valid _ _ _ _ =>
    refine ⟨[.run i], .inr ⟨by simp only [Ladder.trace, (step_next go).1, valid,
      Bool.false_eq_true, ite_false], by decide⟩⟩

theorem ChatFaultState.other {l x} (h : ChatFaultState l x) {d}
    (env : ∀ file a, d ≠ .trigger file a) (notRun : ∀ i, d ≠ .run i) (passive : NoOutsidePipeActions d) :
    Engine.step Spec.P x.machine d = .reject ∨
    (∃ t, d = .schedule t ∧ Engine.step Spec.P x.machine d = .next x.machine []) := by
  obtain ⟨u, _, run, fault, _⟩ := h.cursor
  obtain ⟨f⟩ := fault.2.1
  obtain ⟨task, hit, user⟩ := run.user
  cases d with
  | schedule id =>
    by_cases same : id = l.tid
    · subst id
      exact .inr ⟨l.tid, rfl, (step_next (h.agree.schedule_current run.current hit (.inl user))).1⟩
    · apply Or.inl (engine_schedule_absent _)
      cases p : x.machine.external.task? id with
      | none => rfl
      | some tk => exact (same (h.only id tk p)).elim
  | reply a => exact .inl (engine_reply_user a run.current hit user)
  | resume id a =>
    apply Or.inl (engine_resume_notBlocked id a _)
    intro u' found _ _ blocked
    obtain rfl := h.only id u' found
    cases Option.some.inj (hit.symm.trans found)
    rw [user] at blocked; contradiction
  | reapExternal pid =>
    have single := (h.agree.running run).1 ▸ f.alone
    exact .inl (engine_reap_noExternalZombie pid single.zombies)
  | network id ev => exact .inl (engine_network_absent id ev (h.sockets id))
  | trigger file a => exact (env file a rfl).elim
  | run i => exact (notRun i rfl).elim
  | externalPipeEnd _ => exact passive.elim

theorem ChatFaultState.expiry {l x y file answers} (h : ChatFaultState l x)
    (restart : Parts.Chat.FaultExpiry l)
    (go : (linuxUserVM Img.image Img.instrs.knows).step x (.trigger file answers) = .next y []) :
    ChatFaultState l y := by
  rcases h.agree.trigger_every file answers with rej | ⟨timer, st, dl, tm, found, target, armed, fired, spent⟩
  · rw [rej] at go; cases go
  rw [fired] at go; cases go
  obtain ⟨u, rs, run, fault, hloc⟩ := h.cursor
  have hstore : u.cursor.store = x.machine.external :=
    (ScratchDepth.Interior.running_relation h.agree run).store
  have shifted := restart hloc (hstore ▸ run.current) (hstore ▸ h.low) fault file st dl tm
  refine ⟨Llama2c.Main.BuildTokenizerSampler.safeAfterExpiry dl tm h.safe found target,
    Llama2c.Main.BuildTokenizerSampler.pipeFrameAfterExpiry dl tm h.pipe found target,
    h.agree.expired file st dl tm,
    onlyTask_expiredKernel h.only file st dl tm,
    h.quiet, h.process, h.sockets, h.low, by have := h.armedBound; omega,
    u.withStore (expiredKernel x.machine.external file st dl tm), rs,
    run.expired file st dl tm, ?_, hloc⟩
  simpa only [hstore] using shifted

def chatFaultInvariant (l : Launch) (stop : KernelState → Prop) (restart : Parts.Chat.FaultExpiry l) : ExpiryInvariant l stop where
  live s n := (∃ x, x.machine = s ∧ ChatFaultState l x ∧ 5 ≤ n) ∨ stageLive l s n
  facts := by
    rintro _ _ (⟨x, rfl, fault, _⟩ | staged) before
    · obtain ⟨_, _, run, _, _⟩ := fault.cursor
      exact StateFacts.of_running fault.agree run
    · exact (stagedInvariant l stop).facts staged before
  turn := by
    rintro s n (⟨x, rfl, hf, hn⟩ | hst)
    · refine .inr ⟨hf.safe, hf.advance, fun d ordinary passive => ?_⟩
      by_cases ext : RejectExternal d = true
      · simp only [ext, ite_true]
        cases d <;> try contradiction
        case reapExternal pid =>
          obtain ⟨u, _, run, fault, _⟩ := hf.cursor
          obtain ⟨f⟩ := fault.2.1
          exact engine_reap_noExternalZombie pid ((hf.agree.running run).1 ▸ f.alone).zombies
        case network id ev => exact engine_network_absent id ev (hf.sockets id)
      simp only [ext, Bool.false_eq_true, ite_false]
      cases d with
      | run i =>
        have obs := hf.observed i
        cases hf.run i with
        | exited go done_ ev safe' _ gone =>
          simp only [Composition.Step, (step_next go).1, done_, ite_true]
          exact ⟨obs.1, obs.2, ev, safe', Composition.PendingCallAllowed.of_absent (gone _)⟩
        | staged go valid traps live' _ _ =>
          simp only [Composition.Step, (step_next go).1, valid, Bool.false_eq_true, ite_false]
          exact ⟨obs.1, obs.2, .inr traps, 4, .inr live', by change 4 + 1 ≤ n; omega⟩
      | trigger file a => exact (ordinary file a rfl).elim
      | reapExternal _ | network _ _ => exact (ext rfl).elim
      | schedule id =>
        rcases hf.other ordinary (fun _ h => by cases h) passive with rej | ⟨_, _, sched⟩
        · simp [Composition.Step, rej]
        · simp only [Composition.Step, sched, Ladder.exitStatus?, List.findSome?_nil,
            Option.isSome_none, Bool.false_eq_true, ite_false]
          exact ⟨by simp [Composition.callAt], by simp [Composition.decodeAt], .inl trivial, n,
            .inl ⟨x, rfl, hf, hn⟩, by simp [Ladder.productive]⟩
      | reply a =>
        rcases hf.other ordinary (fun _ h => by cases h) passive with rej | ⟨_, h, _⟩
        · simp [Composition.Step, rej]
        · cases h
      | resume id a =>
        rcases hf.other ordinary (fun _ h => by cases h) passive with rej | ⟨_, h, _⟩
        · simp [Composition.Step, rej]
        · cases h
      | externalPipeEnd _ => exact passive.elim
    · rcases (stagedInvariant l stop).turn hst with done_ | ⟨safe, adv, steps⟩
      · exact .inl done_
      · refine .inr ⟨safe, adv, fun d ordinary passive => ?_⟩
        have st := steps d ordinary passive
        by_cases ext : RejectExternal d = true
        · simpa only [ite_eq_left ext] using st
        · rw [ite_eq_right ext] at st ⊢
          exact st.extend (extra := 0) (fun _ _ hl => .inr hl)
  count := by
    rintro s n d t es (⟨x, rfl, hf, _⟩ | hst) ordinary next
    · cases d with
      | run i =>
        cases hf.run i with
        | exited go _ _ _ count => rw [(step_next go).1] at next; cases next; exact Nat.le_of_eq count
        | staged go _ _ _ count _ => rw [(step_next go).1] at next; cases next; exact Nat.le_of_eq count
      | trigger file a => exact (ordinary file a rfl).elim
      | _ =>
        rcases hf.other ordinary (fun _ h => by cases h)
            (by first | trivial | exact (engine_externalPipeEnd_ne_next next).elim) with rej | ⟨_, _, sched⟩
        · rw [rej] at next; cases next
        · rw [sched] at next; cases next; exact Nat.le_refl _
    · exact (stagedInvariant l stop).count hst ordinary next
  expiry := by
    rintro s n file answers t (⟨x, rfl, hf, hn⟩ | hst) next
    · rcases hf.agree.trigger_every file answers with rej | ⟨_, _, _, _, _, _, _, go, _⟩
      · rw [step_reject.mp rej] at next; cases next
      · rw [(step_next go).1] at next; cases next
        exact .inl ⟨_, rfl, hf.expiry restart go, hn⟩
    · exact .inr ((stagedInvariant l stop).expiry hst next)
private def natTableAll (p : Nat → Bool) : NatTable → Bool
  | .nil => p 0
  | .node v l r => p v && natTableAll p l && natTableAll p r

private theorem natTableAll_get {p : Nat → Bool} :
    ∀ {t : NatTable}, natTableAll p t = true → ∀ j, p (t.get j) = true
  | .nil, h, _ => h
  | .node v l r, h, 0 => by
    simp only [natTableAll, Bool.and_eq_true] at h
    exact h.1.1
  | .node v l r, h, j + 1 => by
    simp only [natTableAll, Bool.and_eq_true] at h
    simp only [NatTable.get]
    split
    · exact natTableAll_get h.1.2 (j / 2)
    · exact natTableAll_get h.2 (j / 2)


private theorem registeredOrDisjoint :
    Img.entries.all (fun e => (e.fn.name == "encode" || e.fn.name == "quantize") ||
      natTableAll (fun off => !(faultPCs.contains (e.place.base + BitVec.ofNat 64 off)))
        e.fn.code.offsets) = true := by decide +kernel

theorem faultRank {l x u rs} (phys : ChatLoop.ChatPhysInv l x.machine)
    (ag : Agrees Img.instrs.lifting x) (run : Running x l.tid u)
    (fault : ChatFault l Img.instrs.knows l.tid u rs)
    (stop : KernelState → Prop) (restart : Parts.Chat.FaultExpiry l) :
    ∃ E : ExpiryInvariant l stop, E.live x.machine 5 := by
  obtain ⟨pc, mem, atPc⟩ := faultPc fault
  obtain ⟨e, found, ⟨body, block⟩, is, _, pos, bodyEq, _⟩ :=
    (ScratchDepth.Interior.running_relation ag run).boundary
  have fn : u.fn = "encode" ∨ u.fn = "quantize" := by
    obtain ⟨member, name⟩ := Image.ofList_entry_eq_some found
    have all := List.all_eq_true.mp registeredOrDisjoint e member
    simp only [Bool.or_eq_true, beq_iff_eq, name] at all
    rcases all with done_ | none_
    · exact done_
    change (Img.image.entry u.fn).map _ = some pc at atPc
    rw [found] at atPc
    obtain ⟨j, eqn⟩ : ∃ j, e.place.base + BitVec.ofNat 64 (e.fn.code.offsets.get j) = pc :=
      ⟨_, Option.some.inj atPc⟩
    have off := natTableAll_get none_ j
    simp [eqn, mem] at off
  have reg : u.fn ∈ registeredChatFullNames := by rcases fn with h | h <;> rw [h] <;> decide
  have reach : chatReach u.fn u.label := by rcases fn with h | h <;> rw [h] <;> trivial
  have whole := (chatRegisteredFull_of_mem _ reg).locality e found _ reach _ block
  rw [← ((Img.instrs.fn u.fn e found).block _ _ block).block] at whole
  have tail := ScratchDepth.Interior.residual_local whole u.index
  rw [pos] at tail
  exact ⟨chatFaultInvariant l stop restart, .inl ⟨x, rfl, ⟨phys.safe, phys.pipe, ag, phys.only,
    phys.kernel.quiet, phys.kernel.taskProcess, phys.kernel.socketAbsent, phys.kernel.low,
    phys.kernel.armedBound, u, rs, run, fault, bodyEq.symm ▸ tail⟩, Nat.le_refl _⟩⟩

end ProvableZdr.Llama2c.Parts.Chat.WalkExternalStep
