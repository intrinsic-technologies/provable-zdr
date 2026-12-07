import ProvableZdr.Llama2c.Parts.ChatLoop.StdoutWriter
import ProvableZdr.Llama2c.Parts.ChatLoop.StdoutProbe.Timers
import ProvableZdr.Llama2c.ChatLoop.Output.FirstPipeCall

namespace ProvableZdr.Llama2c.Parts.ChatLoop.StdoutProbe

open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Concrete CallLegs Mallocng Llama2c.ChatLoop Musl.Stdio
open Parts.Chat Parts.Chat.NativePrompt ScratchDepth.Interior Llama2c.Main.BuildTokenizerSampler
open StdoutWriter

set_option maxRecDepth 24000
set_option maxHeartbeats 4000000

abbrev ProbeSitePred (l : Launch) (c : Call) (st : Public.Frames) (y : State Img.image) : Prop :=
  ∀ task e, y.machine.external.current = some l.tid →
    y.machine.external.task? l.tid = some task → task.phase = .syscall e →
    ¬ PendingPipe l y.machine e → ∃ regs, ProbeSite l y e c regs st

private theorem probeSiteOfRunning {l c st y tr} (run : Running y l.tid tr) :
    ProbeSitePred l c st y := by
  intro task e _ ht hp _
  obtain ⟨t, ht', user⟩ := run.user
  cases Option.some.inj (ht.symm.trans ht')
  rw [user] at hp
  contradiction

abbrev ProbeCall (l : Launch) (c : Call) (raw : Regs) (stack : Public.Frames)
    (x : State Img.image) (regs : Regs) (k : KernelData) :=
  CallAt Img.instrs.lifting l.tid raw (Img.Fn.__stdout_write.ir Img.place___stdout_write)
    "__stdout_write" 2 3 stack (TimersExpired (StdoutWrite.installed c)) x regs k

private theorem probePC : Observe.checkedPC 0x40f13a = true := by
  delta Observe.checkedPC X86.Decode.selectForm X86.Syntax.Form.ofNames
  simp only [← Array.findSome?_toList]
  decide +kernel

private theorem kernelStepAt {w regs stack} {m : KernelData}
    (step : (StdoutWrite.block 2 Img.Fn.__stdout_write.b2 w m stack).blockStep Img.image =
      .kernel regs m (.block "__stdout_write" 2 3 stack)) (k : KernelData) :
    (StdoutWrite.block 2 Img.Fn.__stdout_write.b2 w k stack).step Img.image =
      .kernel regs k (.block "__stdout_write" 2 3 stack) := by
  apply KernelStep.instruction StdoutWrite.syscallSite
  rw [Thread.blockStep_enter StdoutWrite.lookup, Img.Fn.__stdout_write.b2_eval,
    Thread.transfer_call_sys] at step ⊢
  cases step
  rfl

private theorem runningInspection {l x w k st raw}
    (ag : Agrees Img.instrs.lifting x) (stack : ChatStack st)
    (run : Running x l.tid (StdoutWrite.block 2 Img.Fn.__stdout_write.b2 w k st))
    (step : (StdoutWrite.block 2 Img.Fn.__stdout_write.b2 w k st).step Img.image =
      .kernel raw k (.block "__stdout_write" 2 3 st)) :
    Inspection .pure l x := by
  have rel := (running_relation ag run).boundary
  obtain ⟨e, found, pc⟩ := rel.rip
  change Img.image.entry "__stdout_write" = some e at found
  cases Option.some.inj (StdoutWrite.placed.symm.trans found)
  change x.machine.RIP = 0x40f13a at pc
  have obs := Observe.decoded (pc := 0x40f13a) pc
    (by rw [← pc]; exact Observe.fetch ag run (by rw [pc]; decide) (by rw [pc]; decide)) probePC trivial
  have impossible {e} (reach : ∃ t, x.machine.external.task? l.tid = some t ∧ t.phase = .syscall e) : False := by
    obtain ⟨t, ht, user⟩ := run.user
    obtain ⟨t', ht', sys⟩ := reach
    cases Option.some.inj (ht.symm.trans ht')
    rw [user] at sys
    contradiction
  refine ⟨⟨?_, pc ▸ (by decide : MallocReach.ordinaryPC 0x40f13a = true), ?_⟩,
    fun _ h => impossible h.2.1, fun _ _ _ h => impossible h, ?_, ?_, .inl ⟨_, run⟩, ?_⟩
  · intro u ru
    cases ru.thread_eq run
    exact ⟨Or.inl (by decide : Certificates.ChatCode.Closure.chatMember "__stdout_write"), trivial, stack⟩
  · intro out other
    exact (by decide : "__stdout_write" ≠ "main") (congrArg Thread.fn (run.thread_eq other))
  · intro y i _ _ _
    refine ⟨by simp [Composition.callAt], ?_⟩
    intro p hp
    cases List.mem_singleton.mp hp
    exact obs
  · intro _ _ u v ru move _
    cases ru.thread_eq run
    rw [step] at move
    contradiction
  · intro u _ _ ru _
    cases ru.thread_eq run
    exact .syscall step StdoutWrite.syscallSite

private theorem pendingPC {x y tid w k st raw i}
    (ag : Agrees Img.instrs.lifting x)
    (run : Running x tid (StdoutWrite.block 2 Img.Fn.__stdout_write.b2 w k st))
    (inst : (StdoutWrite.block 2 Img.Fn.__stdout_write.b2 w k st).step Img.image =
      .kernel raw k (.block "__stdout_write" 2 3 st))
    (go : (linuxUserVM Img.image Img.instrs.knows).step x (.run i) = .next y []) :
    y.machine.RIP = Machine.syscallEntry := by
  obtain ⟨task, found, user⟩ := run.user
  have site := StdoutWrite.syscallSite
  obtain ⟨body, block, calls⟩ := site.block.callsSys
  have hat := (running_relation ag run).boundary
  have codeAt := hat.kernel_sys_code inst (hat.callsSys_body site.func block calls)
  have store := (running_relation ag run).store
  have actual := (ag.run_syscall run.current run.position found user
    (by simpa only [Thread.withStore_eq_self store] using inst) codeAt i).1
  change VM.step Img.image Img.instrs.knows x (.run i) = .next y [] at go
  rw [go] at actual
  cases actual
  exact (ag.machine ⟨_, _, run.position⟩).2.2.lstar

private theorem pendingInspection {l c raw st x live prior}
    (req : StdoutWrite.Operands c raw)
    (call : ProbeCall l c raw st x live prior) (pc : x.machine.RIP = Machine.syscallEntry) :
    Inspection .output l x ∧ ProbeSitePred l c st x := by
  obtain ⟨task, e, found, phase, _, _, _⟩ := call.pending.entry
  have site := ProbeSite.atPending call.pending found phase req call.number call.live
  have nr : pipeNumber e = 16 := by
    rw [pipeNumber, site.capture.number, site.operands.number]; rfl
  have notPipe : ¬ PendingPipe l x.machine e := by
    rintro ⟨_, _, (⟨h | h, _⟩ | h | h)⟩ <;> rw [nr] at h <;> cases h
  have eqEntry {entry'} (reached : ∃ t, x.machine.external.task? l.tid = some t ∧ t.phase = .syscall entry') :
      e = entry' := by
    obtain ⟨t, ht, he⟩ := reached
    cases Option.some.inj (found.symm.trans ht)
    exact Task.Phase.syscall.inj (phase.symm.trans he)
  have norun {t} (ru : Running x l.tid t) : False := by
    cases ru.position.symm.trans call.pending.position
  refine ⟨⟨⟨fun ru => (norun ru).elim, pc ▸ MallocReach.kernelEntryOrdinary, fun _ => norun⟩,
    fun _ h => False.elim (notPipe (eqEntry h.2.1 ▸ h)),
    fun _ _ _ reached => ⟨c, live, st, eqEntry reached ▸ site⟩,
    fun ru => (norun ru).elim, fun ru => (norun ru).elim, .inr ⟨_, _, _, _, _, call.pending⟩,
    fun ru _ => (norun ru).elim⟩,
    fun t _ _ ht hp _ => ⟨live, eqEntry ⟨t, ht, hp⟩ ▸ site⟩⟩

theorem probeImpl {l ds}
    (advance : Advance l ds)
    (pure : PureTransport l ds) :
    Probe l ds := by
  intro J c sp epoch a room stdoutFile _ childFacts visits p x st t cur chat guard en run
  obtain ⟨t0, w, raw, start0, ⟨n, _, path0⟩, sys0, saved, num, fd, cmd, ptr, entryDF⟩ :=
    StdoutWrite.requestDirection c room.file room.access []
  have req : StdoutWrite.Operands c raw := ⟨saved, num, fd, cmd, ptr⟩
  have outer : t0.stack = [] := Thread.enterFn_stack_eq start0
  have atEntry : t0.withStack (t0.stack ++ st) = t := by
    rw [outer, List.nil_append]
    rw [Thread.enterFn_stack (stack := []) st, start0] at en
    exact Option.some.inj en
  have sys : (StdoutWrite.block 2 Img.Fn.__stdout_write.b2 w (StdoutWrite.installed c) st).blockStep Img.image =
      .kernel raw (StdoutWrite.installed c) (.block "__stdout_write" 2 3 st) := by
    rw [Thread.blockStep_enter StdoutWrite.lookup, Img.Fn.__stdout_write.b2_eval,
      Thread.transfer_call_sys] at sys0 ⊢
    cases sys0; rfl
  -- Phase 1: pure prologue from block 0 to block 2 (installs __stdio_write and prepares ioctl)
  apply followStepsScoped pure cur .start probeSiteOfRunning path0
    (Llama2c.Main.Exit.NativeRegion.atFunction start0 (by decide) trivial) chat (atEntry.symm ▸ run)
  intro q1 y1 cur1 log1 time1 run1
  -- Phase 2: ioctl syscall at block 2 -> ENOTTY reply -> block 3
  let afterIoctl : ChatPred := fun q2 y2 =>
    ∃ probeBefore regs,
      Cursor l ds J visits q2 y2 ∧
      NativeReplies l (ds ++ p) (ds ++ q2) [(probeBefore, .reply [])] ∧
      Running y2 l.tid (StdoutWrite.block 3 Img.Fn.__stdout_write.b3 regs y2.machine.external st) ∧
      Output.FirstProbe.Probed a probeBefore y2.machine.external ∧
      Output.FirstProbe.ProbeAnswer c probeBefore ∧
      StdoutWrite.Saved c regs ∧
      word regs 0 = LinuxUser.Syscalls.Errno.ENOTTY.result ∧
      regs[22] = c.args[22]
  have phase2 : ScopedChunk .output l ds J visits (ProbeSitePred l c st) afterIoctl q1 y1 := by
    let live : ChatPred := fun q z =>
      Cursor l ds J visits q z ∧ NativeReplies l (ds ++ p) (ds ++ q) [] ∧
        ((Running z l.tid (StdoutWrite.block 2 Img.Fn.__stdout_write.b2 w z.machine.external st) ∧
            TimersExpired (StdoutWrite.installed c) z.machine.external) ∨
          (∃ captured prior, ProbeCall l c raw st z captured prior ∧ z.machine.RIP = Machine.syscallEntry))
    refine ⟨live, ⟨cur1, log1, .inl ⟨run1, time1⟩⟩, ?_⟩
    rintro q z ⟨cursor, hist, h⟩
    have log (d) : NativeReplies l (ds ++ p) (ds ++ (q ++ [d])) (replyAfter [] z.machine d) := by
      simpa only [List.append_assoc, cursor.machine] using hist.step d
    rcases h with ⟨ru, times⟩ | ⟨captured, prior, call, pc⟩
    · have inst := kernelStepAt sys z.machine.external
      have insp := runningInspection cursor.agrees chat ru inst
      refine ⟨⟨⟨cursor, insp.ofPure⟩, probeSiteOfRunning ru⟩, ?_⟩
      intro d y away go eff
      have next := advance cursor (insp.source cursor.phys) away go eff
      rcases cursor.agrees.lone_call Img.instrs ru cursor.phys.only inst StdoutWrite.syscallSite d with
        bad | ⟨rfl, sched⟩ | ⟨i, y', rfl, actual, ag, alone, ph, v, pend, num, keep⟩ |
        ⟨file, answers, rfl, _⟩ | ⟨pid, rfl, _⟩ | ⟨id, event, rfl, _⟩ | ⟨_, rfl, _⟩
      · rw [go] at bad; cases bad
      · rw [go] at sched; cases sched
        exact .inl ⟨next, log _, .inl ⟨ru, times⟩⟩
      · rw [go] at actual; cases actual
        exact .inl ⟨next, log _, .inr ⟨v, _, ⟨ag, pend, num, keep, alone, times, ph⟩,
          pendingPC cursor.agrees ru inst go⟩⟩
      · rcases cursor.agrees.trigger_every file answers with bad | ⟨opened, state, dl, tm, found, tag, armed, actual, _⟩
        · rw [go] at bad; cases bad
        rw [actual] at go; cases go
        exact .inl ⟨next, log _, .inl ⟨ru.expired file state dl tm, times.appendExpiry tm found tag armed⟩⟩
      · have bad := engine_reap_noExternalZombie (p := P) pid cursor.phys.noExternalZombie
        rw [(step_next go).1] at bad; cases bad
      · have bad := engine_network_absent (p := P) id event (cursor.phys.kernel.socketAbsent id)
        rw [(step_next go).1] at bad; cases bad
      · exact (externalPipeEnd_ne_next go).elim
    · obtain ⟨insp, site⟩ := pendingInspection req call pc
      refine ⟨⟨⟨cursor, insp⟩, site⟩, ?_⟩
      intro d y away go eff
      have next := advance cursor (insp.source cursor.phys) away go eff
      rcases call.pending.any cursor.agrees d with bad | ⟨rfl, sched⟩ | ⟨answers, rfl⟩ |
        ⟨file, answers, rfl, _⟩ | ⟨pid, rfl, _⟩ | ⟨id, event, rfl, _⟩ | ⟨_, rfl, _⟩
      · rw [go] at bad; cases bad
      · rw [go] at sched; cases sched
        exact .inl ⟨next, log _, .inr ⟨_, _, call, pc⟩⟩
      · have args := req.capture call.number call.live
        obtain ⟨descriptor, quiet, plain, handler⟩ := room.kernel.pending call.ready call.phase
        obtain ⟨_, every⟩ := Output.stdoutProbeReply call.agrees call.pending args descriptor quiet plain handler call.alone
        cases answers with
        | cons hd tl =>
          have dispatch := Llama2c.Main.Exit.stdoutProbeDispatch call.pending.current descriptor plain
            (callArguments captured) args.fd args.command (hd :: tl) profileCpu
          have reject := call.pending.reply_input (K := Img.instrs.knows) quiet (by rw [args.number]; simpa using dispatch)
          rw [reject] at go; cases go
        | nil =>
          rcases every [] with reject | ⟨regs, y', returned, back⟩
          · rw [reject] at go; cases go
          · cases back.step.symm.trans go
            obtain ⟨task, ref, found, nr, arguments⟩ := call.pending.madeCall
            have allowed : Spec.Llama2c.ttyArgsOk 16 (callArguments captured) = true := by
              change (((callArguments captured).arg1 == 1) && ((callArguments captured).arg2 == 0x5413)) = true
              rw [args.fd, args.command]; decide
            have answer : Output.FirstProbe.ProbeAnswer c z.machine :=
              ⟨callArguments captured, ⟨task, ref, found, nr.trans args.number, arguments⟩,
                ⟨args.fd, args.command, args.pointer, allowed⟩, by
                  simpa using Llama2c.Main.Exit.stdoutProbeDispatch call.pending.current descriptor plain
                    (callArguments captured) args.fd args.command [] profileCpu⟩
            have liveRegs : StdoutWrite.Saved c regs := by
              apply args.toSaved.ofRegisters
              intro i member hi
              apply returned.2 i hi <;> intro same <;> subst i <;> contradiction
            have df : regs[22] = c.args[22] :=
              (returned.2 22 (by decide) (by decide) (by decide) (by decide)).trans
                ((call.live 22 (by decide) (by decide +kernel)).trans entryDF)
            exact .inr ⟨z.machine, regs, next, log (.reply []), back.running,
              ⟨call.pending.current, ⟨prior, call.ready, call.phase⟩, back.store⟩,
              answer, liveRegs, congrArg (Value.get 64) returned.1, df⟩
      · rcases cursor.agrees.trigger_every file answers with bad | ⟨opened, state, dl, tm, found, tag, armed, actual, _⟩
        · rw [go] at bad; cases bad
        rw [actual] at go; cases go
        have keeps : ExpiryKeeps (TimersExpired (StdoutWrite.installed c)) :=
          fun _ _ _ _ _ time hf ht hs el => el.appendExpiry time hf ht hs
        exact .inl ⟨next, log _, .inr ⟨_, _, CallAt.expired Img.instrs call keeps tm found tag armed, pc⟩⟩
      · have bad := engine_reap_noExternalZombie (p := P) pid cursor.phys.noExternalZombie
        rw [(step_next go).1] at bad; cases bad
      · have bad := engine_network_absent (p := P) id event (cursor.phys.kernel.socketAbsent id)
        rw [(step_next go).1] at bad; cases bad
      · exact (externalPipeEnd_ne_next go).elim
  apply NativePrompt.bind phase2
  -- Phase 3: pure handoff from block 3 to __stdio_write entry
  rintro q2 y2 ⟨probeBefore, regs, cur2, log2, run2, io, answer, liveRegs, val, df⟩
  obtain ⟨prior, elapsed, phase⟩ := io.entered
  have changePhase := phase.trans io.resumed
  have current := phase.current.symm.trans io.current
  have space : Memory.space y2.machine.external = Memory.space c.mem :=
    (congrArg (·.getD {}) ((changePhase.memory current).1.trans elapsed.memory.1)).trans
      (StdoutWrite.installedFrame c).space
  have write {addr n} (w : Writable Img.code c.mem addr n) : Writable Img.code y2.machine.external addr n :=
    ⟨w.1, Accessible.of_space' space w.2.1, fun addr' ha => Apart.of_space' space (w.2.2 addr' ha)⟩
  obtain ⟨inner, tIn0, child, entered0, ⟨n3, _, path3⟩, innerDF⟩ :=
    StdoutWrite.handoffDirection liveRegs val (write (room.access.writeAt 144 4 (by decide) (by decide)))
      (write room.spill) []
  apply followStepsScoped pure cur2 log2 probeSiteOfRunning path3
    (Llama2c.Main.Exit.NativeRegion.atBlock (Thread.enter_of_blocks StdoutWrite.lookup (b := 3)
      (body := Img.Fn.__stdout_write.b3 Img.place___stdout_write) rfl _ _ []) (by decide) trivial) chat run2
  intro q3 y3 cur3 log3 time3 run3
  -- Phase 4: child __stdio_write at the retimed store
  have timeIn : TimersExpired inner.mem y3.machine.external := Thread.enterFn_store entered0 ▸ time3
  have entered : Thread.enterFn Img.image "__stdio_write" inner.args inner.mem (StdoutWrite.frames st) =
      some (tIn0.withStack (tIn0.stack ++ st)) := by
    rw [Thread.enterFn_stack (stack := StdoutWrite.frames []) (StdoutWrite.frames st),
      entered0, Thread.enterFn_stack_eq entered0]
    rfl
  have entered' : Thread.enterFn Img.image "__stdio_write" inner.args y3.machine.external (StdoutWrite.frames st) =
      some ((tIn0.withStack (tIn0.stack ++ st)).withStore y3.machine.external) := by
    exact Llama2c.Main.Exit.enterOn entered _
  obtain ⟨ready, away⟩ := room.child probeBefore y2.machine.external io inner child
  obtain ⟨childPriv, childCredit⟩ := childFacts probeBefore y2.machine.external inner io child
  let inner' : Call := {inner with mem := y3.machine.external}
  have ready' : PipeWrite.WriterEntry ⟨inner', 1, l.ports.sink, sp, l.tid⟩ :=
    writerEntryTimers timeIn ready
  have target' : WriteRequest.file inner' = Musl.Stdio.stdout := child.file.trans stdoutFile
  have priv' : PrivateRanges inner'.mem (WriteRequest.footprint inner') :=
    privateRangesTimers timeIn childPriv
  have credit' := creditTimers timeIn childCredit
  have guard' : ReturnGuard inner' (StdoutWrite.frames st) :=
    returnGuardTimers timeIn (ReturnGuard.probeWriter child (write room.spill) st)
  have chat' : ChatStack (StdoutWrite.frames st) := by
    change ChatStack ([Frame.call "__stdout_write" 6 (some ⟨64, 0x40f15a⟩)] ++ st)
    apply Frames.chatStack _ chat
    intro fr hfr
    obtain rfl := List.mem_singleton.mp hfr
    exact ⟨"__stdout_write", 6, some ⟨64, 0x40f15a⟩, rfl, by decide⟩
  have childSlice := mapSite (site₂ := ProbeSitePred l c st)
    (stdoutWriterStrong advance pure ready' target' priv' credit' cur3 chat' guard' entered' run3)
    (fun h task e curH foundH phaseH notPipe => False.elim (notPipe (h.2 task e curH foundH phaseH)))
  apply NativePrompt.bind childSlice
  -- Phase 5: __stdout_write epilogue at block 6 through RET
  rintro q4 y4 ⟨oW, rsW, uW, childLog, postW', retW, run4, cur4⟩
  have postW : PipeWrite.pipeWriteSpec.post (a.writer inner) oW rsW :=
    writerPostBeforeTimers timeIn postW'
  have log4 : NativeReplies l (ds ++ p) (ds ++ q4) ((probeBefore, .reply []) :: rsW) := by
    simpa only [List.singleton_append] using joinReplies log3 childLog
  obtain ⟨tag, view, original, timers⟩ :=
    Output.firstWriterFrame room.timers elapsed changePhase current child room.ret room.spill room.apart
  obtain ⟨writeBefore, answers, rawW, kernel, receipt, effect, boundary⟩ :=
    Output.writerBoundaryAtReturn postW ready.scratch
  obtain ⟨back, final, ep, abi, rax, store, timed⟩ :=
    Output.firstAfterWriter st room.ret child tag view original away timers boundary
  cases Thread.Outcome.next.inj (retW.symm.trans back)
  have flag := Compute.Forward.Run.returnedDF ProvableZdr.Llama2c.Basic.Direction.frozen StdoutWrite.lookup
    (b := 6) (body := Img.Fn.__stdout_write.b6 Img.place___stdout_write) rfl ep
  have callbackDF : oW.values[22] = inner.args[22] := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, last⟩ := postW; exact last
  obtain ⟨v, ret⟩ := ReturnGuard.next guard abi
  apply finishPureEndScoped pure cur4 log4 probeSiteOfRunning ep
    (Llama2c.Main.Exit.NativeRegion.atBlock (Thread.enter_of_blocks StdoutWrite.lookup (b := 6)
      (body := Img.Fn.__stdout_write.b6 Img.place___stdout_write) rfl _ _ []) (by decide) trivial) rfl chat run4 ret
  intro q5 y5 u5 cur5 log5 last ret5 run5
  exact ⟨{final with store := y5.machine.external}, (probeBefore, .reply []) :: rsW, u5, log5,
    ⟨abi, flag.trans (callbackDF.trans (innerDF.trans df)), probeBefore, y2.machine.external, inner, oW, rsW, kernel,
      rfl, answer, io, child, postW, rax, store ▸ last, timed.afterExpiry last,
      writeBefore, answers, rawW, receipt, effect⟩,
    ret5, run5, cur5⟩

end ProvableZdr.Llama2c.Parts.ChatLoop.StdoutProbe

namespace ProvableZdr.Llama2c.Parts.ChatLoop
open LinuxUser Composition Concrete Llama2c.ChatLoop Mallocng Parts.Chat
open Parts.Chat.NativePrompt

/-- Follow the first-use ioctl, its child writer and the original RET. -/
theorem stdoutProbe {l ds}
    (advance : Advance l ds)
    (pure : PureTransport l ds)
    (writer : Writer l ds) :
    Probe l ds := by
  -- The child proof also rules out non-pipe syscalls at every writer prefix.
  clear writer
  exact StdoutProbe.probeImpl advance pure

end ProvableZdr.Llama2c.Parts.ChatLoop
