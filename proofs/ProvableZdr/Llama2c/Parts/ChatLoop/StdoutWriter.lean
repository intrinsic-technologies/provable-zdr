import ProvableZdr.Llama2c.Parts.ChatLoop.StdoutWriter.Pure
import ProvableZdr.Llama2c.Musl.Stdio.PipeWrite.Calls

namespace ProvableZdr.Llama2c.Parts.ChatLoop.StdoutWriter

open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Concrete CallLegs Mallocng Llama2c.ChatLoop Musl.Stdio
open Parts.Chat Parts.Chat.NativePrompt ScratchDepth.Interior Llama2c.Main.BuildTokenizerSampler

set_option maxRecDepth 24000
set_option maxHeartbeats 4000000

/-- Strengthened waiting-state site predicate for `__stdio_write`: identifies
    both the `WriterSite` on pipe syscalls and excludes non-pipe syscalls. -/
def WriterStrongSite (l : Launch) (c : Call) (st : Public.Frames) (sp : AddressSpace)
    (y : State Img.image) : Prop :=
  (∀ e, PendingPipe l y.machine e → ∃ regs, WriterSite l y e c regs st sp) ∧
  (∀ task e, y.machine.external.current = some l.tid →
    y.machine.external.task? l.tid = some task → task.phase = .syscall e →
    PendingPipe l y.machine e)

theorem writerStrongSiteOfRunning {l c st sp y tr} (run : Running y l.tid tr) :
    WriterStrongSite l c st sp y := by
  have noSys {e} (reach : ∃ t, y.machine.external.task? l.tid = some t ∧ t.phase = .syscall e) : False := by
    obtain ⟨t, ht, user⟩ := run.user
    obtain ⟨t', ht', sys⟩ := reach
    cases Option.some.inj (ht.symm.trans ht')
    rw [user] at sys
    contradiction
  exact ⟨fun _ h => (noSys h.2.1).elim, fun t _ _ ht hp => (noSys ⟨t, ht, hp⟩).elim⟩

abbrev SiteCall (l : Launch) (c : Call) (raw : Regs) (stack : Public.Frames)
    (x : State Img.image) (regs : Regs) (k : KernelData) :=
  CallAt Img.instrs.lifting l.tid raw (Img.Fn.__stdio_write.ir Img.place___stdio_write)
    "__stdio_write" 11 12 stack (TimersExpired (WriteRequest.prepared c)) x regs k

private theorem writerPlaced :
    Img.image.entry "__stdio_write" = some ⟨Img.Fn.__stdio_write.fn, Img.place___stdio_write⟩ :=
  Image.ofList_entry (code := Img.code) Img.namesNodup
    (e := ⟨Img.Fn.__stdio_write.fn, Img.place___stdio_write⟩)
    (i := Img.entries.findIdx (fun e => e.fn.name == "__stdio_write")) rfl

private theorem writePC : Observe.checkedPC 0x40f0d3 = true := by
  delta Observe.checkedPC X86.Decode.selectForm X86.Syntax.Form.ofNames
  simp only [← Array.findSome?_toList]
  decide +kernel

private theorem kernelStepAt {w regs stack} {m : KernelData}
    (step : (WriteRequest.block 11 Img.Fn.__stdio_write.b11 w m stack).blockStep Img.image =
      .kernel regs m (.block "__stdio_write" 11 12 stack)) (k : KernelData) :
    (WriteRequest.block 11 Img.Fn.__stdio_write.b11 w k stack).step Img.image =
      .kernel regs k (.block "__stdio_write" 11 12 stack) := by
  apply KernelStep.instruction WriteRequest.syscallSite
  rw [Thread.blockStep_enter WriteRequest.lookup, Img.Fn.__stdio_write.b11_eval,
    Thread.transfer_call_sys] at step ⊢
  cases step
  rfl

private theorem runningInspection {l x w k st raw}
    (ag : Agrees Img.instrs.lifting x) (stack : ChatStack st)
    (run : Running x l.tid (WriteRequest.block 11 Img.Fn.__stdio_write.b11 w k st))
    (step : (WriteRequest.block 11 Img.Fn.__stdio_write.b11 w k st).step Img.image =
      .kernel raw k (.block "__stdio_write" 11 12 st)) :
    Inspection .pure l x := by
  have rel := (running_relation ag run).boundary
  obtain ⟨e, found, pc⟩ := rel.rip
  change Img.image.entry "__stdio_write" = some e at found
  cases Option.some.inj (writerPlaced.symm.trans found)
  change x.machine.RIP = 0x40f0d3 at pc
  have obs := Observe.decoded (pc := 0x40f0d3) pc
    (by rw [← pc]; exact Observe.fetch ag run (by rw [pc]; decide) (by rw [pc]; decide)) writePC trivial
  have impossible {e} (reach : ∃ t, x.machine.external.task? l.tid = some t ∧ t.phase = .syscall e) : False := by
    obtain ⟨t, ht, user⟩ := run.user
    obtain ⟨t', ht', sys⟩ := reach
    cases Option.some.inj (ht.symm.trans ht')
    rw [user] at sys
    contradiction
  refine ⟨⟨?_, pc ▸ (by decide : MallocReach.ordinaryPC 0x40f0d3 = true), ?_⟩,
    fun _ h => impossible h.2.1, fun _ _ _ h => impossible h, ?_, ?_, .inl ⟨_, run⟩, ?_⟩
  · intro u ru
    cases ru.thread_eq run
    exact ⟨Or.inl (by decide : Certificates.ChatCode.Closure.chatMember "__stdio_write"), trivial, stack⟩
  · intro out other
    exact (by decide : "__stdio_write" ≠ "main") (congrArg Thread.fn (run.thread_eq other))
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
    exact .syscall step WriteRequest.syscallSite

private theorem pendingPC {x y tid w k st raw i}
    (ag : Agrees Img.instrs.lifting x)
    (run : Running x tid (WriteRequest.block 11 Img.Fn.__stdio_write.b11 w k st))
    (inst : (WriteRequest.block 11 Img.Fn.__stdio_write.b11 w k st).step Img.image =
      .kernel raw k (.block "__stdio_write" 11 12 st))
    (go : (linuxUserVM Img.image Img.instrs.knows).step x (.run i) = .next y []) :
    y.machine.RIP = Machine.syscallEntry := by
  obtain ⟨task, found, user⟩ := run.user
  have site := WriteRequest.syscallSite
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

private theorem pendingInspection {l c sp raw st x live prior}
    (entry : PipeWrite.WriterEntry ⟨c, 1, l.ports.sink, sp, l.tid⟩)
    (req : WriteRequest.Request c 1 (WriteRequest.iovAddr c) (WriteRequest.iovCount c)
      (WriteRequest.buffered c + WriteRequest.count c) raw)
    (credit : ∀ prior k, TimersExpired (WriteRequest.prepared c) prior → PhaseChanged prior k l.tid →
      (Spec.Llama2c.pipeBytes {l.initial with external := k} l.ports.sink).length +
        stderrPending {l.initial with external := k} + WriteRequest.byteCount c ≤ Spec.Llama2c.outMax)
    (call : SiteCall l c raw st x live prior) (pc : x.machine.RIP = Machine.syscallEntry) :
    Inspection .output l x ∧ WriterStrongSite l c st sp x := by
  obtain ⟨task, e, found, phase, _, _, _⟩ := call.pending.entry
  have request := req.capture call.number call.live
  have paid : (Spec.Llama2c.pipeBytes x.machine l.ports.sink).length +
      stderrPending x.machine + WriteRequest.byteCount c ≤ Spec.Llama2c.outMax :=
    credit prior x.machine.external call.ready call.phase
  have site := WriterSite.atPending call.pending found phase entry call.ready call.phase request paid
  have eqEntry {entry'} (reached : ∃ t, x.machine.external.task? l.tid = some t ∧ t.phase = .syscall entry') :
      e = entry' := by
    obtain ⟨t, ht, he⟩ := reached
    cases Option.some.inj (found.symm.trans ht)
    exact Task.Phase.syscall.inj (phase.symm.trans he)
  have nr : pipeNumber e = Spec.Llama2c.SYS_writev := by
    rw [pipeNumber, site.capture.number, request.number]; rfl
  have pp : PendingPipe l x.machine e :=
    ⟨call.pending.current, ⟨task, found, phase⟩, .inr (.inr nr)⟩
  have norun {t} (ru : Running x l.tid t) : False := by
    cases ru.position.symm.trans call.pending.position
  refine ⟨⟨⟨fun ru => (norun ru).elim, pc ▸ MallocReach.kernelEntryOrdinary, fun _ => norun⟩,
    fun _ h => ⟨c, live, st, sp, eqEntry h.2.1 ▸ site⟩,
    fun _ _ no reached => False.elim (no (eqEntry reached ▸ pp)),
    fun ru => (norun ru).elim, fun ru => (norun ru).elim, .inr ⟨_, _, _, _, _, call.pending⟩,
    fun ru _ => (norun ru).elim⟩,
    fun _ h => ⟨live, eqEntry h.2.1 ▸ site⟩,
    fun t _ _ ht hp => eqEntry ⟨t, ht, hp⟩ ▸ pp⟩

/-- Strengthened version of `Writer l ds` whose waiting-state site predicate
    additionally certifies that every pending syscall inside `__stdio_write` is a pipe syscall. -/
theorem stdoutWriterStrong {l ds}
    (advance : Advance l ds)
    (pure : PureTransport l ds) :
    ∀ {J c sp}, let a : PipeWrite.Writer := ⟨c, 1, l.ports.sink, sp, l.tid⟩
      PipeWrite.WriterEntry a → WriteRequest.file c = Musl.Stdio.stdout →
      PrivateRanges c.mem (WriteRequest.footprint c) →
      (∀ prior k, TimersExpired (WriteRequest.prepared c) prior → PhaseChanged prior k l.tid →
        (Spec.Llama2c.pipeBytes {l.initial with external := k} l.ports.sink).length +
          stderrPending {l.initial with external := k} + WriteRequest.byteCount c ≤ Spec.Llama2c.outMax) →
      Callee .output l ds J "__stdio_write" c (PipeWrite.pipeWriteSpec.post a)
        (fun st y => WriterStrongSite l c st sp y) := by
  intro J c sp a entry _ _ credit visits p x st t cur chat guard en run
  obtain ⟨t0, w, raw, start0, ⟨n, _, path0⟩, sys0, req, entryFlag⟩ :=
    WriteRequest.requestDirection c entry.input []
  have outer : t0.stack = [] := Thread.enterFn_stack_eq start0
  have atEntry : t0.withStack (t0.stack ++ st) = t := by
    rw [outer, List.nil_append]
    rw [Thread.enterFn_stack (stack := []) st, start0] at en
    exact Option.some.inj en
  have sys : (WriteRequest.block 11 Img.Fn.__stdio_write.b11 w (WriteRequest.prepared c) st).blockStep Img.image =
      .kernel raw (WriteRequest.prepared c) (.block "__stdio_write" 11 12 st) := by
    rw [Thread.blockStep_enter WriteRequest.lookup, Img.Fn.__stdio_write.b11_eval,
      Thread.transfer_call_sys] at sys0 ⊢
    cases sys0; rfl
  -- Phase 1: pure prologue from block 0 to block 11
  apply followStepsScoped pure cur .start writerStrongSiteOfRunning path0
    (Llama2c.Main.Exit.NativeRegion.atFunction start0 (by decide) trivial) chat (atEntry.symm ▸ run)
  intro q1 y1 cur1 log1 time1 run1
  -- Phase 2: writev syscall at block 11 -> reply -> block 12
  let afterReply : ChatPred := fun q2 y2 =>
    ∃ before answers rawRet kernel w2 mid,
      Cursor l ds J visits q2 y2 ∧
      NativeReplies l (ds ++ p) (ds ++ q2) [(before, .reply answers)] ∧
      Running y2 l.tid (WriteRequest.block 12 Img.Fn.__stdio_write.b12 w2 y2.machine.external st) ∧
      ExecWithin Img.image 39 (WriteRequest.block 12 Img.Fn.__stdio_write.b12 w2 y2.machine.external []) mid ∧
      PipeWrite.Post c 1 l.ports.sink l.tid before rawRet kernel y2.machine.external w2 mid ∧
      PipeWrite.WriteAnswer before answers rawRet kernel ∧
      mid.values[22] = c.args[22]
  have phase2 : ScopedChunk .output l ds J visits (WriterStrongSite l c st sp) afterReply q1 y1 := by
    let live : ChatPred := fun q z =>
      Cursor l ds J visits q z ∧ NativeReplies l (ds ++ p) (ds ++ q) [] ∧
        ((Running z l.tid (WriteRequest.block 11 Img.Fn.__stdio_write.b11 w z.machine.external st) ∧
            TimersExpired (WriteRequest.prepared c) z.machine.external) ∨
          (∃ captured prior, SiteCall l c raw st z captured prior ∧ z.machine.RIP = Machine.syscallEntry))
    refine ⟨live, ⟨cur1, log1, .inl ⟨run1, time1⟩⟩, ?_⟩
    rintro q z ⟨cursor, hist, h⟩
    have log (d) : NativeReplies l (ds ++ p) (ds ++ (q ++ [d])) (replyAfter [] z.machine d) := by
      simpa only [List.append_assoc, cursor.machine] using hist.step d
    rcases h with ⟨ru, times⟩ | ⟨captured, prior, call, pc⟩
    · have inst := kernelStepAt sys z.machine.external
      have insp := runningInspection cursor.agrees chat ru inst
      refine ⟨⟨⟨cursor, insp.ofPure⟩, writerStrongSiteOfRunning ru⟩, ?_⟩
      intro d y away go eff
      have next := advance cursor (insp.source cursor.phys) away go eff
      rcases cursor.agrees.lone_call Img.instrs ru cursor.phys.only inst WriteRequest.syscallSite d with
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
    · obtain ⟨insp, strongSite⟩ := pendingInspection entry req credit call pc
      refine ⟨⟨⟨cursor, insp⟩, strongSite⟩, ?_⟩
      intro d y away go eff
      have next := advance cursor (insp.source cursor.phys) away go eff
      rcases call.pending.any cursor.agrees d with bad | ⟨rfl, sched⟩ | ⟨answers, rfl⟩ |
        ⟨file, answers, rfl, _⟩ | ⟨pid, rfl, _⟩ | ⟨id, event, rfl, _⟩ | ⟨_, rfl, _⟩
      · rw [go] at bad; cases bad
      · rw [go] at sched; cases sched
        exact .inl ⟨next, log _, .inr ⟨_, _, call, pc⟩⟩
      · have request := req.capture call.number call.live
        obtain ⟨_, all⟩ := PipeWrite.callbackAnswered call.agrees call.alone call.pending call.ready call.phase
          request entry.input entry.source entry.scratch entry.pipe entry.ret
        rcases all answers with reject | ⟨rawRet, kernel, w2, y', mid, resume, returned, dispatch, execution, post⟩
        · rw [reject] at go; cases go
        · cases resume.step.symm.trans go
          obtain ⟨task, ref, found, nr, argsAt⟩ := call.pending.madeCall
          have answered : PipeWrite.WriteAnswer z.machine answers rawRet kernel :=
            ⟨callArguments captured, ⟨task, ref, found, nr.trans request.number, argsAt ▸ rfl⟩,
              request.allowed, dispatch⟩
          have enterTail : Thread.enter Img.image "__stdio_write" 12 w2 y.machine.external [] =
              some (WriteRequest.block 12 Img.Fn.__stdio_write.b12 w2 y.machine.external []) := by
            rw [Thread.enter_of_func WriteRequest.lookup]; rfl
          have flag := (Direction.within (by decide) enterTail execution).trans
            ((returned.2 22 (by decide) (by decide) (by decide) (by decide)).trans
              ((call.live 22 (by decide) (by decide +kernel)).trans entryFlag))
          exact .inr ⟨z.machine, answers, rawRet, kernel, w2, mid, next, log (.reply answers),
            resume.running, execution, post, answered, flag⟩
      · rcases cursor.agrees.trigger_every file answers with bad | ⟨opened, state, dl, tm, found, tag, armed, actual, _⟩
        · rw [go] at bad; cases bad
        rw [actual] at go; cases go
        have keeps : ExpiryKeeps (TimersExpired (WriteRequest.prepared c)) :=
          fun _ _ _ _ _ time hf ht hs el => el.appendExpiry time hf ht hs
        exact .inl ⟨next, log _, .inr ⟨_, _, CallAt.expired Img.instrs call keeps tm found tag armed, pc⟩⟩
      · have bad := engine_reap_noExternalZombie (p := P) pid cursor.phys.noExternalZombie
        rw [(step_next go).1] at bad; cases bad
      · have bad := engine_network_absent (p := P) id event (cursor.phys.kernel.socketAbsent id)
        rw [(step_next go).1] at bad; cases bad
      · exact (externalPipeEnd_ne_next go).elim
  apply NativePrompt.bind phase2
  -- Phase 3: pure epilogue from block 12 through RET
  rintro q2 y2 ⟨before, answers, rawRet, kernel, w2, mid, cur2, log2, run2, execution, post, answered, flag⟩
  obtain ⟨v, ret⟩ := ReturnGuard.next guard post.returned.abi
  apply finishPureEndScoped pure cur2 log2 writerStrongSiteOfRunning execution
    (Llama2c.Main.Exit.NativeRegion.atBlock (Thread.enter_of_blocks WriteRequest.lookup (b := 12)
      (body := Img.Fn.__stdio_write.b12 Img.place___stdio_write) rfl _ _ []) (by decide) trivial) rfl chat run2 ret
  intro q3 y3 u3 cur3 log3 elapsed ret3 run3
  exact ⟨{mid with store := y3.machine.external}, [(before, .reply answers)], u3, log3,
    ⟨before, answers, rawRet, kernel, y2.machine.external, w2, mid, rfl, post, answered, rfl, elapsed, flag⟩,
    ret3, run3, cur3⟩

end ProvableZdr.Llama2c.Parts.ChatLoop.StdoutWriter

namespace ProvableZdr.Llama2c.Parts.ChatLoop
open LinuxUser Composition Concrete Llama2c.ChatLoop Mallocng Parts.Chat
open Parts.Chat.NativePrompt StdoutWriter

/-- Follow the installed stdout callback through its captured writev and RET. -/
theorem stdoutWriterCall {l ds}
    (advance : Advance l ds)
    (pure : PureTransport l ds) :
    Writer l ds := by
  intro J c sp a entry target priv credit visits p x st t cur chat guard en run
  exact mapSite (stdoutWriterStrong advance pure entry target priv credit cur chat guard en run)
    (fun h => h.1)

end ProvableZdr.Llama2c.Parts.ChatLoop
