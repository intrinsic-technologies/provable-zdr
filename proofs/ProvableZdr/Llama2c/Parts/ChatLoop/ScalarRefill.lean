import ProvableZdr.Llama2c.ChatLoop.NativePrompt.Calls

namespace ProvableZdr.Llama2c.Parts.ChatLoop.ScalarRefill

open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Concrete CallLegs Mallocng Llama2c.ChatLoop Musl.Stdio
open Parts.Chat Parts.Chat.NativePrompt

private theorem expireOutcome {l c s ans u t e r pipe copied value file opened st dl}
    (h : Prompt.ScalarReadOutcome l c s ans u t e r pipe copied value)
    (tm : TimeState) (found : t.external.openFiles.openFiles.get? file = some opened)
    (target : opened.target = .timerfd st) (armed : st.timer = .armed dl) :
    Prompt.ScalarReadOutcome l c s ans u
      {t with external := expiredKernel t.external file st dl tm} e r pipe copied value := by
  have time := (TimersExpired.refl t.external).appendExpiry tm found target armed
  refine { h with
    copy := { h.copy with }
    pipes := Llama2c.Main.BuildTokenizerSampler.pipeFrameAfterExpiry dl tm h.pipes found target
    afterQuiet := currentQuiet_expiredKernel h.afterQuiet file st dl tm
    afterPlain := noKvm_expiredKernel h.afterPlain file st dl tm
    afterHandler := fun bad => h.afterHandler ((handlerAt_expiredKernel file st dl tm).mp bad)
    afterStaticFile := fun id f hf ht => timers_static_lookup time (h.afterStaticFile id f hf ht) ht
    afterTableQuiet := fun q => ((⟨.refl _, h.afterTableQuiet q⟩ : Output.VisitTimers t.external t.external).afterExpiry time).quiet
    afterFaultProcess := fun q => (h.afterFaultProcess q).ofTables rfl rfl rfl rfl }

private def Post (l : Launch) (c : Call) (stack : Public.Frames)
    (events : Public.Replies) (v : Thread KernelData) : Prop :=
  ∃ s ans u e r pipe copied value, events = [(s, .reply ans)] ∧
    Prompt.ScalarReadOutcome l c s ans u {l.initial with external := v.cursor.store} e r pipe copied value ∧
    v = (ReadReply.fromKernel true u v.cursor.store).withStack stack

private theorem stopped {l c st ev v} (post : Post l c st ev v) :
    CallsSegment Img.instrs.lifting l.tid (fun s d => [(s,d)]) (Post l c st) 0 ev v := by
  refine ⟨fun _ => Post l c st, fun _ _ _ h => .inl h, ?_, post⟩
  rintro _ _ a t file opened state deadline time ⟨s, ans, u, e, r, pipe, n, val, eq, out, back⟩ hf ht hs
  exact ⟨s, ans, u, e, r, pipe, n, val, eq, expireOutcome out time hf ht hs,
    congrArg (fun v : Thread KernelData => v.withStore (expiredKernel t.cursor.store file state deadline time)) back⟩

abbrev SiteCall (l : Launch) (c : Call) (raw : Regs) (stack : Public.Frames)
    (x : State Img.image) (regs : Regs) (k : KernelData) :=
  CallAt Img.instrs.lifting l.tid raw (Img.Fn.__stdio_read.ir Img.place___stdio_read)
    "__stdio_read" 9 10 stack (TimersExpired (ReadRequest.prepared c 0x4177e8)) x regs k

theorem kernelStepAt {w regs stack} {m : KernelData}
    (step : (ReadRequest.atSite true w m stack).blockStep Img.image =
      .kernel regs m (.block "__stdio_read" 9 10 stack)) (k : KernelData) :
    (ReadRequest.atSite true w k stack).step Img.image = .kernel regs k (.block "__stdio_read" 9 10 stack) := by
  apply KernelStep.instruction (ReadRequest.syscallSite true)
  simp only [ReadRequest.atSite, ↓reduceIte] at step ⊢
  rw [Thread.blockStep_enter (ReadRequest.syscallSite true).func, Img.Fn.__stdio_read.b9_eval,
    Thread.transfer_call_sys] at step ⊢
  cases step
  rfl

/-- Specialize the two-decision read contract to a single reply observation.
    The zero remaining instruction budget forces the block-10 postcondition. -/
theorem atReply {l reader w regs stack x live k}
    (env : Prompt.ScalarReadEnv l reader)
    (pre : ReadRequest.Input reader (FileKind.buffer Musl.Stdio.stdin .stdin) 0)
    (step : (ReadRequest.atSite true w (ReadRequest.prepared reader 0x4177e8) stack).blockStep Img.image =
      .kernel regs (ReadRequest.prepared reader 0x4177e8) (.block "__stdio_read" 9 10 stack))
    (req : ReadRequest.Request reader (FileKind.buffer Musl.Stdio.stdin .stdin) 0 True regs)
    (call : SiteCall l reader regs stack x live k) {answers z}
    (go : (linuxUserVM Img.image Img.instrs.knows).step x (.reply answers) = .next z []) :
    ∃ u e r pipe copied value, Prompt.ScalarReadOutcome l reader x.machine answers u z.machine e r pipe copied value ∧
      Running z l.tid ((ReadReply.fromKernel true u z.machine.external).withStack stack) := by
  have segment := Prompt.scalarReadSyscall (L := Img.instrs.lifting) (acc := []) (b := 0)
    (obs := fun s d => [(s,d)]) (Q := Post l reader stack) stack env pre step req
    (fun s ans u t e r pipe n val out => stopped ⟨s, ans, u, e, r, pipe, n, val, rfl,
      { out with copy := { out.copy with }, pipes := { out.pipes with } }, rfl⟩)
  obtain ⟨I, progress, _, start⟩ := segment
  rcases progress _ _ _ start with done_ | ⟨_, _, _, move, _⟩ |
    ⟨n, raw, m, f, F, site, cont, frames, P, hn, keep, move, siteOk, ready, every, tail⟩
  · obtain ⟨_, _, _, _, _, _, _, _, bad, _⟩ := done_
    contradiction
  · rw [kernelStepAt step _] at move
    contradiction
  · rw [kernelStepAt step _] at move
    cases move
    have fn := Option.some.inj (siteOk.func.symm.trans (ReadRequest.syscallSite true).func)
    subst F
    have hc : CallAt Img.instrs.lifting l.tid regs _ "__stdio_read" 9 10 stack P x live k :=
      {call with ready := keep.along call.ready ready}
    rcases (every x live k hc).every answers with bad | ⟨z', v, actual, run, _⟩
    · rw [go] at bad
      contradiction
    rw [go] at actual
    cases actual
    have next := progress _ _ _ (tail x live k answers z v hc go run)
    rcases next with post | ⟨_, _, bad, _⟩ | ⟨_, _, _, _, _, _, _, _, _, bad, _⟩
    · obtain ⟨s, ans, u, e, r, pipe, n, val, eq, out, back⟩ := post
      cases eq
      have mem := (ScratchDepth.Interior.running_relation (call.agrees.of_step Img.instrs.runRule go) run).store
      rw [mem] at out back
      exact ⟨u, e, r, pipe, n, val, {out with copy := {out.copy with}, pipes := {out.pipes with}}, back ▸ run⟩
    · omega
    · omega

end ProvableZdr.Llama2c.Parts.ChatLoop.ScalarRefill

namespace ProvableZdr.Llama2c.Parts.ChatLoop.ScalarRefill
open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Concrete CallLegs Mallocng Llama2c.ChatLoop Musl.Stdio
open Parts.Chat Parts.Chat.NativePrompt ScratchDepth.Interior Llama2c.Main.BuildTokenizerSampler

set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

private theorem readPC : Observe.checkedPC 0x40efbd = true := by
  delta Observe.checkedPC X86.Decode.selectForm X86.Syntax.Form.ofNames
  simp only [← Array.findSome?_toList]
  decide +kernel

private theorem runningInspection {l x w k st raw}
    (ag : Agrees Img.instrs.lifting x) (stack : ChatStack st)
    (run : Running x l.tid (ReadRequest.atSite true w k st))
    (step : (ReadRequest.atSite true w k st).step Img.image = .kernel raw k (.block "__stdio_read" 9 10 st)) :
    Inspection .pure l x := by
  have rel := (running_relation ag run).boundary
  obtain ⟨e, found, pc⟩ := rel.rip
  change Img.image.entry "__stdio_read" = some e at found
  cases Option.some.inj ((show Img.image.entry "__stdio_read" = some ⟨Img.Fn.__stdio_read.fn,Img.place___stdio_read⟩ from rfl).symm.trans found)
  change x.machine.RIP = 0x40efbd at pc
  have obs := Observe.decoded (pc := 0x40efbd) pc (by rw [← pc]; exact Observe.fetch ag run (by rw [pc]; decide) (by rw [pc]; decide)) readPC trivial
  have impossible {e} (reach : ∃ t, x.machine.external.task? l.tid = some t ∧ t.phase = .syscall e) : False := by
    obtain ⟨t, ht, user⟩ := run.user
    obtain ⟨t', ht', sys⟩ := reach
    cases Option.some.inj (ht.symm.trans ht')
    rw [user] at sys
    contradiction
  refine ⟨⟨?_, pc ▸ (by decide : MallocReach.ordinaryPC 0x40efbd = true), ?_⟩,
    fun _ h => impossible h.2.1, fun _ _ _ h => impossible h, ?_, ?_, .inl ⟨_,run⟩, ?_⟩
  · intro u ru
    cases ru.thread_eq run
    exact ⟨Or.inl (by decide : Certificates.ChatCode.Closure.chatMember "__stdio_read"), trivial, stack⟩
  · intro out other
    exact (by decide : "__stdio_read" ≠ "main") (congrArg Thread.fn (run.thread_eq other))
  · intro y i _ _ _
    refine ⟨by simp [Composition.callAt],?_⟩
    intro p hp
    cases List.mem_singleton.mp hp
    exact obs
  · intro _ _ u v ru move _
    cases ru.thread_eq run
    rw [step] at move
    contradiction
  · intro u _ _ ru _
    cases ru.thread_eq run
    exact .syscall step (ReadRequest.syscallSite true)

private theorem pendingPC {x y l w k st raw i}
    (ag : Agrees Img.instrs.lifting x)
    (run : Running x l (ReadRequest.atSite true w k st))
    (inst : (ReadRequest.atSite true w k st).step Img.image = .kernel raw k (.block "__stdio_read" 9 10 st))
    (go : (linuxUserVM Img.image Img.instrs.knows).step x (.run i) = .next y []) :
    y.machine.RIP = Machine.syscallEntry := by
  obtain ⟨task, found, user⟩ := run.user
  have site := ReadRequest.syscallSite true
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

private theorem pendingInspection {l reader raw st x live k}
    (env : Prompt.ScalarReadEnv l reader) (pre : ReadRequest.Input reader 0x4177e8 0)
    (req : ReadRequest.Request reader 0x4177e8 0 True raw)
    (call : SiteCall l reader raw st x live k) (pc : x.machine.RIP = Machine.syscallEntry) :
    Inspection .input l x ∧ ∀ e, PendingPipe l x.machine e →
      ∃ sp, RefillSite l x e reader live st sp := by
  obtain ⟨task, e, found, phase, _, _, _⟩ := call.pending.entry
  have request : ReadRequest.Request reader 0x4177e8 0 True live := by
    have h := ReadRequest.capture true pre (by simpa only [eq_self] using req) call.number call.live
    simpa only [eq_self] using h
  obtain ⟨⟨sid, ⟨sp, hsp, _⟩, tasks⟩, _, _⟩ := call.agrees.machine ⟨l.tid, _, call.pending.position⟩
  obtain ⟨task', found', hs⟩ := tasks l.tid _ call.pending.position
  cases Option.some.inj (found.symm.trans found')
  have sel : x.machine.external.currentSpace? = some sp := by
    simp [KernelData.currentSpace?, KernelData.currentTask?, call.pending.current, found, hs, hsp]
  have site := RefillSite.atPending call.pending found phase env call.ready call.phase sel request
  have eqEntry {entry} (reached : ∃ t, x.machine.external.task? l.tid = some t ∧ t.phase = .syscall entry) : e = entry := by
    obtain ⟨t, ht, he⟩ := reached
    cases Option.some.inj (found.symm.trans ht)
    exact Task.Phase.syscall.inj (phase.symm.trans he)
  have cert : ∀ e, PendingPipe l x.machine e → ∃ sp, RefillSite l x e reader live st sp :=
    fun _ h => eqEntry h.2.1 ▸ ⟨sp,site⟩
  have nr : pipeNumber e = Spec.Llama2c.SYS_read := by rw [pipeNumber, site.capture.number, request.nr]; rfl
  have pp : PendingPipe l x.machine e :=
    ⟨call.pending.current, ⟨task,found,phase⟩, .inl ⟨.inl nr, site.capture.args ▸ request.descriptor⟩⟩
  have norun {t} (ru : Running x l.tid t) : False := by
    cases ru.position.symm.trans call.pending.position
  exact ⟨⟨⟨fun ru => (norun ru).elim, pc ▸ MallocReach.kernelEntryOrdinary, fun _ => norun⟩,
    fun _ h => ⟨_,_,_,_,(cert _ h).choose_spec⟩, fun _ _ no reached => no (eqEntry reached ▸ pp),
    fun ru => (norun ru).elim, fun ru => (norun ru).elim, .inr ⟨_,_,_,_,_,call.pending⟩,
    fun ru _ => (norun ru).elim⟩, cert⟩

end ProvableZdr.Llama2c.Parts.ChatLoop.ScalarRefill

namespace ProvableZdr.Llama2c.Parts.ChatLoop
open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Concrete CallLegs Mallocng Llama2c.ChatLoop Musl.Stdio
open Parts.Chat Parts.Chat.NativePrompt ScratchDepth.Interior ScalarRefill

set_option maxRecDepth 12000 in
/-- Own the two sides of the scalar syscall at blocks 9 and 10. -/
theorem scalarRefill {l ds}
    (advance : Advance l ds) :
    Scalar l ds := by
  intro J visits p x reader w regs stack cur chat env pre
  dsimp only
  intro run step req
  let m := ReadRequest.prepared reader (FileKind.buffer Musl.Stdio.stdin .stdin)
  let live : ChatPred := fun q z =>
    Cursor l ds J visits q z ∧ NativeReplies l (ds ++ p) (ds ++ q) [] ∧
      ((Running z l.tid (ReadRequest.atSite true w z.machine.external stack) ∧ TimersExpired m z.machine.external) ∨
        (∃ captured k, SiteCall l reader regs stack z captured k ∧ z.machine.RIP = Machine.syscallEntry))
  refine ⟨live, ?_, ?_⟩
  · have mem : m = x.machine.external := (running_relation cur.agrees run).store
    exact ⟨cur, .start, .inl ⟨mem ▸ run, mem ▸ .refl _⟩⟩
  rintro q z ⟨cursor, hist, h⟩
  have log (d) : NativeReplies l (ds ++ p) (ds ++ (q ++ [d])) (replyAfter [] z.machine d) := by
    simpa only [List.append_assoc,cursor.machine] using hist.step d
  rcases h with ⟨ru, times⟩ | ⟨captured,k,call,pc⟩
  · have inst := kernelStepAt step z.machine.external
    have insp := runningInspection cursor.agrees chat ru inst
    refine ⟨⟨⟨cursor,insp.ofPure⟩, fun e pend => (insp.pipe e pend).elim⟩, ?_⟩
    intro d y away go eff
    have next := advance cursor (insp.source cursor.phys) away go eff
    rcases cursor.agrees.lone_call Img.instrs ru cursor.phys.only inst (ReadRequest.syscallSite true) d with
      bad | ⟨rfl,sched⟩ | ⟨i,y',rfl,actual,ag,alone,ph,v,pend,num,keep⟩ |
      ⟨file,answers,rfl,_⟩ | ⟨pid,rfl,_⟩ | ⟨id,event,rfl,_⟩ | ⟨_, rfl, _⟩
    · rw [go] at bad; cases bad
    · rw [go] at sched; cases sched
      exact .inl ⟨next,log _,.inl ⟨ru,times⟩⟩
    · rw [go] at actual; cases actual
      exact .inl ⟨next, log _, .inr ⟨v, _, ⟨ag,pend,num,keep,alone,times,ph⟩,pendingPC cursor.agrees ru inst go⟩⟩
    · rcases cursor.agrees.trigger_every file answers with bad | ⟨opened,st,dl,tm,found,tag,armed,actual,_⟩
      · rw [go] at bad; cases bad
      rw [actual] at go; cases go
      exact .inl ⟨next,log _,.inl ⟨ru.expired file st dl tm,times.appendExpiry tm found tag armed⟩⟩
    · have bad := engine_reap_noExternalZombie (p := P) pid cursor.phys.noExternalZombie
      rw [(step_next go).1] at bad; cases bad
    · have bad := engine_network_absent (p := P) id event (cursor.phys.kernel.socketAbsent id)
      rw [(step_next go).1] at bad; cases bad
    · exact (externalPipeEnd_ne_next go).elim
  · obtain ⟨insp,sites⟩ := pendingInspection env pre req call pc
    refine ⟨⟨⟨cursor,insp⟩, ?_⟩, ?_⟩
    · intro e pend
      obtain ⟨sp,site⟩ := sites e pend
      exact ⟨captured, sp, site, call.number, call.live⟩
    intro d y away go eff
    have next := advance cursor (insp.source cursor.phys) away go eff
    rcases call.pending.any cursor.agrees d with bad | ⟨rfl,sched⟩ | ⟨answers,rfl⟩ |
      ⟨file,answers,rfl,_⟩ | ⟨pid,rfl,_⟩ | ⟨id,event,rfl,_⟩ | ⟨_, rfl, _⟩
    · rw [go] at bad; cases bad
    · rw [go] at sched; cases sched
      exact .inl ⟨next,log _,.inr ⟨_,_,call,pc⟩⟩
    · obtain ⟨u,e,r,pipe,n,val,out,back⟩ := atReply env pre step req call go
      exact .inr ⟨_, answers, u, e, r, pipe, n, val, log (.reply answers), out, back, next⟩
    · rcases cursor.agrees.trigger_every file answers with bad | ⟨opened,st,dl,tm,found,tag,armed,actual,_⟩
      · rw [go] at bad; cases bad
      rw [actual] at go; cases go
      have keeps : ExpiryKeeps (TimersExpired m) := fun _ _ _ _ _ time hf ht hs el => el.appendExpiry time hf ht hs
      exact .inl ⟨next,log _,.inr ⟨_,_,CallAt.expired Img.instrs call keeps tm found tag armed,pc⟩⟩
    · have bad := engine_reap_noExternalZombie (p := P) pid cursor.phys.noExternalZombie
      rw [(step_next go).1] at bad; cases bad
    · have bad := engine_network_absent (p := P) id event (cursor.phys.kernel.socketAbsent id)
      rw [(step_next go).1] at bad; cases bad
    · exact (externalPipeEnd_ne_next go).elim

end ProvableZdr.Llama2c.Parts.ChatLoop
