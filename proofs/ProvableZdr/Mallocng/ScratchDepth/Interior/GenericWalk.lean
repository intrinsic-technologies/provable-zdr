import ProvableZdr.Mallocng.ScratchDepth.Interior.ShiftedCursor
import ProvableZdr.Mallocng.ScratchDepth.Interior.Expiry
import ProvableZdr.Mallocng.ScratchDepth.Interior.ActualReply
import ProvableZdr.Mallocng.ScratchDepth.Interior.ImageLayout
import ProvableZdr.Mallocng.ScratchDepth.Interior.ReplyPrefix

/-! Generic closure walk state for any registered `AllocatorLayout`.

Generalizes `PhysicalWalk.lean` in four directions without modifying the
existing allocator proof:
- arbitrary `AllocatorLayout instrs` (including arbitrary `maxDepth`,
  static reachability `reach`, `DeadRspNeutral`, `DeadJumpOk`, and
  `EpilogueFpBlock`);
- arbitrary `mayFault : Bool` (`CallsSpec mayFault`);
- caller-supplied `EpilogueFpAt` invariant (defaulting to vacuous when the
  closure has no frame-pointer epilogue blocks);
- arbitrary returning syscall families (`read`, `readv`, `write`, `writev`,
  `lseek`, `open`, `close`, `fcntl`, `ioctl`, `brk`, `mmap`, `mprotect`,
  `munmap`, `futex`, including syscall retries), via `reply_landing` and
  `callSteps_clean` plus a lightweight `replyOk` obligation.
-/

namespace ProvableZdr.Mallocng.ScratchDepth.Interior
open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM
open ProvableZdr.Llama2c.Img

/-! ## Self-contained signal-marker and reply-landing lemmas -/

/-- A signal frame at least as large as the invoking stack cannot belong to it. -/
def SignalMarked (floor : Nat) (stack : List (Frame KernelData)) : Prop :=
  ∃ r, Frame.signal r ∈ stack ∧ floor ≤ sizeOf (Frame.signal r)

theorem signalMarked_size {floor stack} (h : SignalMarked floor stack) : floor < sizeOf stack := by
  obtain ⟨_, mem, bound⟩ := h
  exact Nat.lt_of_le_of_lt bound (List.sizeOf_lt_of_mem mem)

theorem handler_marked {floor f site cont} {stack : List (Frame KernelData)}
    (h : floor ≤ sizeOf stack) :
    SignalMarked floor [.restorer, .signal (.block f site cont stack)] := by
  refine ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, ?_⟩
  exact Nat.le_trans h (by simp_wf; omega)

private theorem signal_transfer {floor img f b stack tr u} (marked : SignalMarked floor stack)
    (go : Thread.transfer img f b stack tr = .next u) : SignalMarked floor u.stack := by
  obtain ⟨r, mem, bound⟩ := marked
  refine ⟨r, ?_, bound⟩
  match tr, go with
  | .jump ⟨.local _, _, _⟩, h => exact Thread.enter_stack_eq (Thread.Outcome.ofOption_eq_next.mp h) ▸ mem
  | .jump ⟨.fn _, _, _⟩, h => exact Thread.enterFn_stack_eq (Thread.Outcome.ofOption_eq_next.mp h) ▸ mem
  | .jump ⟨.dyn, _, _⟩, h => exact Thread.enterAt_stack_eq (Thread.Outcome.ofOption_eq_next.mp h) ▸ mem
  | .jump ⟨.sys, _, _⟩, h | .jump ⟨.trap, _, _⟩, h => exact nomatch h
  | .jump ⟨.sigreturn, _, _⟩, h => rw [Thread.transfer_jump_sigreturn] at h; split at h <;> cases h
  | .call ⟨label, _, _⟩ ⟨dest, _, _, _⟩, h =>
    cases dest with
    | «local» _ =>
      cases label with
      | «local» _ => exact Thread.enter_stack_eq (Thread.Outcome.ofOption_eq_next.mp h) ▸ List.mem_cons_of_mem _ mem
      | fn _ => exact Thread.enterFn_stack_eq (Thread.Outcome.ofOption_eq_next.mp h) ▸ List.mem_cons_of_mem _ mem
      | dyn => exact Thread.enterAt_stack_eq (Thread.Outcome.ofOption_eq_next.mp h) ▸ List.mem_cons_of_mem _ mem
      | _ => cases h
    | _ => cases label <;> cases h
  | .returned o, h =>
    rw [Thread.transfer_returned] at h
    match stack, h with
    | [], h | .signal _ :: _, h => exact nomatch h
    | .call _ _ _ :: _, h =>
      rw [Thread.ret_call] at h; split at h
      · rw [Thread.enter_stack_eq (Thread.Outcome.ofOption_eq_next.mp h)]
        exact (List.mem_cons.mp mem).resolve_left (by intro eq; cases eq)
      · cases h
    | .restorer :: _, h =>
      rw [Thread.ret_restorer] at h; split at h
      · rw [Thread.enterAt_stack_eq (Thread.Outcome.ofOption_eq_next.mp h)]
        exact (List.mem_cons.mp mem).resolve_left (by intro eq; cases eq)
      · cases h
  | .stuck, h => exact nomatch h

private theorem signal_step {floor} {img : Image KernelData} {t u : Thread KernelData}
    (marked : SignalMarked floor t.stack) (go : t.step img = .next u) : SignalMarked floor u.stack := by
  obtain ⟨F, found⟩ := Thread.step_func go (by simp)
  by_cases inner : t.index + 1 < (F.counts t.label).length
  · rw [Thread.step_inside found inner] at go
    split at go <;> cases go
    exact marked
  · rw [Thread.step_last found inner] at go
    exact signal_transfer marked go

/-- A running block reply selects its continuation or its retry block, or
    starts a handler with a signal frame. All three use the captured registers. -/
theorem reply_landing {img : Image KernelData} {K : Knows} {x z : State img}
    {tid f site cont stack regs a u}
    (call : PendingCall x tid f site cont stack regs)
    (go : (linuxUserVM img K).step x (.reply a) = .next z []) (run : Running z tid u) :
    (∃ b, (b = cont ∨ b = site) ∧
      Thread.enter img f b (argsOf (Machine.ThreadContext.capture z.machine)) z.machine.external stack = some u) ∨
    u.stack = [.restorer, .signal (.block f site cont stack)] := by
  have after := (step_next go).2
  change settle img K x.machine.external z.machine (born x z.machine) = some z.positions at after
  have chosen := (settle_some after).1 tid
  obtain ⟨task, found, user⟩ := run.user
  simp only [born, call.position, settleTask, found, user, userContext?, run.current, ite_true, run.position] at chosen
  split at chosen <;> try contradiction
  simp only [Position.resume, Resume.settle] at chosen
  split at chosen
  · left; refine ⟨cont, .inl rfl, ?_⟩; simpa using chosen
  split at chosen
  · left; refine ⟨site, .inr rfl, ?_⟩; simpa using chosen
  · right
    cases result : Resume.handler img z.machine.external (Machine.ThreadContext.capture z.machine)
        (.block f site cont stack) with
    | none => rw [result] at chosen; contradiction
    | some th =>
      rw [result] at chosen; cases chosen
      exact Thread.enterAt_stack_eq result

/-- An ordinary native game cannot remove a signal marker. -/
theorem callSteps_clean {floor} {img : Image KernelData} {G : Image.Instrs engineMachine img}
    {α : Type} {tid obs keep} {Q : List α → Thread KernelData → Prop} {n acc t x}
    (walk : CallSteps G.lifting tid obs keep Q n acc t) (ag : Agrees G.lifting x)
    (running : Running x tid t) (only : OnlyTask x.machine tid)
    (end_ : ∀ {log last}, Q log last → ¬ SignalMarked floor last.stack) :
    ¬ SignalMarked floor t.stack := by
  induction walk generalizing x with
  | stop h => exact end_ h
  | step next more ih =>
    obtain ⟨y, go, run', a⟩ := G.run_step next ag running {}
    have store := thread_step_store next
    rw [(running_relation ag running).store, (running_relation a run').store] at store
    have one : OnlyTask y.machine tid := fun i k h => only i k (by rw [store] at h; exact h)
    exact fun mark => ih a run' one (signal_step mark next)
  | @call n acc th args m f F site cont stack P stable next syscall ready reply more ih =>
    obtain ⟨y, go, ag', phase, regs, pending, num, live⟩ := ag.run_call G running next syscall {}
    have store := (running_relation ag running).store
    have atCall : CallAt G.lifting tid args F f site cont stack P y regs x.machine.external :=
      ⟨ag', pending, num, live, TaskAlone.phaseChanged only phase, store ▸ ready, phase⟩
    have replies := reply _ _ _ atCall
    obtain ⟨a, z, ok⟩ := replies.some
    rcases replies.every a with rejected | ⟨z', u, step, active, solo, _⟩
    · rw [ok] at rejected; contradiction
    cases ok.symm.trans step
    have clean := ih _ _ _ _ _ _ atCall ok active (ag'.of_step G.runRule ok) active solo
    have sameStack : stack = th.stack := by
      rcases Thread.step_kernel next with ⟨_, eqn⟩ | ⟨_, eqn, _⟩ <;> cases eqn
      rfl
    rcases reply_landing pending ok active with ⟨b, _, en⟩ | mark
    · have frames := Thread.enter_stack_eq en
      rw [frames, sameStack] at clean
      exact clean
    · rw [mark, sameStack] at clean
      exact fun marked => clean (handler_marked (Nat.le_of_lt (signalMarked_size marked)))

theorem callers_sizeOf_le {P : Sym → Prop} {outer stack : List (Frame KernelData)}
    (h : Callers P outer stack) : sizeOf outer ≤ sizeOf stack := by
  induction h with
  | root => exact Nat.le_refl _
  | call _ _ ih => exact Nat.le_trans ih (by simp_wf)

theorem Callers.mono {P Q : Sym → Prop} (h : ∀ f, P f → Q f)
    {outer stack : List (Frame KernelData)} (c : Callers P outer stack) :
    Callers Q outer stack := by
  induction c with
  | root => exact .root
  | call mem _ ih => exact .call (h _ mem) ih

/-! ## Generic suspended syscall frame (supporting continuation and retry) -/

/-- The frame, reachable syscall site and continuation (with matching static
    depth), call-stack reachability, and native RSP saved at a pending syscall. -/
def GenericSuspended {img : Image KernelData} {G : Image.Instrs engineMachine img}
    (layout : AllocatorLayout G) (entry : BitVec 64) (outer : List (Frame KernelData))
    (f : Sym) (site cont : Nat) (stack : List (Frame KernelData)) (s : KernelState) : Prop :=
  ∃ base, layout.member f ∧ layout.reach f site ∧ layout.reach f cont ∧
    layout.depthAt f site = layout.depthAt f cont ∧
    Frames layout.depthAt entry outer base stack ∧
    FrameReach layout.reach outer stack ∧
    0x401000 + layout.maxDepth + 8 ≤ base.toNat ∧ AtDepth base (layout.depthAt f cont) s

theorem GenericSuspended.le {img : Image KernelData} {G : Image.Instrs engineMachine img}
    {layout : AllocatorLayout G} {entry outer f site cont stack s}
    (held : GenericSuspended layout entry outer f site cont stack s) :
    (rsp s).toNat ≤ entry.toNat := by
  obtain ⟨_, _, _, _, _, frames, _, _, depth⟩ := held
  exact frames.physical_le depth

theorem GenericSuspended.member {img : Image KernelData} {G : Image.Instrs engineMachine img}
    {layout : AllocatorLayout G} {entry outer f site cont stack s}
    (held : GenericSuspended layout entry outer f site cont stack s) :
    layout.member f := by
  obtain ⟨_, mem, _⟩ := held
  exact mem

theorem GenericSuspended.withRsp {img : Image KernelData} {G : Image.Instrs engineMachine img}
    {layout : AllocatorLayout G} {entry outer f site cont stack s s'}
    (held : GenericSuspended layout entry outer f site cont stack s) (same : rsp s' = rsp s) :
    GenericSuspended layout entry outer f site cont stack s' := by
  obtain ⟨base, mem, sReach, cReach, sameD, frames, fReach, floor, here⟩ := held
  exact ⟨base, mem, sReach, cReach, sameD, frames, fReach, floor, same.trans here.address, here.room⟩

theorem GenericSuspended.toSuspended {img : Image KernelData} {G : Image.Instrs engineMachine img}
    {layout : AllocatorLayout G} {entry outer f site cont stack s}
    (held : GenericSuspended layout entry outer f site cont stack s) :
    Suspended layout entry outer f cont stack s := by
  obtain ⟨base, mem, _, cReach, _, frames, fReach, floor, here⟩ := held
  exact ⟨base, mem, cReach, frames, fReach, floor, here⟩

/-- Reinstall the active frame after a physical reply lands at either the
    continuation block `cont` or the retry block `site`. -/
theorem GenericSuspended.resumeEither {img : Image KernelData} {G : Image.Instrs engineMachine img}
    {layout : AllocatorLayout G} {entry outer f site cont b stack s s' t k args}
    (held : GenericSuspended layout entry outer f site cont stack s)
    (same : rsp s' = rsp s) (hbc : b = cont ∨ b = site)
    (enter : Thread.enter img f b args k stack = some t) (known : Permits layout t) :
    Active layout entry outer t s' := by
  obtain ⟨base, mem, sReach, cReach, sameD, frames, fReach, floor, here⟩ := held.withRsp same
  rcases hbc with rfl | rfl
  · exact Active.enterBlock enter (known.block enter mem) mem cReach floor frames fReach here
  · exact Active.enterBlock enter (known.block enter mem) mem sReach floor frames fReach (sameD.symm ▸ here)

private theorem geometry_kernel_eq {img : Image KernelData} {depthAt member fn cm k sp d} {n}
    {body : Body KernelData n} {v : Values Value n} {site cont args out stack}
    (bare : Body.sysArgs body = some (List.range Reg.count))
    (geom : ExitGeometry depthAt member fn cm k sp d (body.eval (dialect cm) v k))
    (go : Thread.transfer img fn site stack (body.eval (dialect cm) v k) = .kernel args out (.block fn site cont stack)) :
    depthAt fn cont = d := by
  match body, bare with
  | .terminate (.call ⟨.sys, a⟩ fr), _ =>
    change Thread.transfer img fn site stack (.call ⟨.sys, v.select a, k⟩ (fr.eval v)) = _ at go
    cases eqn : fr.eval v with
    | mk target kept arity guard =>
      rw [eqn] at go
      change ExitGeometry _ _ _ _ _ _ _ (.call _ (fr.eval v)) at geom
      rw [eqn] at geom
      cases target <;> try contradiction
      case «local» b =>
        rw [Thread.transfer_call_sys] at go
        cases go
        exact geom.2

private theorem not_neutral_of_sysArgs' {depthAt fn cm d n} {is : InstrsOn KernelData Target Target.sig n}
    {v : Values Value n} {k : KernelData}
    (one : is.counts.length = 1)
    (bare : Body.sysArgs is.block = some (List.range Reg.count))
    (neut : NeutralInstrs depthAt fn cm d is) : False := by
  cases neut with
  | @cons _ _ _ _ _ _ tail _ _ =>
    simp only [InstrsOn.counts, List.length_cons] at one
    exact tail.counts_ne_nil (List.length_eq_zero_iff.mp (by omega))
  | @last _ _ _ _ _ body _ localOnly =>
    have hloc := localOnly v k
    match body, bare with
    | .terminate (.call ⟨.sys, _⟩ _), _ => exact hloc

private theorem not_epilogue_of_len_one' {maxDepth depthAt member isDeadTarget fn b cm fpOff fpDelta}
    {is : InstrsOn KernelData Target Target.sig Reg.count}
    (one : is.counts.length = 1)
    (ep : EpilogueFpBlock maxDepth depthAt member isDeadTarget fn b cm fpOff fpDelta is) : False := by
  cases ep with
  | @mk _ _ _ _ _ tail _ _ _ _ _ _ _ _ =>
    simp only [InstrsOn.counts, List.length_cons] at one
    exact tail.counts_ne_nil (List.length_eq_zero_iff.mp (by omega))

/-- The real one-instruction syscall saves a generic suspended frame whose
    site and continuation share the same static depth and are both reachable. -/
theorem suspend_call_generic {img : Image KernelData} {G : Image.Instrs engineMachine img}
    {layout : AllocatorLayout G} {entry outer tid t root s f F site cont stack args k regs} {y : State img}
    (active : Active layout entry outer t s) (rel : ThreadAt G root t s)
    (allowed : BlockAllowed layout t)
    (hs : t.step img = .kernel args k (.block f site cont stack)) (hc : SysCall img f F site cont)
    (pend : PendingCall y tid f site cont stack regs)
    (kept : ∀ i (hi : i < Reg.count), Live (F.live site) i → regs[i] = args[i]) :
    GenericSuspended layout entry outer f site cont stack y.machine := by
  have susp := suspend_call active rel allowed hs hc pend kept
  obtain ⟨base, mem, cReach, frames, fReach, floor, here⟩ := susp
  have sReach : layout.reach t.fn t.label := active.reach
  obtain ⟨_, he⟩ | ⟨_, he, _⟩ := Thread.step_kernel hs <;> cases he
  obtain ⟨one, body, block, bare⟩ := hc.block
  have zero := rel.index_eq_zero hc.func one
  obtain ⟨e, found, _, is, _, pos, isBody, counts, _, _, atRegs, _⟩ := rel
  have func := Image.func_of_entry found
  have same := Option.some.inj (func.symm.trans hc.func)
  subst F
  have wholeCounts : ((G.fn t.fn e found).instrs t.label).counts.length = 1 := by
    rw [((G.fn t.fn e found).block t.label body block).counts]; exact one
  have wholeBlock : ((G.fn t.fn e found).instrs t.label).block = body :=
    ((G.fn t.fn e found).block t.label body block).block
  obtain ⟨notDead, hclass⟩ := allowed sReach e found
  have liveSpMap : (4, 4) ∈ ((G.fn t.fn e found).instrs t.label).map := by
    rcases hclass with hlive | hneut | ⟨fpOff, fpDelta, hep⟩
    · exact hlive
    · have dn := layout.neutral t.fn e found t.label mem sReach (by rw [block]; rfl) hneut
      exact False.elim (not_neutral_of_sysArgs' (v := args) (k := k) wholeCounts (wholeBlock.symm ▸ bare) dn.neutral)
    · have ep := layout.epilogue t.fn e found t.label fpOff fpDelta mem sReach (by rw [block]; rfl) hep
      exact False.elim (not_epilogue_of_len_one' wholeCounts ep)
  obtain ⟨ds', tab'⟩ := layout.checked t.fn e found t.label mem sReach (by rw [block]; rfl) liveSpMap notDead
  rw [zero, InstrsOn.drop_zero] at pos
  have hsz : Reg.count = t.cursor.size := congrArg Sigma.fst pos
  have hEq : (⟨Reg.count, (G.fn t.fn e found).instrs t.label⟩ : Σ n, InstrsOn KernelData Target Target.sig n) = ⟨t.cursor.size, is⟩ := pos
  have sameD : layout.depthAt t.fn t.label = layout.depthAt t.fn cont := by
    obtain ⟨fn, lbl, idx, @⟨curSz, scope, curBody, curStore⟩, stk⟩ := t
    dsimp only at zero hsz hEq isBody hs atRegs
    subst zero
    subst hsz
    have his : (G.fn fn e found).instrs lbl = is := eq_of_heq (Sigma.mk.inj hEq).2
    rw [his] at tab' wholeCounts wholeBlock
    cases hdep : tab'.depths with
    | @cons _ _ _ _ _ _ tail _ _ _ _ _ =>
      simp only [InstrsOn.counts, List.length_cons] at wholeCounts
      exact False.elim (tail.counts_ne_nil (List.length_eq_zero_iff.mp (by omega)))
    | @last _ map addr bytes count isBody' d' =>
      have beginEq : d' = layout.depthAt fn lbl := by
        have := tab'.beginAt
        simpa only [List.headD_cons] using this
      have termD : Terminal layout.depthAt layout.member fn img.code d'
          (.last map addr bytes count isBody') := by
        have := tab'.terminal
        simpa only [List.getLastD_cons, List.getLastD_nil] using this
      rw [Thread.step_last func (by omega)] at hs
      simp only [Cursor.finish] at hs
      rw [isBody] at hs
      have isBare : Body.sysArgs isBody' = some (List.range Reg.count) := by
        change Body.sysArgs (InstrsOn.last map addr bytes count isBody').block = _
        rw [wholeBlock]; exact bare
      have geom := termD.actual curStore atRegs
      have eqCont := geometry_kernel_eq isBare geom hs
      exact beginEq.symm.trans eqCont.symm
  exact ⟨base, mem, sReach, cReach, sameD, frames, fReach, floor, here⟩

/-! ## Generic reply-preservation builders -/

/-- General reply-preservation helper: any syscall whose `Syscalls.execute`
    returns a value keeping the saved syscall entry's RSP, quiet flags, rseq
    areas, and `CallFacts` preserves `rsp` and `CallFacts` across `.reply`. -/
theorem reply_rsp_and_facts_of_execute {img : Image KernelData} {K : Knows} {x z : State img}
    {tid f site cont stack regs answers}
    (pend : PendingCall x tid f site cont stack regs)
    (facts : CallFacts x.machine.external)
    (go : (linuxUserVM img K).step x (.reply answers) = .next z [])
    (ran : ∀ task e, x.machine.external.task? tid = some task → task.phase = .syscall e →
      ∃ val dest task' e',
        Syscalls.execute x.machine.external (e.context.get .rax &&& 0xffffffff)
          (Engine.syscallArguments e.context) answers profileCpu = .ok ⟨.returns val, dest, []⟩ ∧
        dest.current = some tid ∧ dest.task? tid = some task' ∧ task'.phase = .syscall e' ∧
        e'.context.get .rsp = e.context.get .rsp ∧
        task'.signalPending = false ∧ task'.rseqNotify = false ∧
        Rseq.areasKept x.machine.external dest = true ∧
        CallFacts (dest.setTask tid { task' with phase := .user })) :
    rsp z.machine = rsp x.machine ∧ CallFacts z.machine.external := by
  obtain ⟨task, e, found, phase, _, _, _⟩ := pend.entry
  obtain ⟨val, dest, task', e', execute, hcur, htask', hphase', hrsp', hsig', hnot', hareas, hcf⟩ :=
    ran task e found phase
  have held := (pend.held task e found phase).1
  have q := facts.quiet.task pend.current found
  have physical := (step_next go).1
  have noRestart := engine_reply_restart pend.current found phase q.filters execute rfl physical
  have actual := engine_reply_returns x.machine tid task task' e e' answers _ val
    pend.current found phase q.filters execute rfl noRestart hcur htask' hphase' hsig' hnot' hareas
  rw [physical] at actual
  have machine := (Step.Result.next.inj actual).1
  refine ⟨?_, ?_⟩
  · rw [machine]
    have h1 : rsp (returned x.machine e' val (dest.setTask tid { task' with phase := .user })) =
        (e'.complete val).get .rsp := rfl
    have h2 : (e'.complete val).get .rsp = e'.context.get .rsp := by
      change (Vector.set e'.context.GPR 0 val (by decide))[4] = e'.context.GPR[4]
      rw [Vector.getElem_set_ne _ _ (by decide)]
    rw [h1, h2, hrsp', ← held]
  · rw [machine]; exact hcf

/-- Specialization for any returning syscall that leaves `current`, `tasks`,
    and `processes` unchanged while keeping `NoKvm` and `socketAbsent` (covers
    `read`, `readv`, `write`, `writev`, `lseek`, `open`, `openat`, `close`,
    `fcntl`, `ioctl`, `brk`, `mmap`, `mprotect`, `munmap`, `futex`, etc.). -/
theorem reply_rsp_and_facts_of_keptTasks {img : Image KernelData} {K : Knows} {x z : State img}
    {tid f site cont stack regs answers}
    (pend : PendingCall x tid f site cont stack regs)
    (facts : CallFacts x.machine.external)
    (go : (linuxUserVM img K).step x (.reply answers) = .next z [])
    (ran : ∀ task e, x.machine.external.task? tid = some task → task.phase = .syscall e →
      ∃ val dest,
        Syscalls.execute x.machine.external (e.context.get .rax &&& 0xffffffff)
          (Engine.syscallArguments e.context) answers profileCpu = .ok ⟨.returns val, dest, []⟩ ∧
        dest.current = x.machine.external.current ∧
        dest.tasks = x.machine.external.tasks ∧
        dest.processes = x.machine.external.processes ∧
        NoKvm dest ∧
        ∀ id, dest.socket? id = none) :
    rsp z.machine = rsp x.machine ∧ CallFacts z.machine.external := by
  apply reply_rsp_and_facts_of_execute pend facts go
  intro task e found phase
  obtain ⟨val, dest, execute, hcur, htasks, hprocs, hkvm, hsocks⟩ := ran task e found phase
  have q := facts.quiet.task pend.current found
  have rawFound : dest.task? tid = some task := by
    simpa only [KernelData.task?, htasks] using found
  have hcfDest : CallFacts dest :=
    ⟨facts.quiet.of_tasks hcur htasks, hkvm, hsocks, facts.zombies.of_processes hprocs⟩
  have hpc : PhaseChanged dest (dest.setTask tid { task with phase := .user }) tid :=
    ⟨task, .user, rawFound, by simp [Task.heldWait, phase], rfl, rfl⟩
  exact ⟨val, dest, task, e, execute, hcur.trans pend.current, rawFound, phase, rfl,
    q.signals, q.notify, (q.noRseq.of_tasks htasks).areasKept, hcfDest.phase hpc⟩

/-! ## Generic invocation and walk state -/

abbrev genericRecordReply (s : KernelState) (d : Decision) := [(s, d)]

/-- Fix the layout, contract, caller frames, entry address, optional
    frame-pointer epilogue invariant, and reply-preservation witness throughout
    a physical invocation of any registered closure. -/
structure GenericInvocation (layout : AllocatorLayout instrs) (mayFault : Bool := false) where
  classifies : Classifies layout
  spec : CallsSpec mayFault
  ctx : spec.Ctx
  tid : Tid
  outer : List (Frame KernelData)
  sp : BitVec 64
  noExit : ∀ t rs, ¬ spec.exit ctx tid t rs
  noFault : mayFault = true → ∀ t rs, ¬ spec.fault instrs.knows ctx tid t rs := by
    intro h; cases h
  fpAt : ∀ {x t}, Agrees instrs.lifting x → Running x tid t →
    Active layout sp outer t x.machine → Callers layout.member outer t.stack →
    EpilogueFpAt layout sp outer t x.machine
  replyOk : ∀ {n acc x z f site cont stack regs answers u},
    Agrees instrs.lifting x → PendingCall x tid f site cont stack regs →
    CallFacts x.machine.external →
    (linuxUserVM image instrs.knows).step x (.reply answers) = .next z [] →
    Running z tid u → OnlyTask z.machine tid →
    CallSteps instrs.lifting tid genericRecordReply ExpiryKeeps
      (CallsEnd (K := instrs.knows) image spec ctx outer tid genericRecordReply []) n
      (acc ++ genericRecordReply x.machine (.reply answers)) u →
    rsp z.machine = rsp x.machine ∧ CallFacts z.machine.external

abbrev GenericInvocation.End {layout : AllocatorLayout instrs} {mayFault : Bool}
    (i : GenericInvocation layout mayFault) :=
  CallsEnd (K := instrs.knows) image i.spec i.ctx i.outer i.tid genericRecordReply []

abbrev GenericInvocation.Suffix {layout : AllocatorLayout instrs} {mayFault : Bool}
    (i : GenericInvocation layout mayFault)
    (n : Nat) (acc : List (KernelState × Decision)) (t : Thread KernelData) :=
  CallSteps instrs.lifting i.tid genericRecordReply ExpiryKeeps i.End n acc t

theorem GenericInvocation.returned {layout : AllocatorLayout instrs} {mayFault : Bool}
    (i : GenericInvocation layout mayFault)
    {acc t} (stop : i.End acc t) : ∃ o, ReturnThread image i.outer o t := by
  cases mayFault with
  | false =>
    rcases stop with ⟨F, o, _, fn, last, stack, ret, _⟩ | ⟨_, rs, exit, _⟩
    · exact ⟨o, F, fn, last, stack, ret⟩
    · exact (i.noExit _ rs exit).elim
  | true =>
    rcases stop with (⟨F, o, _, fn, last, stack, ret, _⟩ | ⟨_, rs, exit, _⟩) | ⟨_, rs, fault, _⟩
    · exact ⟨o, F, fn, last, stack, ret⟩
    · exact (i.noExit _ rs exit).elim
    · exact (i.noFault rfl _ rs fault).elim

theorem GenericInvocation.usable {layout : AllocatorLayout instrs} {mayFault : Bool}
    (i : GenericInvocation layout mayFault)
    {source actual root s n acc} (shift : Shifted source actual)
    (rel : ThreadAt instrs root actual s) (tail : i.Suffix n acc source) :
    Permits layout actual :=
  shift.permits (permits_of_walk i.classifies (shift.boundary rel)
    (fun _ _ stop => ⟨i.outer, i.returned stop⟩) tail)

/-- Build `GenericInvocation.replyOk` from a per-reply trace invariant `R`. -/
theorem replyOk_of_trace {mayFault : Bool} {S : CallsSpec mayFault} {c : S.Ctx}
    {tid : Tid} {outer : List (Frame KernelData)} {R : KernelState × Decision → Prop}
    (post : ∀ o rs, S.post c o rs → ∀ r ∈ rs, R r)
    (noExit : ∀ t rs, ¬ S.exit c tid t rs)
    (noFault : mayFault = true → ∀ t rs, ¬ S.fault instrs.knows c tid t rs)
    (preserves : ∀ {x z f site cont stack regs answers u},
      Agrees instrs.lifting x → PendingCall x tid f site cont stack regs →
      CallFacts x.machine.external →
      (linuxUserVM image instrs.knows).step x (.reply answers) = .next z [] →
      Running z tid u → R (x.machine, .reply answers) →
      rsp z.machine = rsp x.machine ∧ CallFacts z.machine.external) :
    ∀ {n acc x z f site cont stack regs answers u},
      Agrees instrs.lifting x → PendingCall x tid f site cont stack regs →
      CallFacts x.machine.external →
      (linuxUserVM image instrs.knows).step x (.reply answers) = .next z [] →
      Running z tid u → OnlyTask z.machine tid →
      CallSteps instrs.lifting tid genericRecordReply ExpiryKeeps
        (CallsEnd (K := instrs.knows) image S c outer tid genericRecordReply []) n
        (acc ++ genericRecordReply x.machine (.reply answers)) u →
      rsp z.machine = rsp x.machine ∧ CallFacts z.machine.external := by
  intro n acc x z f site cont stack regs answers u ag pend facts go run solo suffix
  obtain ⟨rest, final, endpoint⟩ := complete_prefix suffix (ag.reply go) run solo
  have obsEq : ∀ rs : List (KernelState × Decision), callsObserved genericRecordReply rs = rs := by
    intro rs
    induction rs with
    | nil => rfl
    | cons r rs ih => exact congrArg (r :: ·) ih
  have hasR : R (x.machine, .reply answers) := by
    have mem : (x.machine, .reply answers) ∈ (acc ++ genericRecordReply x.machine (.reply answers)) ++ rest :=
      List.mem_append_left _ (List.mem_append_right _ (List.mem_cons_self ..))
    cases mayFault with
    | false =>
      rcases endpoint with ⟨_, o, rs, _, _, _, _, hs, history⟩ | ⟨_, rs, exit, _⟩
      · rw [history, List.nil_append, obsEq] at mem
        exact post o rs hs _ mem
      · exact (noExit final rs exit).elim
    | true =>
      rcases endpoint with (⟨_, o, rs, _, _, _, _, hs, history⟩ | ⟨_, rs, exit, _⟩) | ⟨_, rs, fault, _⟩
      · rw [history, List.nil_append, obsEq] at mem
        exact post o rs hs _ mem
      · exact (noExit final rs exit).elim
      · exact (noFault rfl final rs fault).elim
  exact preserves ag pend facts go run hasR

/-- Build `GenericInvocation.replyOk` from an allocator `HeapTrace`. -/
theorem replyOk_of_heapTrace {S : CallsSpec false} {c : S.Ctx}
    {tid : Tid} {outer : List (Frame KernelData)} {selected : Option Tid}
    {rule : KernelState × Decision → Prop}
    (post : ∀ o rs, S.post c o rs → HeapTrace selected rule rs)
    (noExit : ∀ t rs, ¬ S.exit c tid t rs) :
    ∀ {n acc x z f site cont stack regs answers u},
      Agrees instrs.lifting x → PendingCall x tid f site cont stack regs →
      CallFacts x.machine.external →
      (linuxUserVM image instrs.knows).step x (.reply answers) = .next z [] →
      Running z tid u → OnlyTask z.machine tid →
      CallSteps instrs.lifting tid genericRecordReply ExpiryKeeps
        (CallsEnd (K := instrs.knows) image S c outer tid genericRecordReply []) n
        (acc ++ genericRecordReply x.machine (.reply answers)) u →
      rsp z.machine = rsp x.machine ∧ CallFacts z.machine.external :=
  replyOk_of_trace (R := HeapReply selected)
    (fun o rs h r hr => (post o rs h).replies r hr)
    noExit (fun h => by cases h)
    (fun ag pend facts go run reply => (acceptedHeap ag pend go run facts reply).2)

/-- Physical walk state for any registered closure, recording the exact user
    or pending-syscall frame, static depth certificate, call stack, and kernel
    entry PC. -/
inductive GenericWalkState {layout : AllocatorLayout instrs} {mayFault : Bool}
    (i : GenericInvocation layout mayFault) (x : State image) : Prop where
  | user {source actual n acc} (ag : Agrees instrs.lifting x) (run : Running x i.tid actual)
      (only : OnlyTask x.machine i.tid) (facts : CallFacts x.machine.external)
      (shift : Shifted source actual) (tail : i.Suffix n acc source)
      (active : Active layout i.sp i.outer actual x.machine)
      (callers : Callers layout.member i.outer actual.stack)
  | pending {n acc args F f site cont stack P regs k₀}
      (facts : CallFacts x.machine.external) (keeps : ExpiryKeeps P)
      (atCall : CallAt instrs.lifting i.tid args F f site cont stack P x regs k₀)
      (reply : ∀ y regs k, CallAt instrs.lifting i.tid args F f site cont stack P y regs k → ReplyEvery instrs.knows i.tid y)
      (tail : ∀ y regs k answers z u, CallAt instrs.lifting i.tid args F f site cont stack P y regs k →
        (linuxUserVM image instrs.knows).step y (.reply answers) = .next z [] → Running z i.tid u →
        i.Suffix n (acc ++ genericRecordReply y.machine (.reply answers)) u)
      (held : GenericSuspended layout i.sp i.outer f site cont stack x.machine)
      (callers : Callers layout.member i.outer stack)
      (pc : x.machine.RIP = Machine.syscallEntry)

theorem GenericWalkState.bound {layout : AllocatorLayout instrs} {mayFault : Bool}
    {i : GenericInvocation layout mayFault} {x}
    (h : GenericWalkState i x) : (rsp x.machine).toNat ≤ i.sp.toNat := by
  cases h with
  | user _ _ _ _ _ _ active _ => exact active.le
  | pending _ _ _ _ _ held _ _ => exact held.le

theorem GenericWalkState.agrees {layout : AllocatorLayout instrs} {mayFault : Bool}
    {i : GenericInvocation layout mayFault} {x}
    (h : GenericWalkState i x) : Agrees instrs.lifting x := by
  cases h with
  | user ag _ _ _ _ _ _ _ => exact ag
  | pending _ _ call _ _ _ _ _ => exact call.agrees

theorem GenericWalkState.onlyTask {layout : AllocatorLayout instrs} {mayFault : Bool}
    {i : GenericInvocation layout mayFault} {x}
    (h : GenericWalkState i x) : OnlyTask x.machine i.tid := by
  cases h with
  | user _ _ only _ _ _ _ _ => exact only
  | pending _ _ call _ _ _ _ _ => exact call.alone

theorem GenericWalkState.callFacts {layout : AllocatorLayout instrs} {mayFault : Bool}
    {i : GenericInvocation layout mayFault} {x}
    (h : GenericWalkState i x) : CallFacts x.machine.external := by
  cases h with
  | user _ _ _ facts _ _ _ _ => exact facts
  | pending facts _ _ _ _ _ _ _ => exact facts

theorem GenericWalkState.environment {layout : AllocatorLayout instrs} {mayFault : Bool}
    {i : GenericInvocation layout mayFault} {x}
    (h : GenericWalkState i x) :
    Agrees instrs.lifting x ∧ OnlyTask x.machine i.tid ∧ CallFacts x.machine.external :=
  ⟨h.agrees, h.onlyTask, h.callFacts⟩

theorem GenericWalkState.runningMember {layout : AllocatorLayout instrs} {mayFault : Bool}
    {i : GenericInvocation layout mayFault} {x t}
    (h : GenericWalkState i x) (run : Running x i.tid t) : layout.member t.fn := by
  cases h with
  | user _ running _ _ _ _ active _ =>
    cases running.position.symm.trans run.position
    exact active.member
  | pending _ _ call _ _ _ _ _ =>
    cases call.pending.position.symm.trans run.position

theorem GenericWalkState.runningReach {layout : AllocatorLayout instrs} {mayFault : Bool}
    {i : GenericInvocation layout mayFault} {x t}
    (h : GenericWalkState i x) (run : Running x i.tid t) : layout.reach t.fn t.label := by
  cases h with
  | user _ running _ _ _ _ active _ =>
    cases running.position.symm.trans run.position
    exact active.reach
  | pending _ _ call _ _ _ _ _ =>
    cases call.pending.position.symm.trans run.position

theorem GenericWalkState.runningLocal {layout : AllocatorLayout instrs} {mayFault : Bool}
    {i : GenericInvocation layout mayFault} {x t}
    (h : GenericWalkState i x) (run : Running x i.tid t) : ExpiryLocal code t.cursor.body := by
  cases h with
  | user ag running _ _ _ _ active _ =>
    cases running.position.symm.trans run.position
    exact cursor_local_for (running_relation ag running).boundary active.member active.reach
  | pending _ _ call _ _ _ _ _ =>
    cases call.pending.position.symm.trans run.position

theorem GenericWalkState.repliedRunning {layout : AllocatorLayout instrs} {mayFault : Bool}
    {i : GenericInvocation layout mayFault} {x y a}
    (h : GenericWalkState i x)
    (go : (linuxUserVM image instrs.knows).step x (.reply a) = .next y []) :
    ∃ u, Running y i.tid u := by
  cases h with
  | user _ run _ _ _ _ _ _ =>
    obtain ⟨task, found, user⟩ := run.user
    rw [vm_reject (engine_reply_user a run.current found user)] at go
    contradiction
  | pending _ _ call every _ _ _ _ =>
    rcases (every _ _ _ call).every a with reject | ⟨z, u, accepted, run, _⟩
    · rw [reject] at go; contradiction
    rw [go] at accepted; cases accepted
    exact ⟨u, run⟩

theorem GenericWalkState.trigger {layout : AllocatorLayout instrs} {mayFault : Bool}
    {i : GenericInvocation layout mayFault} {x z file answers}
    (h : GenericWalkState i x)
    (go : (linuxUserVM image instrs.knows).step x (.trigger file answers) = .next z []) :
    GenericWalkState i z := by
  cases h with
  | user ag run only facts shift tail active callers =>
    rcases ag.trigger_every file answers with reject | ⟨opened, st, dl, tm, found, target, armed, next, _⟩
    · rw [reject] at go; contradiction
    rw [next] at go; cases go
    have store := (running_relation ag run).store
    have run' := run.expired file st dl tm
    rw [← store] at run'
    exact .user (ag.expired file st dl tm) run' (onlyTask_expiredKernel only file st dl tm)
      (facts.expiry ..) (shift.afterTimer tm (store.symm ▸ found) target armed) tail
      (active.expiry file st dl tm) callers
  | pending facts keeps atCall reply tail held callers pc =>
    rcases atCall.agrees.trigger_every file answers with reject | ⟨opened, st, dl, tm, found, target, armed, next, _⟩
    · rw [reject] at go; contradiction
    rw [next] at go; cases go
    exact .pending (facts.expiry ..) keeps (atCall.expired instrs keeps tm found target armed)
      reply tail (held.withRsp rfl) callers pc

theorem GenericWalkState.reply {layout : AllocatorLayout instrs} {mayFault : Bool}
    {i : GenericInvocation layout mayFault}
    {x z n acc args F f site cont stack P regs k₀ answers}
    (facts : CallFacts x.machine.external)
    (call : CallAt instrs.lifting i.tid args F f site cont stack P x regs k₀)
    (reply : ReplyEvery instrs.knows i.tid x)
    (remaining : ∀ u, Running z i.tid u → i.Suffix n (acc ++ genericRecordReply x.machine (.reply answers)) u)
    (held : GenericSuspended layout i.sp i.outer f site cont stack x.machine)
    (callers : Callers layout.member i.outer stack)
    (go : (linuxUserVM image instrs.knows).step x (.reply answers) = .next z []) :
    GenericWalkState i z := by
  rcases reply.every answers with reject | ⟨y, u, next, run, solo, _⟩
  · rw [reject] at go; contradiction
  rw [go] at next; cases next
  have ag := call.agrees.reply go
  have suffix := remaining u run
  obtain ⟨sameRsp, env⟩ := i.replyOk call.agrees call.pending facts go run solo suffix
  rcases reply_landing call.pending go run with ⟨b, hbc, entered⟩ | signal
  · have known := i.usable (Shifted.start u) (running_relation ag run).boundary suffix
    have resumed := held.resumeEither sameRsp hbc entered known
    obtain ⟨_, _, _, _, rfl⟩ := Thread.enter_eq_some entered
    exact .user ag run solo env (.start _) suffix resumed callers
  · have clear := callSteps_clean (floor := sizeOf i.outer) suffix ag run solo (by
      intro _ last endAt marked
      obtain ⟨_, _, _, _, stackEq, _⟩ := i.returned endAt
      have lt := signalMarked_size marked
      rw [stackEq] at lt
      exact (Nat.lt_irrefl _) lt)
    exact (clear (signal ▸ handler_marked (callers_sizeOf_le callers))).elim

end ProvableZdr.Mallocng.ScratchDepth.Interior
