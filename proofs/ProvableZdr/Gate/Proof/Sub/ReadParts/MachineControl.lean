import ProvableZdr.Gate.Proof.Sub.ReadParts.ReadFrameLayout
import ProvableZdr.Gate.Proof.Sub.ReadParts.MachineFrame
import ProvableZdr.Gate.Contracts.Receive.WrapperReplyKernel
import ProvableZdr.Gate.Contracts.Wire.WrapperReturn
import ProvableZdr.Gate.Contracts.Wire.WritePendingDelay
import ProvableZdr.Gate.Contracts.Wire.WriteReplyEffects
import ProvableZdr.Gate.Contracts.Reply.SavedEntryIssue
import ProvableZdr.Gate.Contracts.CallSetup.PhaseEntrySources
import ProvableZdr.Gate.Proof.WriteKernelHistory
import ProvableZdr.Gate.LinuxLemmas.ExternalPipe

/-! # Machine control after PID 1's read at the read site

`readSuccessor_machine_of` proves the `machine` field of `ReadSuccessor` under `ReadSiteSuccessor`'s
hypotheses, given `RspAtHeaderRead` and `ReadSiteUnpaused` (no
earlier PID-1 pause; stated here until the extra invariant names it).

* Image, private-write and backing fields: the read changes only BSS-backing pages (`KRel`), and
  every read-only load segment lies outside BSS pages `0x408`–`0x554` (`BackingPages.unique`).
* Scrub and dispatcher fields: PID 1 is pending or blocked before the step (no scrub context), and
  any context after it is at the read wrapper's `ret` `0x4000d0` (`ReadControl`). The terminal
  scrub field needs `ReadSiteUnpaused`: the read writes BSS, so an earlier pause would break the
  zero-filled terminal observation.
* Selected successor (a returning reply only): the issuing `SYSCALL` at `0x4000ce` comes from the
  saved entry's interval (`entry_interval`, `savedEntryIssue_of_machine`), no reply lies between it
  and this one (`pending_interval_first_reply`), so the processor is the one at the issue, and the
  `ret` at `0x4000d0` is ready. Copies of the private CPU-path helpers of
  `Contracts/Receive/WrapperReplyKernel.lean` are marked as copies. -/

namespace ProvableZdr.Gate.Proof.ReadParts
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUserProofs.Bridge
open X86 X86Proofs X86.UserProcess CallSetup Contracts.Wire Contracts.Reply

/-- No reached state before a read-site step is at the terminal pause. The extra invariant is to
carry this statement (with the scrub `terminal` item); it is taken as a hypothesis until then. -/
def ReadSiteUnpaused : Prop := ∀ {h s w d u es c}, Invariant installed h s w → MachineInv s →
    siteAt h s = .readFrame → Engine.step P s d = .next u es → (Edge.mk s d u es).call = some c →
    c.tid = pid1 → c.nr = 0 → ∀ e ∈ h, ¬ Control.AtPause e.before

private theorem pid1_blocked_away {s : KernelState} (mi : MachineInv s) {task : Task} {entry wait}
    (found : s.external.task? pid1 = some task) (phase : task.phase = .blocked entry wait) :
    s.external.current ≠ some pid1 := by
  intro current
  obtain ⟨_, procs⟩ := mi.procs
  have valid := procs.tasks
  simp [KernelData.tasksValid, KernelData.currentTask?, current, found, phase] at valid

/-! ### Copies of private helpers of `Contracts/Receive/WrapperReplyKernel.lean` -/

/-- Copy of the private `pending_cpu_step` (`Contracts/Receive/WrapperReplyKernel.lean`). -/
private theorem pending_cpu_step {s u d es task entry} (current : s.external.current = some pid1)
    (found : s.external.task? pid1 = some task) (phase : task.phase = .syscall entry)
    (other : ∀ ans, d ≠ .reply ans) (step : Engine.step P s d = .next u es) :
    u = {s with external := u.external} := by
  cases d with
  | reply ans => exact (other ans rfl).elim
  | run i => rw [VM.engine_run_pending i current found phase] at step; contradiction
  | resume tid ans => rw [VM.engine_resume_pending tid ans current found phase] at step; contradiction
  | schedule tid =>
    by_cases eq : tid = pid1
    · subst tid
      rw [VM.engine_schedule_current current found (.inr ⟨entry, phase⟩)] at step
      cases (Step.Result.next.inj step).1; rfl
    · rw [VM.engine_schedule_other_pending current found phase eq] at step; contradiction
  | trigger file answers =>
    rcases VM.engine_trigger_every P s file answers with reject | ⟨_, _, _, _, _, _, _, ran, _⟩
    · rw [reject] at step; contradiction
    · cases (Step.Result.next.inj (step.symm.trans ran)).1; rfl
  | network id event =>
    have v := congrArg EngineProjection.EngineSocketView.machine (EngineProjection.network_view step)
    exact congrArg (fun t : KernelState => {t with external := u.external}) v
  | externalPipeEnd _ => external_pipe_end
  | reapExternal pid =>
    simp only [Engine.step] at step
    repeat' first | contradiction | split at step
    cases step; rfl

/-- Copy of the private `pending_path_cpu_eq` (`Contracts/Receive/WrapperReplyKernel.lean`). -/
private theorem pending_path_cpu_eq {s tail t task entry} (path : DispatcherPath s tail t)
    (current : s.external.current = some pid1) (found : s.external.task? pid1 = some task)
    (phase : task.phase = .syscall entry) (first : ∀ e ∈ tail, ∀ ans, e.decision ≠ .reply ans) :
    t = {s with external := t.external} := by
  induction path with
  | nil => rfl
  | @cons s d u es rest t run _ _ ih =>
    obtain ⟨cur, lookup, _⟩ := pending_nonreply_frame current found phase (first _ List.mem_cons_self) run
    have head := pending_cpu_step current found phase (first _ List.mem_cons_self) run
    have tail := ih cur lookup (fun e mem => first e (List.mem_cons_of_mem _ mem))
    exact tail.trans (congrArg (fun z : KernelState => {z with external := t.external}) head)

/-- Copy of the private `completed_ready_at` (`Contracts/Receive/WrapperReplyKernel.lean`). -/
private theorem completed_ready_at {s r : KernelState} (src : ReadyToStepAt 0 true s)
    (cpu : VM.ProcessorReady r) (value : BitVec 64) (k : KernelData) :
    ReadyToStepAt 0 true (VM.returned r (Syscall.entryOf s) value k) := by
  letI : X86.Machine.Bindings := Platform.Profile.bindings 0
  letI : Helpers.Translate_Linear_To_Physical.Semantics KernelData :=
    ⟨LinuxUser.Machine.Platform.translate (pageFaultPresent := true)⟩
  letI : Helpers.Handle_Vectored_Event.Semantics KernelData := ⟨LinuxUser.Machine.Platform.deliver⟩
  letI := memoryModel 0 true
  let ctx := (Syscall.entryOf s).complete value
  have flags : ctx.RFLAGS = BitVec.and s.RFLAGS (~~~(0x10000 : BitVec 64)) := by
    change (Syscall.entryOf s).returnPoint.rflags &&& _ = _
    rw [Syscall.entryOf_returnPoint]; rfl
  have valid : Machine.Profile.validSegments ctx = true := by
    have seg : Machine.Profile.validSegments (Machine.ThreadContext.capture s) = true := src.model.valid
    simp only [Machine.Profile.validSegments, Bool.and_eq_true, and_assoc] at seg ⊢
    obtain ⟨_, _, data, bases, _⟩ := seg
    rw [show ctx.CS = Machine.userCodeSegment from rfl, show ctx.SS = Machine.userStackSegment from rfl]
    exact ⟨by decide, by decide, data, bases, by decide, by decide, by decide, by decide,
      by decide, by decide, by decide, by decide⟩
  have tf : Prelude.RFLAGS.TrapFlagClear ctx.RFLAGS := by
    constructor; rw [flags, Syscall.tf_and_not_rf]; exact src.ready.tf.tf
  have rf : Prelude.RFLAGS.ResumeFlagClear ctx.RFLAGS := by
    constructor; rw [flags]; exact Syscall.rf_clear _
  have ac : ctx.RFLAGS.AC = 0 := by
    rw [flags, Syscall.ac_and_not_rf]; exact src.model.ac
  exact ⟨⟨flatCode64_of_validSegments _ valid, cpu.efer, cpu.cr4, cpu.debug, cpu.aet⟩,
    ⟨cpu.event, cpu.active, src.ready.sti, src.ready.movss, src.ready.singleStep, src.ready.taskSwitch,
      src.ready.breakpoint, src.ready.busLock, tf, rf, rfl, cpu.msr⟩,
    @DecoderFeatures.of_sameControls (Platform.Profile.bindings 0) KernelData r _
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ cpu.features,
    ⟨valid, cpu.efer.lma, cpu.efer.lme, ac, cpu.cr0Value, cpu.cr4Value, rfl, cpu.debug.value, cpu.supported⟩⟩

/-- Copy of the private `writes_not_mem` (`Contracts/Receive/WrapperReplyKernel.lean`). -/
private theorem writes_not_mem {cs : List Component} (check : cs.all (fun c => !c.isMem) = true)
    (c : Component) (mem : c ∈ cs) : c.isMem = false := by
  simpa using List.all_eq_true.mp check c mem

/-! ### The read wrapper's `SYSCALL` (`0x4000ce`) and `ret` (`0x4000d0`) -/

private theorem read_syscall_bytes : ∀ x ∈ codeRange (0x4000ce : BitVec 64) [0x0f, 0x05], x ∈ Img.code :=
  Lift.codeRange_sub_section (s := Img.textSection) (sections := Img.sections)
    (by simp [Img.sections]) 0xce 2 (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl

/-- Executing the measured `0f 05` at `0x4000ce` (`wrapper_syscall_entry` for the read wrapper). -/
private theorem read_syscall_entry {h s w} (inv : Invariant installed h s w) (active : gateUser s)
    (site : s.RIP = 0x4000ce) (i : StepInputs) :
    ∃ task, s.external.task? pid1 = some task ∧
      Engine.step P s (.run i) = .next (Syscall.pending s pid1 task i.bits) [] := by
  have machine := inv.endpoint.refined.machine
  have lo : 0x400000 ≤ s.RIP.toNat := by rw [site]; decide
  have hi : s.RIP.toNat < 0x407000 := by rw [site]; decide
  have single : s.RIP.toNat ∉ ReleasePC.repeatString := by rw [site]; decide
  have ready := (machine.gateAt active lo hi).ready single i
  have setup := machine.syscall active
  obtain ⟨ref, _, _⟩ := machine.user active
  have actual := TaskAt.lookup ref.toTaskAt
  have bytes : ∀ x ∈ codeRange s.RIP [0x0f, 0x05], x ∈ Img.code := by rw [site]; exact read_syscall_bytes
  have code := machine.fetch active bytes
  obtain ⟨fetch, low⟩ := codeAt_of_codeIn code (by decide) (by decide)
  have user : ∀ ph : Task.Phase, ph.isUser = true → ph = .user := by
    intro ph hu; cases ph <;> first | rfl | contradiction
  exact ⟨ref.task, actual, Syscall.engineStep_syscall s pid1 ref.task i active.1 actual
    (user _ ref.user) ref.spacePresent ready setup.lstar setup.sce fetch low⟩

/-- `Control.GateInstruction` at the read wrapper's `ret` (`wrapper_ret_instruction` for
`0x4000d0`). -/
private theorem read_ret_instruction {s : KernelState} {tsc pfp} (atPC : s.RIP = 0x4000d0)
    (next : ReadyToStepAt tsc pfp s) (read : Readable s.external (stackPtr s) 8)
    (low : (stackTop s).toNat < LinuxUserProofs.Memory.userLimit) : Control.GateInstruction s := by
  letI : X86.Machine.Bindings := Platform.Profile.bindings tsc
  letI : Helpers.Translate_Linear_To_Physical.Semantics KernelData :=
    ⟨LinuxUser.Machine.Platform.translate (pageFaultPresent := pfp)⟩
  letI : Helpers.Handle_Vectored_Event.Semantics KernelData := ⟨LinuxUser.Machine.Platform.deliver⟩
  letI := memoryModel tsc pfp
  have mid : ReadyMidRepAt tsc pfp s := next.midRep
  have mkPre : ∀ (t : KernelState)
      (same : Control.GuardFrame t s)
      (j : StepInputs), t.RIP = 0x4000d0 ∧ ForAllInputs (DataRetPre 0x4000d0) (attemptState t j.bits) := by
    intro t same j
    have rip : t.RIP = 0x4000d0 := same.rip.trans atPC
    have access : Readable t.external (stackPtr t) 8 := by
      rw [same.stackPtr]; exact (same.readable _ _).mpr read
    have word : stackTop t = stackTop s := same.stackTop
    exact ⟨rip, (forAllInputs_dataRetPre (s := attemptState t j.bits) rip).mpr
      ⟨access, by change (stackTop t).toNat < _; rw [word]; exact low⟩⟩
  refine ⟨⟨Contracts.Wire.wrapperRetLocation false, atPC ▸ (by kernel_rfl), ?_⟩, fun _ => mid.of_inputs, ?_⟩
  · intro t view j
    obtain ⟨rip, pre⟩ := mkPre t view j
    rw [rip]
    simp [Contracts.Wire.wrapperRetLocation, Img.Fn.f_4000c0.b2, Control.guards,
      show Img.place_f_4000c0.pc Img.Fn.f_4000c0.code 5 = 0x4000d0 from rfl]
    exact ⟨pre, writesOk_noMem (writes_not_mem (by kernel_rfl))⟩
  · intro repeated; rw [next.ready.repeatClear] at repeated; contradiction

/-- A returning reply to PID 1's pending read restores the processor PID 1 had at the issuing
`SYSCALL` (`0x4000ce`): no reply lies between that issue and this reply
(`pending_interval_first_reply`), so the CPU state is unchanged since the issue. -/
private theorem read_reply_ready {h s w answers u es}
    (inv : Invariant installed h s w) (mi : MachineInv s)
    {caller : KernelData.PendingSyscall s.external pid1} {value : BitVec 64} {r : Syscalls.Result}
    (pending : s.external.pendingSyscall? pid1 = some caller)
    (number : (Engine.syscallNumber caller.entry.context).toNat = 0)
    (ran : Syscalls.execute s.external (Engine.syscallNumber caller.entry.context)
      (Engine.syscallArguments caller.entry.context) answers (Engine.cpuInfo P) = .ok r)
    (retOut : r.outcome = .returns value) (rTasks : r.kernel.tasks = s.external.tasks)
    (step : Engine.step P s (.reply answers) = .next u es) :
    VM.SyscallSetup u ∧ ReadyToStepAt 0 true u := by
  obtain ⟨found, phase, current⟩ := Contracts.Attempt.ref_task caller
  have held : SavedEntry s caller.entry := ⟨caller.task, found, .inl phase⟩
  obtain ⟨front, issue, delay, span⟩ := entry_interval inv.reached held
  obtain ⟨pc, record, retEq⟩ := savedEntryIssue_of_machine @reached_machineInv inv span
  have first := pending_interval_first_reply inv span ⟨current, caller.task, found, phase⟩
    @reached_machineInv
    (fun inv mi step => write_reply_excludes_pending inv mi inv.childSource step)
    (fun inv mi accepted pend => selected_pending_before_kept_resume accepted
      (fun ran => (Pid1Phase.resume_kept inv mi ran).1) pend)
  have atRetPC := read_return_pc (mi.pid1Ctx.pending found phase) number
  have pcEq : pc = 0x4000ce := by
    have eq := congrArg (fun x : BitVec 64 => x - 2) (retEq.symm.trans atRetPC)
    simpa [BitVec.add_sub_cancel] using eq
  subst pcEq
  obtain ⟨j, runDec, sel, atIssue⟩ := parentInstruction_source record
  obtain ⟨wt, snap⟩ := inv.prefix front.length issue (by rw [span.split]; simp)
  have src : Invariant installed front issue.before wt := by rw [span.split] at snap; simpa using snap
  obtain ⟨issueStep, path⟩ := last_segment (e := issue) (span.split ▸ inv.reached)
  obtain ⟨itask, _, expected⟩ := read_syscall_entry src sel atIssue j
  rw [runDec] at issueStep
  obtain ⟨vEq, _⟩ := Step.Result.next.inj (issueStep.symm.trans expected)
  let ent := Syscall.entryOf (attemptState issue.before j.bits)
  let waiting := {itask with phase := Task.Phase.syscall ent}
  have curV : issue.after.external.current = some pid1 := vEq ▸ sel.1
  have lookupV : issue.after.external.task? pid1 = some waiting := by
    rw [vEq]; simp [Syscall.pending, task?_setTask, waiting, ent, Syscall.entryOf]
  have holdV : waiting.phase = .syscall ent := rfl
  have entEq : ent = caller.entry := by
    obtain ⟨t', look, ph'⟩ := span.after
    obtain rfl := Option.some.inj (lookupV.symm.trans look)
    rcases ph' with ph' | ⟨_, ph'⟩
    · exact Task.Phase.syscall.inj ph'
    · cases ph'
  obtain ⟨_, lookupS, _⟩ := pending_before_reply path curV lookupV holdV first
  have sameCPU : s = {issue.after with external := s.external} :=
    pending_path_cpu_eq path curV lookupV holdV first
  have quiet : ∀ a, r.kernel.task? pid1 = some a → a.signalPending = false ∧ a.rseqNotify = false := by
    intro a look
    have was : s.external.task? pid1 = some a := by simpa only [KernelData.task?, rTasks] using look
    exact ⟨inv.endpoint.pid1Quiet.not_pending was, (Receive.pid1_rseq_none mi was).2⟩
  obtain ⟨c, returned, _⟩ :=
    returning_reply_state pending (inv.endpoint.pid1Process.seccomp caller) ran retOut quiet step
  have cTask : c.task = caller.task := by
    have cp : r.kernel.task? pid1 = some c.task := Option.get_mem c.present
    have p1 : s.external.task? pid1 = some c.task := by
      simpa only [KernelData.task?, rTasks] using cp
    exact Option.some.inj (p1.symm.trans found)
  have cEntry : c.entry = ent :=
    (Task.Phase.syscall.inj ((Cleanup.phase_of_pending c).symm.trans
      (cTask ▸ Cleanup.phase_of_pending caller))).trans entEq.symm
  have atRet : u = VM.returned s ent value u.external := by
    rw [returned]; change VM.returned s c.entry value _ = _; rw [cEntry]; rfl
  have srcM := src.endpoint.refined.machine
  have lo : 0x400000 ≤ issue.before.RIP.toNat := by rw [atIssue]; decide
  have hi : issue.before.RIP.toNat < 0x407000 := by rw [atIssue]; decide
  have single : issue.before.RIP.toNat ∉ ReleasePC.repeatString := by rw [atIssue]; decide
  have start : ReadyToStepAt 0 true issue.before := (srcM.gateAt sel lo hi).ready single {}
  have processor : VM.ProcessorReady s := by
    have cpu : VM.ProcessorReady {issue.after with external := s.external} := by
      rw [vEq]
      exact (VM.processorReady_afterSyscall (VM.ReadyToStepAt.processor start) j.bits).external _
    exact sameCPU ▸ cpu
  have setupS : VM.SyscallSetup s := by
    have hs := srcM.syscall sel
    constructor
    · calc s.IA32_LSTAR = issue.after.IA32_LSTAR := by
             have h := congrArg (fun z : KernelState => z.IA32_LSTAR) sameCPU; exact h
           _ = _ := vEq ▸ hs.lstar
    · calc s.IA32_EFER.SCE = issue.after.IA32_EFER.SCE := by
             have h := congrArg (fun z : KernelState => z.IA32_EFER.SCE) sameCPU; exact h
           _ = _ := vEq ▸ hs.sce
  refine ⟨atRet ▸ (show VM.SyscallSetup (VM.returned s ent value u.external) from
    ⟨setupS.lstar, setupS.sce⟩), ?_⟩
  exact atRet ▸ completed_ready_at (start.attemptState j.bits) processor value u.external

/-! ### Image layout across the read -/

/-! ### Assembly -/

/-- Machine control of a read-site successor from the kernel relation, the successor's
`ReadControl`, and the selected successor's syscall setup and `ret` instruction. -/
private theorem machine_of_control {h w} {e : Edge} {buf count : Nat}
    (inv : Invariant installed h e.before w)
    (rel : KRel buf count e.before.external e.after.external)
    (sNone : Control.scrubContext e.before = none) (control : ReadControl e.after)
    (unpaused : ∀ z ∈ h, ¬ Control.AtPause z.before)
    (live : Control.selected e.after → VM.SyscallSetup e.after ∧ Control.GateInstruction e.after) :
    Control.MachineControl (h ++ [e]) e.after := by
  have m := inv.endpoint.refined.machine
  have pc : ∀ ctx, Control.scrubContext e.after = some ctx → ctx.RIP = 0x4000d0 := by
    intro ctx hctx
    cases control with
    | returned cut =>
      cases cut with
      | live user rip _ =>
        rw [Control.activeContext user.1 user.2] at hctx
        cases Option.some.inj hctx
        exact rip
      | parked _ found phase rip _ =>
        simp [Control.scrubContext, found, phase] at hctx
        subst hctx
        exact rip
    | blocked _ found phase _ =>
      simp [Control.scrubContext, found, phase] at hctx
  have guardAway : ¬ Control.PauseGuardCut e.after := by
    rintro (⟨ctx, live, rep | loop⟩ | ⟨t, ent, lookup, ph, num⟩)
    · rw [pc ctx live] at rep
      exact absurd rep (by decide)
    · rw [pc ctx live] at loop
      exact absurd loop (by decide)
    · cases control with
      | returned cut =>
        cases cut with
        | live user _ _ =>
          have u2 := user.2
          simp only [lookup, Option.any_some] at u2
          rcases ph with ph | ph <;> simp [ph, Task.Phase.isUser] at u2
        | parked _ found phase _ _ =>
          obtain rfl := Option.some.inj (found.symm.trans lookup)
          rcases ph with ph | ph <;> rw [phase] at ph <;> cases ph
      | blocked _ found phase read =>
        obtain rfl := Option.some.inj (found.symm.trans lookup)
        rcases ph with ph | ph
        · rw [phase] at ph; cases ph
        · rw [phase] at ph
          injection ph with hen _
          subst hen
          rw [num] at read
          exact absurd read (by decide)
  have offStos : (0x4000d0 : BitVec 64).toNat ∉ ReleasePC.stos := by decide
  have offPause : (0x4000d0 : BitVec 64).toNat ∉ ReleasePC.pauseLoop := by decide
  have scrub : Control.ScrubProgress (h ++ [e]) e.after := by
    constructor
    · intro ctx live site
      rw [pc ctx live] at site
      exact (offStos site).elim
    · intro pre edge tail split peer ctx live site a n v progress
      rcases List.eq_nil_or_concat tail with rfl | ⟨prior, last, rfl⟩
      · obtain ⟨rfl, rfl⟩ := List.append_singleton_inj.mp split
        rw [sNone] at live
        cases live
      · have eqn : h ++ [e] = (pre ++ edge :: prior) ++ [last] := by
          simpa only [List.concat_eq_append, List.append_assoc, List.cons_append] using split
        exact m.scrub.peer pre edge prior (List.append_singleton_inj.mp eqn).1 peer ctx live site a n v progress
    · rintro (⟨ctx, live, site⟩ | ⟨z, member, pause⟩)
      · rw [pc ctx live] at site
        exact (offPause site).elim
      · rcases List.mem_append.mp member with past | last
        · exact (unpaused z past pause).elim
        · obtain rfl := List.mem_singleton.mp last
          obtain ⟨ctx, live, _⟩ := pause
          rw [sNone] at live
          cases live
    · exact fun guard => (guardAway guard).elim
  have small (ctx) (live : Control.scrubContext e.after = some ctx) : ctx.RIP.toNat < 0x4011b1 := by
    rw [pc ctx live]; decide
  have dispatcher : Control.DispatcherFrame e.after := by
    constructor
    · intro ctx live range
      have := small ctx live
      omega
    · intro ctx live range
      have := small ctx live
      rcases range with range | range
      · omega
      · rw [range] at this; exact absurd this (by decide)
    · intro ctx live target ret atPC
      have lower : ∀ row ∈ ReleasePC.cryptoCalls, 0x4011b1 ≤ row.1 := by decide +kernel
      exact (Nat.not_le_of_gt (small ctx live) (lower _ atPC)).elim
    all_goals
      intro ctx live site
      rw [pc ctx live] at site
      exact absurd site (by decide)
  obtain ⟨backing,priv⟩ := read_private m rel
  exact Successor.machine_of_layout (images_of_krel inv rel) scrub dispatcher priv backing
    (fun sel => (live sel).1) (fun sel => .inl (live sel).2)

/-- `ReadSuccessor.machine` under `ReadSiteSuccessor`'s hypotheses, given
`RspAtHeaderRead` and `ReadSiteUnpaused`. -/
theorem readSuccessor_machine_of (rsp : RspAtHeaderRead) (unpaused : ReadSiteUnpaused)
    {h s w d u es c} (inv : Invariant installed h s w) (mi : MachineInv s)
    (site : siteAt h s = .readFrame) (step : Engine.step P s d = .next u es)
    (call : (Edge.mk s d u es).call = some c) (pid : c.tid = pid1) (nr : c.nr = 0) :
    Control.MachineControl (h ++ [⟨s,d,u,es⟩]) u := by
  obtain ⟨rel, _, _⟩ := readSite_krel rsp inv mi site step call pid nr
  have control := readSuccessor_control inv mi site step call pid nr
  have past := unpaused inv mi site step call pid nr
  have mi' := machineInv_step inv mi step
  refine machine_of_control (e := ⟨s,d,u,es⟩) inv rel ?_ control past ?_
  · cases d with
    | reply answers =>
      rcases c with ⟨ctid, cnr, cargs, cres⟩
      dsimp only at pid
      subst pid
      obtain ⟨ref, _, _, _, _⟩ := Contracts.Attempt.call_reply rfl call
      obtain ⟨found, phase, _⟩ := Contracts.Attempt.ref_task ref
      simp [Control.scrubContext, found, phase]
    | resume tid answers =>
      obtain ⟨owner, task, entry, wait, found, phase, _⟩ := Contracts.Attempt.call_resume rfl call
      cases owner.symm.trans pid
      simp [Control.scrubContext, found, phase]
    | _ => cases call
  · intro sel
    have rip : u.RIP = 0x4000d0 := by
      cases control with
      | returned cut =>
        cases cut with
        | live _ rip _ => exact rip
        | parked away _ _ _ _ => exact absurd sel.1 away
      | blocked away _ _ _ => exact absurd sel.1 away
    cases d with
    | reply answers =>
      rcases c with ⟨ctid, cnr, cargs, cres⟩
      dsimp only at pid nr
      subst pid
      subst nr
      obtain ⟨r, dispatch, finish, _, _, effect, _⟩ := read_site_dispatch_checked inv site step call rfl rfl
      obtain ⟨ref, pend, nrRef, argsEq, _⟩ := Contracts.Attempt.call_reply rfl call
      have zeroNat : (Engine.syscallNumber ref.entry.context).toNat = 0 := nrRef.symm
      have zero : Engine.syscallNumber ref.entry.context = 0 := BitVec.eq_of_toNat_eq zeroNat
      have ran : Syscalls.execute s.external (Engine.syscallNumber ref.entry.context)
          (Engine.syscallArguments ref.entry.context) answers (Engine.cpuInfo P) = .ok r := by
        rw [zero, ← argsEq]
        exact dispatch
      cases how : r.outcome with
      | returns v =>
        rw [how] at effect
        obtain ⟨tasksR⟩ := effect
        obtain ⟨setupU, readyU⟩ := read_reply_ready inv mi pend zeroNat ran how tasksR step
        obtain ⟨read, low⟩ := Receive.ret_stack_ready mi' sel (by rw [rip]; decide) (by rw [rip]; decide)
          (by rw [rip]; decide +kernel)
        exact ⟨setupU, read_ret_instruction rip readyU read low⟩
      | blocked =>
        exfalso
        simp only [Engine.completeSyscall, how, Rseq.guardTransition] at finish
        split at finish <;> try contradiction
        split at finish
        · cases finish; cases sel.1
        · split at finish <;> try contradiction
          split at finish <;> try contradiction
          cases finish
          cases sel.1
      | _ => rw [how] at effect; cases effect
    | resume tid answers =>
      exfalso
      obtain ⟨owner, task, entry, wait, found, phase, _⟩ := Contracts.Attempt.call_resume rfl call
      cases owner.symm.trans pid
      obtain ⟨r, ran, uExt⟩ := Contracts.Attempt.resume_step_run step
      have kept := Pid1Phase.resume_saved inv mi ran
      exact pid1_blocked_away mi found phase (kept.selected (uExt ▸ sel.1))
    | _ => cases call

end ProvableZdr.Gate.Proof.ReadParts
