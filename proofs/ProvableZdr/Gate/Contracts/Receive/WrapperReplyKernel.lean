import ProvableZdr.Gate.Census.RunCensus
import ProvableZdr.Gate.Contracts.CallSetup.SavedReadable
import ProvableZdr.Gate.Contracts.Wire.Syscall
import ProvableZdr.Gate.Contracts.Wire.WrapperReturn

/-! # Generic reply-to-RET kernel transport for non-blocking PID-1 wrappers

Shared by LOAD's creating open (`0x4003c6 -> 0x4003c8`), WEIGHTS' model write
(`0x40016e -> 0x400170`), and WEIGHTS' model close (`0x400232 -> 0x400234`).

Given a reached state with `MachineInv`, any non-blocking PID-1 syscall reply returns cleanly to
the wrapper's `ret` PC with:
* `t.rseq = none ∧ t.rseqNotify = false` (from `mi.childCalls.rseq` and `mi.procs`);
* `ReadyToStepAt 0 true u` and `VM.SyscallSetup u` (`completed_ready_at`, with the processor of the
  issuing `SYSCALL` carried to the reply by `pending_path_cpu_eq`);
* `Readable u.external (stackPtr u) 8` and `(stackTop u).toNat < userLimit` (directly from
  `mi'.pid1Stack.frames`, requiring no separate call-frame stack-bound proof);
* `Control.GateInstruction u` and `Control.MachineControl (h ++ [e]) u`. -/

namespace ProvableZdr.Gate.Proof.Receive
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUserProofs.Bridge
open X86 X86Proofs X86.UserProcess CallSetup

/-- Every task in a `MachineInv` state has no rseq registration and no pending rseq refresh. -/
theorem pid1_rseq_none {s : KernelState} (mi : MachineInv s) {t : Task}
    (found : s.external.task? pid1 = some t) :
    t.rseq = none ∧ t.rseqNotify = false := by
  obtain ⟨_, facts⟩ := mi.procs
  exact ⟨mi.childCalls.rseq pid1 t found, mi.childCalls.refresh facts.tasks found⟩

private theorem callSite_continuation_lt_limit :
    gateCallSites.all (fun r => decide ((r.pc + BitVec.ofNat 64 r.form.length).toNat <
      LinuxUserProofs.Memory.userLimit)) = true := by
  decide +kernel

/-- At any reached gate `ret` instruction, `mi.pid1Stack.frames` directly supplies readability of the
top stack word and the user-address bound on its saved continuation PC. -/
theorem ret_stack_ready {u : KernelState} (mi : MachineInv u) (active : Control.selected u)
    (lo : 0x400000 ≤ u.RIP.toNat) (hi : u.RIP.toNat < 0x407000)
    (opcode : Qemu.image.byte (0x23000 + (u.RIP.toNat - 0x400000)) = 0xc3) :
    Readable u.external (stackPtr u) 8 ∧
      (stackTop u).toNat < LinuxUserProofs.Memory.userLimit := by
  obtain ⟨h', _, live, atRet⟩ := mi.pid1Stack.frames
  obtain ⟨f, tail, stackEq, spEq⟩ := atRet active lo hi opcode
  have mem : f ∈ callStack h' := stackEq ▸ List.mem_cons_self
  have saved : SlotSaved u f := live f mem
  have read : Readable u.external (stackPtr u) 8 := spEq ▸ saved.readable active.1
  have topEq : stackTop u = f.continuation := saved.stackTop_eq active spEq
  obtain ⟨_, _, _, _, _, callLen⟩ := callStack_origin mem
  obtain ⟨row, rowMem, rowPC, rowLen⟩ := gateCallSite_of_length callLen
  have bound := of_decide_eq_true (List.all_eq_true.mp callSite_continuation_lt_limit row rowMem)
  have contEq : f.continuation = row.pc + BitVec.ofNat 64 row.form.length := by
    unfold CallFrame.continuation
    rw [rowPC, ← rowLen]
    rfl
  refine ⟨read, ?_⟩
  rw [topEq, contEq]
  exact bound

private theorem writes_not_mem {cs : List Component} (check : cs.all (fun c => !c.isMem) = true)
    (c : Component) (mem : c ∈ cs) : c.isMem = false := by
  simpa using List.all_eq_true.mp check c mem

private noncomputable def createRetLocation : Control.Location :=
  ⟨⟨Img.Fn.f_4003b0.fn, Img.place_f_4003b0⟩, 2, 5, Img.Fn.f_4003b0.b2 Img.place_f_4003b0⟩

private noncomputable def closeRetLocation : Control.Location :=
  ⟨⟨Img.Fn.f_400220.fn, Img.place_f_400220⟩, 2, 7, Img.Fn.f_400220.b2 Img.place_f_400220⟩

/-- `Control.GateInstruction` at any of the three receive/weights wrapper `ret` PCs. -/
theorem wrapper_ret_instruction {s : KernelState} {tsc pfp}
    (pc : s.RIP = 0x4003c8 ∨ s.RIP = 0x400170 ∨ s.RIP = 0x400234)
    (next : ReadyToStepAt tsc pfp s) (read : Readable s.external (stackPtr s) 8)
    (low : (stackTop s).toNat < LinuxUserProofs.Memory.userLimit) : Control.GateInstruction s := by
  letI : X86.Machine.Bindings := Platform.Profile.bindings tsc
  letI : Helpers.Translate_Linear_To_Physical.Semantics KernelData :=
    ⟨LinuxUser.Machine.Platform.translate (pageFaultPresent := pfp)⟩
  letI : Helpers.Handle_Vectored_Event.Semantics KernelData := ⟨LinuxUser.Machine.Platform.deliver⟩
  letI := memoryModel tsc pfp
  have mid : ReadyMidRepAt tsc pfp s := next.midRep
  have mkPre : ∀ {target : BitVec 64} (atPC : s.RIP = target) (t : KernelState)
      (same : Control.GuardFrame t s) (j : StepInputs),
      t.RIP = target ∧ ForAllInputs (DataRetPre target) (attemptState t j.bits) := by
    intro target atPC t same j
    have rip : t.RIP = target := same.rip.trans atPC
    have access : Readable t.external (stackPtr t) 8 := by
      rw [same.stackPtr]; exact (same.readable _ _).mpr read
    have word : stackTop t = stackTop s := same.stackTop
    exact ⟨rip, (forAllInputs_dataRetPre (s := attemptState t j.bits) rip).mpr
      ⟨access, by change (stackTop t).toNat < _; rw [word]; exact low⟩⟩
  rcases pc with atPC | atPC | atPC
  · refine ⟨⟨createRetLocation, atPC ▸ (by kernel_rfl), ?_⟩, fun _ => mid.of_inputs, ?_⟩
    · intro t view j
      obtain ⟨rip, pre⟩ := mkPre atPC t view j
      rw [rip]
      simp [createRetLocation, Img.Fn.f_4003b0.b2, Control.guards,
        show Img.place_f_4003b0.pc Img.Fn.f_4003b0.code 5 = 0x4003c8 from rfl]
      exact ⟨pre, writesOk_noMem (writes_not_mem (by kernel_rfl))⟩
    · intro repeated; rw [next.ready.repeatClear] at repeated; contradiction
  · refine ⟨⟨Contracts.Wire.wrapperRetLocation true, atPC ▸ (by kernel_rfl), ?_⟩, fun _ => mid.of_inputs, ?_⟩
    · intro t view j
      obtain ⟨rip, pre⟩ := mkPre atPC t view j
      rw [rip]
      simp [Contracts.Wire.wrapperRetLocation, Img.Fn.f_400160.b2, Control.guards,
        show Img.place_f_400160.pc Img.Fn.f_400160.code 5 = 0x400170 from rfl]
      exact ⟨pre, writesOk_noMem (writes_not_mem (by kernel_rfl))⟩
    · intro repeated; rw [next.ready.repeatClear] at repeated; contradiction
  · refine ⟨⟨closeRetLocation, atPC ▸ (by kernel_rfl), ?_⟩, fun _ => mid.of_inputs, ?_⟩
    · intro t view j
      obtain ⟨rip, pre⟩ := mkPre atPC t view j
      rw [rip]
      simp [closeRetLocation, Img.Fn.f_400220.b2, Control.guards,
        show Img.place_f_400220.pc Img.Fn.f_400220.code 7 = 0x400234 from rfl]
      exact ⟨pre, writesOk_noMem (writes_not_mem (by kernel_rfl))⟩
    · intro repeated; rw [next.ready.repeatClear] at repeated; contradiction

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

/-- Construct `Control.MachineControl (h ++ [e]) u` at any of the three receive/weights wrapper
`ret` PCs (`0x4003c8`, `0x400170`, `0x400234`) from `mi' : MachineInv u` and frame facts. -/
theorem wrapper_ret_machine {h w} {e : Edge} (inv : Invariant installed h e.before w)
    (mi' : MachineInv e.after) (active : Control.selected e.after)
    (pc : e.after.RIP = 0x4003c8 ∨ e.after.RIP = 0x400170 ∨ e.after.RIP = 0x400234)
    (setup : VM.SyscallSetup e.after) (ready : ReadyToStepAt 0 true e.after)
    (images : Control.ImageLayout (h ++ [e]) e.after)
    (spaces : e.after.external.spaces = e.before.external.spaces)
    (backingBound : e.before.external.backing.nextPage ≤ e.after.external.backing.nextPage)
    (gateByte : ∀ a, Control.gateByte e.after a = Control.gateByte e.before a)
    (priv : Control.PrivateWrites e.after.external) :
    Control.MachineControl (h ++ [e]) e.after := by
  let m := inv.endpoint.refined.machine
  have captured := Control.activeContext active.1 active.2
  have preserve {a b v} (before : Control.filled e.before a b v) : Control.filled e.after a b v :=
    fun addr lo hi => (gateByte addr).trans (before addr lo hi)
  have offStos : e.after.RIP.toNat ∉ ReleasePC.stos := by
    rcases pc with h | h | h <;> rw [h] <;> decide
  have offPause : e.after.RIP.toNat ∉ ReleasePC.pauseLoop := by
    rcases pc with h | h | h <;> rw [h] <;> decide
  have offRep : e.after.RIP ≠ 0x4000a7 := by
    rcases pc with h | h | h <;> rw [h] <;> decide
  have belowMain : e.after.RIP.toNat < 0x4011b1 := by
    rcases pc with h | h | h <;> rw [h] <;> decide
  have lo : 0x400000 ≤ e.after.RIP.toNat := by
    rcases pc with h | h | h <;> rw [h] <;> decide
  have hi : e.after.RIP.toNat < 0x407000 := by
    rcases pc with h | h | h <;> rw [h] <;> decide
  have opcode : Qemu.image.byte (0x23000 + (e.after.RIP.toNat - 0x400000)) = 0xc3 := by
    rcases pc with h | h | h <;> rw [h] <;> decide +kernel
  have scrub : Control.ScrubProgress (h ++ [e]) e.after := by
    constructor
    · intro ctx live site
      cases Option.some.inj (captured.symm.trans live)
      exact (offStos site).elim
    · intro pre edge tail split peer ctx live site a n v progress
      rcases List.eq_nil_or_concat tail with rfl | ⟨prior, last, rfl⟩
      · obtain ⟨rfl, rfl⟩ := List.append_singleton_inj.mp split
        exact preserve progress.observed
      · have eqn : h ++ [e] = (pre ++ edge :: prior) ++ [last] := by
          simpa only [List.concat_eq_append, List.append_assoc, List.cons_append] using split
        exact m.scrub.peer pre edge prior (List.append_singleton_inj.mp eqn).1 peer ctx live site a n v progress
    · intro paused
      apply preserve
      apply m.scrub.terminal
      rcases paused with ⟨ctx, live, cut⟩ | ⟨z, member, pause⟩
      · cases Option.some.inj (captured.symm.trans live)
        exact (offPause cut).elim
      · rcases List.mem_append.mp member with past | last
        · exact .inr ⟨z, past, pause⟩
        · obtain rfl := List.mem_singleton.mp last
          exact .inl pause
    · rintro (⟨ctx, live, rep | loop⟩ | ⟨t, ent, lookup, phase, _⟩)
      · cases Option.some.inj (captured.symm.trans live)
        change e.after.RIP = 0x4000a7 at rep
        exact (offRep rep).elim
      · cases Option.some.inj (captured.symm.trans live)
        exact (offPause loop).elim
      · have user := active.2
        simp only [lookup, Option.any_some] at user
        rcases phase with ph | ph <;> simp [ph, Task.Phase.isUser] at user
  obtain ⟨read, low⟩ := ret_stack_ready mi' active lo hi opcode
  exact Successor.machine_of_layout images scrub (Successor.dispatcher_main active belowMain)
    priv (m.backingPages.of_frame (by simp only [KernelData.space?, spaces]) backingBound) (fun _ => setup)
    (fun _ => .inl (wrapper_ret_instruction pc ready read low))

end ProvableZdr.Gate.Proof.Receive
