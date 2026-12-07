import ProvableZdr.Gate.Proof.Sub.SealSite.CallSite
import ProvableZdr.Gate.Proof.Sub.SealSite.ReleaseRows
import ProvableZdr.Gate.Proof.Sub.SealSite.SleepResult
import ProvableZdr.Gate.Proof.Sub.KfFields.TaskPhases
import ProvableZdr.Gate.Proof.Sub.Pid1Stack.Parked
import ProvableZdr.Gate.Proof.Sub.Pid1Entries.SiteCaller
import ProvableZdr.Gate.Proof.Sub.Pid1Entries.ReadEdgeCore
import ProvableZdr.Gate.Proof.Sub.Kept.OfSrc
import ProvableZdr.Gate.Proof.Sub.Kept.Edge
import ProvableZdr.Gate.Proof.Sub.Kept.FnTop
import ProvableZdr.Gate.Proof.Sub.Kept.BodyLengthCore
import ProvableZdr.Gate.Proof.Machine.ParentFrame
import ProvableZdr.Gate.Proof.Machine.Extra.Wait4HistoryEdges
import ProvableZdr.Gate.Proof.Machine.Extra.Wait4NativeHandlers
import ProvableZdr.Gate.Contracts.CallSetup.PendingFrame
import ProvableZdr.Gate.Contracts.CallSetup.PhaseEntrySources
import ProvableZdr.Gate.Contracts.CallSetup.LastArrival
import ProvableZdr.Gate.Contracts.CallSetup.BlockCrypto
import ProvableZdr.Gate.Contracts.Cleanup.History
import ProvableZdr.Gate.Contracts.Cleanup.FlagBranch
import ProvableZdr.Gate.Census.IdleScrub
import ProvableZdr.Gate.Census.All
import ProvableZdr.Gate.Census.RunCensus
import ProvableZdr.Gate.Contracts.Receive.Pid1VisibleKept

/-! # The zero-result release sleep from the source facts

`release_zero` (`ReleaseZero.lean`) with the source facts of the current state in place of the
`PartsOfInv` and `BlockedShownByResume` premises. The parts at each earlier edge come from
`src_prefix`/`parts_of_src`; the blocked-resume fact is `GenModel.blockedShownByResume_of_src`
(copied, from `Extra.KernelStop.wait4_blocked_kept_of_handlers`). The helpers of
`ReleaseMachine.lean`/`ReleaseSteps.lean` are copied here, under `ZeroSrc`, because those
modules import `OfInv`-dependent modules. Each copy keeps its original proof with `parts inv` replaced by
the parts of the source facts at the same state. -/

namespace ProvableZdr.Gate.Proof
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserProofs X86Proofs CallSetup Census Census.Prov

namespace Sub.SealSite.ZeroSrc
open Sub.Kept

/-! ## Histories -/

/-- The invariant at the source of an earlier edge (a copy of `Sub.Kept.inv_split`). -/
theorem invSplit {h s w pre x tail} (inv : Invariant installed h s w)
    (split : h = pre ++ x :: tail) : ∃ c, Invariant installed pre x.before c := by
  obtain ⟨c, arch⟩ := inv.prefix pre.length x (by simp [split])
  exact ⟨c, by simpa [split] using arch⟩

/-! ## Task phases and calls (a copy of `ReleaseMachine.lean`) -/

theorem taskPhases {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s) :
    Batch.TaskPhases s := by
  have reach := inv.reached
  induction reach generalizing w with
  | boot ok loaded => exact Sub.KfFields.TaskPhases.boot loaded
  | @snoc hist s0 d dst es _ step ih =>
    obtain ⟨v, archived⟩ := inv.prefix hist.length ⟨s0, d, dst, es⟩ (by simp)
    have before : Invariant installed hist s0 v := by simpa using archived
    have srcB : SourceFacts hist s0 :=
      src_prefix src (pre := hist) (e := ⟨s0, d, dst, es⟩) (tail := []) rfl
    exact Sub.KfFields.TaskPhases.step srcB.machine (ih before srcB) step

theorem scrub_none_of_carries {s : KernelState} {task : Task} {entry : SyscallEntry}
    (found : s.external.task? pid1 = some task) (carries : Coverage.Carries task.phase entry) :
    Control.scrubContext s = none := by
  cases hs : Control.scrubContext s with
  | none => rfl
  | some ctx => exact (not_carries_of_shown hs found carries).elim

/-- While PID 1 is blocked, an accepted step other than a resume of PID 1 shows no context
(a copy of `GenModel.blockedShownByResume_of_src`). -/
theorem blocked_resume {h s d u es} {task : Task} {entry : SyscallEntry}
    {wait : Wait} {w : Cursor} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (found : s.external.task? pid1 = some task) (blocked : task.phase = .blocked entry wait)
    (step : Engine.step P s d = .next u es) (shown : Control.scrubContext u ≠ none) :
    ∃ answers, d = .resume pid1 answers := by
  refine Classical.byContradiction fun other => ?_
  have other' : ∀ a, d ≠ .resume pid1 a := fun a eq => other ⟨a, eq⟩
  obtain ⟨next, now, carries⟩ := Extra.KernelStop.wait4_blocked_kept_of_handlers
    Extra.KernelStop.Wait4Handler.native_handlers inv src step found blocked other'
  exact shown (scrub_none_of_carries now carries)

/-- An edge whose source shows PID 1 makes no PID-1 call. -/
theorem no_call_of_shown {y : Edge} {ctx : ThreadContext} (shown : Control.scrubContext y.before = some ctx)
    {c : Call} (call : y.call = some c) : c.tid ≠ pid1 := by
  intro pid
  obtain ⟨task, entry, found, carries, _⟩ := Pid1Entries.carried_of_call call pid
  exact not_carries_of_shown shown found carries

/-- A run edge makes no call. -/
theorem no_call_of_run {y : Edge} {i : StepInputs} (run : y.decision = .run i) {c : Call}
    (call : y.call = some c) : False := by
  rcases Contracts.Attempt.call_cases call with ⟨a, d, _⟩ | ⟨a, d⟩ <;> rw [run] at d <;> cases d

/-- A step from a state hiding PID 1's context to one showing it completes PID 1's saved call,
whose return point is the shown PC. -/
theorem hidden_install {h w} {e : Edge} {target : BitVec 64}
    (inv : Invariant installed h e.before w) (mi : MachineInv e.before)
    (step : Engine.step P e.before e.decision = .next e.after e.events)
    (hidden : Control.scrubContext e.before = none) (shown : parentAt e.after target) :
    ∃ task entry, e.before.external.task? pid1 = some task ∧ Coverage.Carries task.phase entry ∧
      entry.returnPoint.rip = target := by
  obtain ⟨ctx, shownCtx, rip⟩ := shown
  have idle : ¬ Control.selected e.before := fun selected => by
    have live := Control.activeContext selected.1 selected.2
    rw [hidden] at live
    cases live
  have unparked : ∀ task saved, e.before.external.task? pid1 = some task →
      task.phase ≠ .parked saved := by
    intro task saved found phase
    simp [Control.scrubContext, found, phase, bind, Option.bind, pure] at hidden
  have measured : ∀ {held : ThreadContext}, Coverage.Source e.before held →
      ∃ task entry, e.before.external.task? pid1 = some task ∧ Coverage.Carries task.phase entry ∧
        held.RIP = entry.returnPoint.rip := by
    rintro held (⟨selected, _⟩ | ⟨task, found, phase⟩ | ⟨task, entry, v, found, carries, rfl⟩)
    · exact (idle selected).elim
    · exact (unparked task held found phase).elim
    · exact ⟨task, entry, found, carries, rfl⟩
  have frame := peerContextFrame inv mi step (fun _ _ => idle)
  cases lookup : e.after.external.task? pid1 with
  | none => simp [Control.scrubContext, lookup] at shownCtx
  | some task =>
    cases phase : task.phase with
    | user =>
      by_cases current : e.after.external.current = some pid1
      · have user : (e.after.external.task? pid1).any (fun t => t.phase.isUser) = true := by
          simp [lookup, phase, Task.Phase.isUser]
        have live := Control.activeContext (s := e.after) current user
        obtain rfl : ThreadContext.capture e.after = ctx := Option.some.inj (live.symm.trans shownCtx)
        obtain ⟨held, source, rip', _⟩ := frame.live ⟨current, user⟩
        obtain ⟨t, en, found, carries, r⟩ := measured source
        exact ⟨t, en, found, carries, r.symm.trans (rip'.symm.trans rip)⟩
      · simp [Control.scrubContext, lookup, phase, current, guard, bind, Option.bind] at shownCtx
    | parked saved =>
      have eq : saved = ctx := by
        simpa [Control.scrubContext, lookup, phase, bind, Option.bind, pure] using shownCtx
      subst eq
      obtain ⟨prev, was, kept | ⟨selected, _⟩⟩ := frame.task task lookup
      · rw [phase] at kept
        rcases kept with same | ⟨entry, v, carries, rfl⟩
        · exact (unparked prev _ was same).elim
        · exact ⟨prev, entry, was, carries, rip⟩
      · exact (idle selected).elim
    | syscall _ | blocked _ _ | interrupted _ _ | starting _ _ | trapped _ | exiting _ | exec =>
      simp [Control.scrubContext, lookup, phase, bind, Option.bind] at shownCtx

/-- A PID-1 call that records a value shows PID 1 at the return point of its saved entry. -/
theorem completion_shown {h w w'} {y : Edge}
    (inv : Invariant installed h y.before w) (src : SourceFacts h y.before)
    (invA : Invariant installed (h ++ [y]) y.after w') (srcA : SourceFacts (h ++ [y]) y.after)
    (step : Engine.step P y.before y.decision = .next y.after y.events)
    {c : Call} (call : y.call = some c) (pid : c.tid = pid1) {n : Int} (res : c.result = some n) :
    ∃ ctx task entry, Control.scrubContext y.after = some ctx ∧
      y.before.external.task? pid1 = some task ∧ Coverage.Carries task.phase entry ∧
      ctx.RIP = entry.returnPoint.rip := by
  obtain ⟨task, entry, found, carries, _⟩ := Pid1Entries.carried_of_call call pid
  have value := Pid1Entries.call_value call
  rw [res, pid] at value
  have shown : ∃ ctx, Control.scrubContext y.after = some ctx := by
    unfold Contracts.Attempt.callValue at value
    cases lookup : y.after.external.task? pid1 with
    | none => simp [lookup] at value
    | some t =>
      cases phase : t.phase with
      | user =>
        have cur := (taskPhases invA srcA).user pid1 t lookup phase
        have user : (y.after.external.task? pid1).any (fun t => t.phase.isUser) = true := by
          simp [lookup, phase, Task.Phase.isUser]
        exact ⟨_, Control.activeContext cur user⟩
      | parked saved =>
        exact ⟨saved, by simp [Control.scrubContext, lookup, phase, bind, Option.bind, pure]⟩
      | syscall _ | blocked _ _ | interrupted _ _ | starting _ _ | trapped _ | exiting _ | exec =>
        simp [lookup, phase] at value
  obtain ⟨ctx, shownCtx⟩ := shown
  obtain ⟨task', entry', found', carries', ret⟩ :=
    hidden_install inv src.machine step (scrub_none_of_carries found carries) ⟨ctx, shownCtx, rfl⟩
  cases Option.some.inj (found.symm.trans found')
  cases carries_inj carries carries'
  exact ⟨ctx, task, entry, shownCtx, found, carries, ret.symm⟩

/-- An edge that ends PID 1's saved call and shows PID 1 is a PID-1 call. -/
theorem arrival_call {h w} {y : Edge}
    (inv : Invariant installed h y.before w) (src : SourceFacts h y.before)
    (step : Engine.step P y.before y.decision = .next y.after y.events)
    {task : Task} {entry : SyscallEntry} (found : y.before.external.task? pid1 = some task)
    (carries : Coverage.Carries task.phase entry) {ctx : ThreadContext}
    (shown : Control.scrubContext y.after = some ctx) :
    ∃ c, y.call = some c ∧ c.tid = pid1 := by
  obtain ⟨b, d, a, es⟩ := y
  dsimp only at found step shown inv src ⊢
  rcases carries with p | ⟨wait, bl⟩ | ⟨code, ir⟩
  · have cur := (taskPhases inv src).pending pid1 task entry found p
    obtain ⟨call, pending, _, _⟩ := LinuxUserProofs.pendingSyscall?_of cur found p
    by_cases isReply : ∃ answers, d = .reply answers
    · obtain ⟨answers, rfl⟩ := isReply
      have cur' : b.external.current = some pid1 := cur
      have pend' : b.external.pendingSyscall? pid1 = some call := pending
      simp [Edge.call, cur', pend']
    · obtain ⟨_, found', _⟩ :=
        pending_nonreply_frame cur found p (fun a eq => isReply ⟨a, eq⟩) step
      rw [scrub_none_of_carries found' (.inl p)] at shown
      cases shown
  · obtain ⟨answers, rfl⟩ := blocked_resume inv src found bl step (by rw [shown]; simp)
    simp [Edge.call, found, bl]
  · exact (src.machine.pid1Ctx.not_interrupted found ir).elim

/-- After an edge that shows PID 1's context `ctx`, the other tasks keep it until PID 1's next own
instruction, which starts from it; with no such instruction, the endpoint shows it. -/
theorem next_own {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s) :
    ∀ (post : List Edge) {pre : List Edge} {e : Edge} {ctx : ThreadContext}, h = pre ++ e :: post →
      Control.scrubContext e.after = some ctx →
      Control.scrubContext s = some ctx ∨
      ∃ mid z rest, post = mid ++ z :: rest ∧ (∀ x ∈ mid, parentInstruction x = none) ∧
        Control.selected z.before ∧ (∃ i, z.decision = .run i) ∧ ThreadContext.capture z.before = ctx
  | [], pre, e, ctx, split, shown => by
    have reach : Reached installed (pre ++ e :: []) s := split ▸ inv.reached
    rcases (after_edge reach).2 with ⟨_, rfl⟩ | ⟨x, post, eq, _⟩
    · exact .inl shown
    · cases eq
  | x :: post, pre, e, ctx, split, shown => by
    have reach : Reached installed (pre ++ e :: x :: post) s := split ▸ inv.reached
    obtain ⟨_, after⟩ := after_edge reach
    have xb : x.before = e.after := by
      rcases after with ⟨eq, _⟩ | ⟨x', post', eq, xb⟩
      · cases eq
      · cases eq; exact xb
    have split' : h = (pre ++ [e]) ++ x :: post := by simp [split]
    have reach' : Reached installed ((pre ++ [e]) ++ x :: post) s := split' ▸ inv.reached
    have stepX := (after_edge reach').1
    obtain ⟨cx, invX⟩ := invSplit inv split'
    have shownX : Control.scrubContext x.before = some ctx := by rw [xb]; exact shown
    cases own : parentInstruction x with
    | none =>
      have keep := Census.idle_keeps_scrub Receive.pid1VisibleKept_closed invX
        (src_prefix src split').machine stepX own shownX
      rcases next_own inv src post split' keep with left | ⟨mid, z, rest, eq, idle, sel, run, cap⟩
      · exact .inl left
      · refine .inr ⟨x :: mid, z, rest, by simp [eq], ?_, sel, run, cap⟩
        intro y mem
        rcases List.mem_cons.mp mem with rfl | m
        · exact own
        · exact idle y m
    | some q =>
      obtain ⟨i, dec, selX, _⟩ := parentInstruction_source own
      refine .inr ⟨[], x, post, rfl, by simp, selX, ⟨i, dec⟩, ?_⟩
      exact Option.some.inj ((Control.activeContext selX.1 selX.2).symm.trans shownX)

/-! ## PID 1's steps in the loop (a copy of `ReleaseSteps.lean`) -/

section Steps
open X86 X86.Helpers X86.UserProcess X86Proofs.Lift

/-- `test rax,rax` at `0x400f61`. -/
theorem test_400f61 {h s w} (inv : Invariant installed h s w) (active : Control.selected s)
    (pc : s.RIP = 0x400f61) (test : StepInputs) :
    ∃ u, Engine.step P s (.run test) = .next u [] ∧ u.RIP = 0x400f64 ∧ u.external = s.external ∧
      (StatusFlags.ofRFLAGS u.RFLAGS).SF = (s.regValue .rax).msb := by
  let machine := inv.endpoint.refined.machine
  obtain ⟨task,exec,_⟩ := machine.user active
  have code : ∀ x ∈ codeRange 0x400f61 [0x48,0x85,0xc0], x ∈ Img.code := by
    apply codeRange_sub_section (sections := Img.sections) (s := Img.textSection) (by simp [Img.sections]) 0xf61 3 <;> decide +kernel
  have fetch := machine.fetch active code
  have atPc : CodeIn (codeRange s.RIP [0x48,0x85,0xc0]) s := pc ▸ fetch
  obtain ⟨bytes,low⟩ := codeAt_of_codeIn atPc (by decide) (by decide)
  have ready := (machine.gateAt active (by rw [pc]; decide) (by rw [pc]; decide)).ready (by rw [pc]; decide) test
  obtain ⟨u,tr,next,holds,frame⟩ := engineStep_of_stepExact s pid1 task test exec ready
    (StepEffectAt.of_model (test_r64_r64_effect_step 0x400f61 0x48 0xc0 (by decide) (by decide)) test.tsc test.pageFaultPresent)
    (StepExactAt.of_model (test_r64_r64_effect_exact 0x400f61 0x48 0xc0 (by decide) (by decide)) test.tsc test.pageFaultPresent)
    fetch pc (refusal_of_codeAt s _ (by decide) bytes low)
  have sf := holds.flags.2.2.2.2.1
  change (StatusFlags.ofRFLAGS u.RFLAGS).SF = _ at sf
  let val := (Operand.reg 0 : Operand 64).read s
  change _ = (val &&& val).msb at sf
  simp only [BitVec.and_self] at sf
  exact ⟨u,tr,holds.rip,frame,sf⟩

private def jsBytes : List UInt8 := 0x0f :: jccOpcode32 8 :: immBytes 32 (0xfffffa3c : BitVec 32)

private theorem js_bytes : ∀ x ∈ codeRange (0x400f64 : BitVec 64) jsBytes, x ∈ Img.code := by
  apply codeRange_sub_section (sections := Img.sections) (s := Img.textSection) (by simp [Img.sections]) 0xf64 6
  all_goals decide +kernel

/-- `js 0x4009a6` at `0x400f64`. -/
theorem js_400f64 {h s w i u es} (inv : Invariant installed h s w) (active : Control.selected s)
    (pc : s.RIP = 0x400f64) (step : Engine.step P s (.run i) = .next u es) :
    u.external = s.external ∧
      u.RIP = (if (StatusFlags.ofRFLAGS s.RFLAGS).SF then 0x4009a6 else 0x400f6a) := by
  have ready := (inv.endpoint.refined.machine.gateAt active (by rw [pc]; decide) (by rw [pc]; decide)).ready
    (by rw [pc]; decide) i
  obtain ⟨task,exec,_⟩ := inv.endpoint.refined.machine.user active
  have fetch : CodeIn (codeRange (0x400f64 : BitVec 64) jsBytes) s :=
    inv.endpoint.refined.machine.fetch active js_bytes
  have atPc : CodeIn (codeRange s.RIP jsBytes) s := pc ▸ fetch
  obtain ⟨bytes,low⟩ := codeAt_of_codeIn atPc (by decide) (by decide)
  have free := refusal_of_codeAt s jsBytes (by decide) bytes low
  letI : X86.Machine.Bindings := LinuxUserProofs.Platform.Profile.bindings i.tsc
  letI : Translate_Linear_To_Physical.Semantics KernelData := ⟨LinuxUser.Machine.Platform.translate (pageFaultPresent := i.pageFaultPresent)⟩
  letI : Handle_Vectored_Event.Semantics KernelData := ⟨LinuxUser.Machine.Platform.deliver⟩
  letI := memoryModel i.tsc i.pageFaultPresent
  letI := dataModel i.tsc i.pageFaultPresent
  obtain ⟨u',run,_,holds,frame⟩ := engineStep_of_stepExact s pid1 task i exec ready
    (jcc_rel32_effect_step (σ := KernelData) 0x400f64 8 0xfffffa3c)
    (jcc_rel32_effect_exact (σ := KernelData) 0x400f64 8 0xfffffa3c) fetch
    ⟨pc,fun _ => by change _ < 2^47; decide⟩ free
  cases (Step.Result.next.inj (step.symm.trans run)).1
  refine ⟨frame, ?_⟩
  have dest := holds.rip
  change u.RIP = (if condHolds 8 _ then 0x4009a6 else 0x400f6a) at dest
  simpa only [condHolds_8] using dest

end Steps

/-! ## No own instruction shows PID 1 at the sleep wrapper's RET -/

/-- The flow of a measured instruction does not land on `t` (a copy of `Sub.Kept.avoids`). -/
def avoids (t : Nat) : Nat × Flow → Bool
  | (_, .next ts) => !ts.contains t
  | (_, .call a c) => a != t && c != t
  | _ => true

/-- No measured instruction other than the sleep SYSCALL lands on `0x40034b`. -/
theorem flows_avoid_40034b : successors.all (avoids 0x40034b) = true := by decide +kernel

theorem crypto_avoid_40034b : ReleasePC.cryptoCalls.all (fun r => r.2.2 != 0x40034b) = true := by
  decide +kernel

/-- No selected instruction shows PID 1 at a gate PC omitted by the ordinary and crypto
successor tables. -/
theorem own_not_at {target : BitVec 64}
    (lo : 0x400000 ≤ target.toNat) (hi : target.toNat < 0x407000)
    (flows : successors.all (avoids target.toNat) = true)
    (crypto : ReleasePC.cryptoCalls.all (fun r => r.2.2 != target.toNat) = true)
    {h s w i u es} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (active : Control.selected s) (step : Engine.step P s (.run i) = .next u es) :
    ¬ parentAt u target := by
  rintro ⟨ctx, shown, rip⟩
  have pts := parts_of_src src
  rcases inv.endpoint.refined.machine.control active with gate | live
  · have reached := Census.gate_reached_of_gateInstruction gate
    obtain ⟨kind, mem, specFn⟩ := All.stepSpec_of_reached reached
    have spec := specFn inv active rfl step
    cases kind with
    | sys =>
      obtain ⟨task, entry, found, phase, _⟩ := spec
      simp [Control.scrubContext, found, phase, bind, Option.bind] at shown
    | ord se np =>
      obtain ⟨row, holds, next⟩ := spec
      have selU : Control.selected u :=
        ⟨row.current.trans active.1, by rw [row.task]; exact active.2⟩
      have uR : u.RIP.toNat = target.toNat := by
        rw [Control.activeContext selU.1 selU.2] at shown
        cases Option.some.inj shown
        rw [show u.RIP = (ThreadContext.capture u).RIP from rfl, rip]
      have avoid := List.all_eq_true.mp flows
      cases se with
      | retPop =>
        obtain ⟨_, f, tail, cs, _, urip⟩ := ret_target inv pts active mem holds next
        have frow := selected_top_frame_flow inv pts (past_of_src src) active reached cs
        have member : f ∈ callStack h := cs ▸ List.mem_cons_self
        obtain ⟨_, _, _, contEq⟩ := frame_fn inv member
        have a := avoid _ frow
        simp only [avoids, Bool.and_eq_true, bne_iff_ne, ne_eq] at a
        rw [urip, contEq] at uR
        exact a.2 uR
      | callPush n =>
        obtain ⟨t, shape, _, _⟩ := call_row mem
        have urip : u.RIP = t := by
          rcases shape with rfl | rfl
          · exact next.1
          · exact next.1
        have flow : flowOf s.RIP.toNat (.ord (.callPush n) np) = .call t.toNat (s.RIP.toNat + n) := by
          rcases shape with rfl | rfl <;> rfl
        have a := avoid _ (flow ▸ row_mem mem)
        simp only [avoids, Bool.and_eq_true, bne_iff_ne, ne_eq] at a
        rw [urip] at uR
        exact a.1 uR
      | retireConst v =>
        have ok : (s.RIP.toNat == 0x400083 && nextFn s.RIP.toNat np) = true := rowFn_of_mem mem
        simp only [Bool.and_eq_true] at ok
        obtain ⟨ts, flow, uIn⟩ := next_step (se := .retireConst v) pts.stack.toSS active next ok.2
        have a := avoid _ (flow ▸ row_mem mem)
        simp only [avoids, Bool.not_eq_true'] at a
        rw [uR] at uIn
        exact absurd uIn (by simpa using a)
      | keep | add _ | setConst _ | fromR12 =>
        obtain ⟨ts, flow, uIn⟩ := next_step pts.stack.toSS active next (rowFn_of_mem mem)
        have a := avoid _ (flow ▸ row_mem mem)
        simp only [avoids, Bool.not_eq_true'] at a
        rw [uR] at uIn
        exact absurd uIn (by simpa using a)
  · rcases live_gate_arrival live step ⟨ctx, shown, rip⟩ lo hi with
      ⟨quiet, _⟩ | ⟨_, _, _, _, _, call⟩
    · simp [parentInstruction, active.1, active.2] at quiet
    · have c := List.all_eq_true.mp crypto _ call.call
      exact (bne_iff_ne.mp c) rfl

/-- PID 1's own instruction never shows PID 1 at `0x40034b`. -/
theorem own_not_40034b {h s w i u es} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (active : Control.selected s) (step : Engine.step P s (.run i) = .next u es) :
    ¬ parentAt u 0x40034b :=
  own_not_at (target := 0x40034b) (by decide) (by decide) flows_avoid_40034b crypto_avoid_40034b
    inv src active step

/-! ## The zero-result release sleep (a copy of `ReleaseZero.lean`) -/

/-- The sleep wrapper's RET and `0x400f5b`–`0x400f76`. -/
def loopPC (pc : Nat) : Bool := pc == 0x40034b || (decide (0x400f5b ≤ pc) && decide (pc ≤ 0x400f76))

theorem rows_reached : Coverage.syscallRows.all (fun r => ReleasePC.reached r.1) = true := by
  decide +kernel

theorem rows_off_loop : Coverage.syscallRows.all (fun r => !loopPC r.1) = true := by decide +kernel

theorem reached_4009a6 : ReleasePC.reached 0x4009a6 = true := by decide +kernel

theorem sleep_row : Coverage.syscallRows.all (fun r => r.1 != 0x400349 || r.2 == 230) = true := by
  decide +kernel

/-- The edges of a row's stay clause, on loop PCs only, make no PID-1 call, and PID 1's own steps
there are at loop PCs. -/
theorem stay_facts {r : Row}
    (hr : ∀ p ∈ r.live ++ r.anchors, ∀ pc, p.lo ≤ pc → pc ≤ p.hi → loopPC pc = true)
    {hist : List Edge} {s} (src : SourceFacts hist s)
    {h0 : List Edge} {e0 : Edge} {rest : List Edge} (split : hist = h0 ++ e0 :: rest)
    (stay : ∀ pre x post, rest = pre ++ x :: post → ∀ ctx', Here x.before ctx' →
      ReleasePC.reached ctx'.RIP.toNat = true → ∃ p ∈ r.live ++ r.anchors, onSpan (h0 ++ e0 :: pre) ctx' p) :
    ∀ x ∈ rest, (∀ c, x.call = some c → c.tid ≠ pid1) ∧
      (Control.selected x.before → ReleasePC.reached x.before.RIP.toNat = true →
        loopPC x.before.RIP.toNat = true) := by
  intro x mem
  obtain ⟨a, b, eq⟩ := List.append_of_mem mem
  have loop : ∀ ctx', Here x.before ctx' → ReleasePC.reached ctx'.RIP.toNat = true →
      loopPC ctx'.RIP.toNat = true := by
    intro ctx' here reached
    obtain ⟨p, pm, lo, hi, _⟩ := stay a x b eq ctx' here reached
    exact hr p pm _ lo hi
  refine ⟨fun c call pid => ?_, fun sel reached => loop _ (here_capture sel) reached⟩
  have splitX : hist = (h0 ++ e0 :: a) ++ x :: b := by simp [split, eq]
  obtain ⟨task, entry, pc, found, carries, ret, row, here, rip⟩ :=
    call_site_of_machine (src_prefix src splitX).machine call pid
  have reached := List.all_eq_true.mp rows_reached _ row
  dsimp only at reached
  have onLoop := loop _ here (by rw [rip]; exact reached)
  rw [rip] at onLoop
  have off := List.all_eq_true.mp rows_off_loop _ row
  simp only [onLoop, Bool.not_true, Bool.false_eq_true] at off

private theorem testRow_loop : ∀ p ∈ testRow.live ++ testRow.anchors, ∀ pc, p.lo ≤ pc → pc ≤ p.hi →
    loopPC pc = true := by
  intro p mem pc lo hi
  simp only [testRow, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl <;> simp_all [loopPC] <;> omega

private theorem retRow_loop : ∀ p ∈ retRow.live ++ retRow.anchors, ∀ pc, p.lo ≤ pc → pc ≤ p.hi →
    loopPC pc = true := by
  intro p mem pc lo hi
  simp only [retRow, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl <;> simp_all [loopPC] <;> omega

/-- The zero-result completion of the release sleep, the last PID-1 call before `0x400f76`. -/
theorem release_zero {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (sel : Control.selected s) (pc : s.RIP = 0x400f76) :
    ∃ pre e post c, h = pre ++ e :: post ∧ e.call = some c ∧ c.tid = pid1 ∧ c.nr = 230 ∧
      c.result = some 0 ∧ Control.scrubContext e.before = none ∧
      (∀ x ∈ post, ∀ c', x.call = some c' → c'.tid ≠ pid1) ∧
      (∀ x ∈ post, Control.selected x.before → ReleasePC.reached x.before.RIP.toNat = true →
        loopPC x.before.RIP.toNat = true) := by
  -- the last TEST
  have holdsT := Row.holds_regs_src testRow testRow_closed (by simp [testRow]) rfl (by simp [testRow])
    inv src
  have onT : ∃ p ∈ testRow.live, onSpan h (ThreadContext.capture s) p :=
    ⟨⟨0x400f6a, 0x400f76, []⟩, by simp [testRow],
      by show 0x400f6a ≤ s.RIP.toNat; rw [pc]; decide,
      by show s.RIP.toNat ≤ 0x400f76; rw [pc]; decide, List.nil_prefix⟩
  obtain ⟨h0, t0, w0, rest, i0, hEq, inv0, dec0, sel0, anch0, _, _, stay0, _⟩ :=
    holdsT _ (here_capture sel) onT
  have src0 : SourceFacts h0 t0.before := src_prefix src hEq
  have ip0 : t0.before.RIP = 0x400f61 := by
    rcases anch0 with ⟨_, p, pm, pon⟩ | ⟨p, pm, _⟩
    · simp only [testRow, List.mem_singleton] at pm
      subst pm
      exact BitVec.eq_of_toNat_eq (rip_of_on pon).1
    · simp [testRow] at pm
  have reach0 : Reached installed (h0 ++ t0 :: rest) s := hEq ▸ inv.reached
  have step0 := (after_edge reach0).1
  rw [dec0] at step0
  obtain ⟨u0, actual, ip1, ext1, sf1⟩ := test_400f61 inv0 sel0 ip0 i0
  obtain ⟨rfl, -⟩ := Step.Result.next.inj (step0.symm.trans actual)
  have selA : Control.selected t0.after := by unfold Control.selected; rw [ext1]; exact sel0
  -- the JS went on: RAX was not negative
  have msb0 : (t0.before.regValue .rax).msb = false := by
    cases hm : (t0.before.regValue .rax).msb with
    | false => rfl
    | true =>
      exfalso
      rcases next_own inv src rest hEq (Control.activeContext selA.1 selA.2) with
        left | ⟨mid, z, post', eqR, _, selZ, ⟨j, decZ⟩, capZ⟩
      · have same := Option.some.inj ((Control.activeContext sel.1 sel.2).symm.trans left)
        have r := congrArg ThreadContext.RIP same
        change s.RIP = t0.after.RIP at r
        rw [pc, ip1] at r
        exact absurd r (by decide)
      · have ipZ : z.before.RIP = 0x400f64 := by
          have r := congrArg ThreadContext.RIP capZ
          change z.before.RIP = t0.after.RIP at r
          rw [r, ip1]
        have flZ : z.before.RFLAGS = t0.after.RFLAGS := congrArg ThreadContext.RFLAGS capZ
        have splitZ : h = (h0 ++ t0 :: mid) ++ z :: post' := by simp [hEq, eqR]
        obtain ⟨_, invZ⟩ := invSplit inv splitZ
        have reachZ : Reached installed ((h0 ++ t0 :: mid) ++ z :: post') s := splitZ ▸ inv.reached
        obtain ⟨stepZ, afterZ⟩ := after_edge reachZ
        rw [decZ] at stepZ
        obtain ⟨extZ, destZ⟩ := js_400f64 invZ selZ ipZ stepZ
        rw [flZ, sf1, hm] at destZ
        simp only [ite_true] at destZ
        have selZA : Control.selected z.after := by unfold Control.selected; rw [extZ]; exact selZ
        rcases afterZ with ⟨_, rfl⟩ | ⟨x, post'', rfl, xb⟩
        · rw [destZ] at pc
          exact absurd pc (by decide)
        · have hx : Here x.before (ThreadContext.capture x.before) := here_capture (xb ▸ selZA)
          obtain ⟨p, mem, onp⟩ := stay0 (mid ++ [z]) x post'' (by simp [eqR]) _ hx
            (by show ReleasePC.reached x.before.RIP.toNat = true; rw [xb, destZ]; exact reached_4009a6)
          exact not_on_of_all (L := testRow.live ++ testRow.anchors) (pc := 0x4009a6) (by decide)
            (by show x.before.RIP.toNat = _; rw [xb, destZ]; rfl) ⟨p, mem, onp⟩
  -- the last RET of the sleep wrapper, which keeps RAX
  have holdsR := Row.holds_regs_src retRow retRow_closed (by simp [retRow]) rfl (by simp [retRow])
    inv0 src0
  have onR : ∃ p ∈ retRow.live, onSpan h0 (ThreadContext.capture t0.before) p :=
    ⟨⟨0x400f5b, 0x400f61, []⟩, by simp [retRow],
      by show 0x400f5b ≤ t0.before.RIP.toNat; rw [ip0]; decide,
      by show t0.before.RIP.toNat ≤ 0x400f61; rw [ip0]; decide, List.nil_prefix⟩
  obtain ⟨h1, r0, w1, rest1, i1, hEq1, inv1, dec1, sel1, anch1, regs1, _, stay1, _⟩ :=
    holdsR _ (here_capture sel0) onR
  have src1 : SourceFacts h1 r0.before := src_prefix src0 hEq1
  have rax1 : t0.before.regValue .rax = r0.after.regValue .rax := regs1 .rax (by simp [retRow])
  have ipR : r0.before.RIP = 0x40034b := by
    rcases anch1 with ⟨_, p, pm, pon⟩ | ⟨p, pm, _⟩
    · simp only [retRow, List.mem_singleton] at pm
      subst pm
      exact BitVec.eq_of_toNat_eq (rip_of_on pon).1
    · simp [retRow] at pm
  have reach1 : Reached installed (h1 ++ r0 :: rest1) t0.before := hEq1 ▸ inv0.reached
  have step1 := (after_edge reach1).1
  rw [dec1] at step1
  have kept : r0.after.regValue .rax = r0.before.regValue .rax :=
    own_regs retRow_regsOK inv1 sel1 (by rw [ipR]; rfl) step1 .rax (by simp [retRow])
  -- the last arrival at the RET is the sleep's completion
  have pos : parentAt r0.before 0x40034b := ⟨_, Control.activeContext sel1.1 sel1.2, ipR⟩
  obtain ⟨pre, e, idle, cursor, split2, invE, stepE, arrived, changed, quiet, _⟩ :=
    last_arrival inv1 (by decide) pos
  have srcE : SourceFacts pre e.before := src_prefix src1 split2
  have mi : MachineInv e.before := srcE.machine
  have hidden : Control.scrubContext e.before = none := by
    cases who : parentInstruction e with
    | some q =>
      obtain ⟨j, decE, selE, _⟩ := parentInstruction_source who
      rw [decE] at stepE
      exact (own_not_40034b invE srcE selE stepE arrived).elim
    | none =>
      cases hid : Control.scrubContext e.before with
      | none => rfl
      | some ctx =>
        have keep := Census.idle_keeps_scrub Receive.pid1VisibleKept_closed invE mi stepE who hid
        obtain ⟨c2, shown, rip⟩ := arrived
        rw [keep] at shown
        cases shown
        exact (changed ⟨who, _, hid, rip⟩).elim
  obtain ⟨task, entry, found, carries, ret⟩ := hidden_install invE mi stepE hidden arrived
  obtain ⟨ctxE, shownE, _⟩ := arrived
  obtain ⟨c, callE, pidE⟩ := arrival_call invE srcE stepE found carries shownE
  obtain ⟨task', entry', found', carries', nrE⟩ := Pid1Entries.carried_of_call callE pidE
  cases Option.some.inj (found.symm.trans found')
  cases carries_inj carries carries'
  obtain ⟨pc0, ret0, regs, _, _⟩ := Sub.Pid1Stack.measured_of_carries mi found carries
  have pcEq : pc0 = 0x400349 := by
    have two : pc0 + 2 = 0x40034b := ret0.symm.trans ret
    have := congrArg (fun x : BitVec 64 => x - 2) two
    simp only [BitVec.add_sub_cancel] at this
    exact this.trans (by decide)
  have row0 := List.all_eq_true.mp sleep_row _ regs.row
  rw [pcEq] at row0
  have nr230 : c.nr = 230 := by rw [nrE]; simpa using row0
  -- the result is RAX at the RET
  have peers : ∀ x ∈ idle, Control.scrubContext x.after = Control.scrubContext x.before := by
    intro x mem
    obtain ⟨none_, ⟨ctx, shown, _⟩, _⟩ := quiet x mem
    obtain ⟨left, right, part⟩ := List.append_of_mem mem
    have whole : h1 = (pre ++ e :: left) ++ x :: right := by simp [split2, part]
    obtain ⟨_, invX⟩ := invSplit inv1 whole
    have ran := Cleanup.reached_member_step inv1.reached
      (show x ∈ h1 by rw [whole]; exact List.mem_append_right _ List.mem_cons_self)
    rw [Census.idle_keeps_scrub Receive.pid1VisibleKept_closed invX (src_prefix src1 whole).machine ran
      none_ shown, shown]
  have same := Cleanup.reached_observation_across Control.scrubContext (e := e)
    (show Reached installed ((pre ++ [e]) ++ idle) r0.before by
      rw [show (pre ++ [e]) ++ idle = h1 by simp [split2]]; exact inv1.reached) peers
  rw [shownE, Control.activeContext sel1.1 sel1.2] at same
  have ctxEq := Option.some.inj same
  have resE := Pid1Entries.result_of_visible callE pidE shownE
  rw [← ctxEq] at resE
  have value : (ThreadContext.capture r0.before).get .rax = t0.before.regValue .rax :=
    (rax1.trans kept).symm
  rw [value] at resE
  have nonneg : 0 ≤ (t0.before.regValue .rax).toInt := by
    rw [BitVec.toInt_eq_toNat_of_msb msb0]; omega
  have zero : c.result = some 0 := by
    rcases pid1_sleep_result mi (parts_of_src srcE).stop stepE callE pidE nr230 resE with z | neg
    · rw [resE, z]
    · omega
  -- after the completion
  have tFacts := stay_facts testRow_loop src hEq stay0
  have rFacts := stay_facts retRow_loop src0 hEq1 stay1
  refine ⟨pre, e, idle ++ r0 :: (rest1 ++ t0 :: rest), c, by simp [hEq, hEq1, split2], callE, pidE,
    nr230, zero, hidden, ?_, ?_⟩
  · intro x mem c' call'
    simp only [List.mem_append, List.mem_cons] at mem
    rcases mem with idleX | rfl | restX | rfl | restX
    · obtain ⟨_, ⟨ctx, shown, _⟩, _⟩ := quiet x idleX
      exact no_call_of_shown shown call'
    · exact (no_call_of_run dec1 call').elim
    · exact (rFacts x restX).1 c' call'
    · exact (no_call_of_run dec0 call').elim
    · exact (tFacts x restX).1 c' call'
  · intro x mem selX reached
    simp only [List.mem_append, List.mem_cons] at mem
    rcases mem with idleX | rfl | restX | rfl | restX
    · obtain ⟨_, ⟨ctx, shown, rip⟩, _⟩ := quiet x idleX
      rw [Control.activeContext selX.1 selX.2] at shown
      cases Option.some.inj shown
      change loopPC x.before.RIP.toNat = true
      rw [show x.before.RIP = 0x40034b from rip]
      rfl
    · rw [ipR]; rfl
    · exact (rFacts x restX).2 selX reached
    · rw [ip0]; rfl
    · exact (tFacts x restX).2 selX reached

end Sub.SealSite.ZeroSrc
end ProvableZdr.Gate.Proof
