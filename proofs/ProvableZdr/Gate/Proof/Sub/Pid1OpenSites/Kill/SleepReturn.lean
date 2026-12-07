import ProvableZdr.Gate.Proof.Sub.Pid1OpenSites.Kill.SleepDefs
import ProvableZdr.Gate.Proof.Sub.Pid1OpenSites.Kill.Walk
import ProvableZdr.Gate.Proof.Sub.Pid1OpenSites.NoChild.PathB
import ProvableZdr.Gate.Proof.Sub.MTruncate.SlotWrap
import ProvableZdr.Gate.Proof.Sub.MTruncate.SlotRet
import ProvableZdr.Gate.Proof.Sub.MTruncate.SlotOwn
import ProvableZdr.Gate.Proof.Sub.Kept.RegRows.R400330

/-! # `SleepReturn`: back from the deadline sleep's continuation to its completion

At `0x40384e`, the continuation of the sleep CALL `0x403849`:

1. PID 1 arrived by a RET whose top frame is the sleep CALL (`NoChild.lastWrapperReturn`). The
   frame's callee is the `clock_nanosleep` wrapper, so the RET is the wrapper's `ret` `0x40034b`
   (`MTruncate.wrapperFrame`), which keeps `rax` (`R400330.reg40034b`). Later edges keep PID 1's
   context (`Kill.idle_back`).
2. PID 1 became visible at `0x40034b`, the continuation of the SYSCALL `0x400349`, on its last
   arrival there. No PID-1 instruction lands there: the SYSCALL does not fall through, nothing
   branches there, and no CALL returns there. So a passive edge completed a call PID 1 held
   (`Census.NonPid1Frame.visible`), the measured one at `0x400349`, numbered 230. By the kernel
   premise `Pid1SleepKept` that edge reports PID 1's call, and the call's result is the `rax` of
   the completed context.
3. No marker lies between the completion and the continuation, so the completion has the
   continuation's site, the launch (premise `site`, `CollectSite`).

Copied: the run-arrival cases are those of `NoChild.lastWrapperReturn`; the call record is that of
`MTruncate.pid1_record_entry` with the saved (not interrupted) phase. -/

namespace ProvableZdr.Gate.Proof.Sub.Pid1OpenSites.Launch
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs

/-- Kernel frame (an edge of another task keeps PID 1): an accepted edge that reports no call of
PID 1 keeps a `clock_nanosleep` PID 1 holds. In the model a blocked call is completed by another
task's step only for futex and KVM waits (`Syscalls/Futex.lean`, `Syscalls/Ioctl/Kvm.lean`); a
sleep ends at PID 1's own reply or resume. -/
def Pid1SleepKept : Prop := ∀ {h s w d u es task entry}, Invariant installed h s w → MachineInv s →
  Engine.step P s d = .next u es → s.external.task? pid1 = some task →
  Coverage.Carries task.phase entry → (Engine.syscallNumber entry.context).toNat = 230 →
  (∀ c, (Edge.mk s d u es).call = some c → c.tid ≠ pid1) →
  ∃ task', u.external.task? pid1 = some task' ∧ Coverage.Carries task'.phase entry

/-- `Pid1SleepKept` at a state with source facts. -/
def Pid1SleepKeptAt : Prop := ∀ {h s w d u es task entry}, Invariant installed h s w →
  SourceFacts h s → MachineInv s → Engine.step P s d = .next u es →
  s.external.task? pid1 = some task → Coverage.Carries task.phase entry →
  (Engine.syscallNumber entry.context).toNat = 230 →
  (∀ c, (Edge.mk s d u es).call = some c → c.tid ≠ pid1) →
  ∃ task', u.external.task? pid1 = some task' ∧ Coverage.Carries task'.phase entry

end ProvableZdr.Gate.Proof.Sub.Pid1OpenSites.Launch

namespace ProvableZdr.Gate.Proof.Sub.Pid1OpenSites.Kill
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs CallSetup Census Census.Prov
open X86 X86Proofs NoChild Sub.Kept

/-! ## Static facts -/

/-- The only CALL whose continuation is `0x40384e` is the 5-byte sleep CALL `0x403849`. -/
theorem sleep_call_of {p l : Nat} (size : gateCallLength p = some l) (sum : p + l = 0x40384e) :
    p = 0x403849 ∧ l = 5 := by
  have table := measured_call_in_table size
  have checked : measuredCallPCs.all (fun q => match gateCallLength q with
      | some m => q + m != 0x40384e || (q == 0x403849 && m == 5)
      | none => true) = true := by decide +kernel
  have row := List.all_eq_true.mp checked p table
  rw [size] at row
  simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, Bool.and_eq_true, beq_iff_eq] at row
  rcases row with bad | good
  · exact absurd sum bad
  · exact good

/-- No CALL returns to `0x40034b`. -/
theorem no_call_ends_at {p l : Nat} (size : gateCallLength p = some l) (sum : p + l = 0x40034b) :
    False := by
  have table := measured_call_in_table size
  have checked : measuredCallPCs.all (fun q => match gateCallLength q with
      | some m => q + m != 0x40034b
      | none => true) = true := by decide +kernel
  have row := List.all_eq_true.mp checked p table
  rw [size] at row
  simp only [bne_iff_ne, ne_eq] at row
  exact row sum

/-- The measured row at the sleep SYSCALL is numbered 230. -/
theorem sleep_row {n : Nat} (row : (0x400349, n) ∈ Coverage.syscallRows) : n = 230 := by
  have checked : Coverage.syscallRows.all (fun p => p.1 != 0x400349 || p.2 == 230) = true := by
    decide +kernel
  have ok := List.all_eq_true.mp checked _ row
  simpa using ok

/-! ## Visibility helpers -/

/-- A saved call's entry is fixed by the phase. -/
theorem carries_unique {phase : Task.Phase} {a b : SyscallEntry} (ca : Coverage.Carries phase a)
    (cb : Coverage.Carries phase b) : a = b := by
  rcases ca with rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rcases cb with e | ⟨_, e⟩ | ⟨_, e⟩ <;>
    first | (cases e; rfl) | simp_all

/-- The recorded value of PID 1's call is the `rax` of its visible context. -/
theorem callValue_of_shown {s : KernelState} {ctx : Machine.ThreadContext}
    (shown : Control.scrubContext s = some ctx) :
    Contracts.Attempt.callValue s pid1 = some (ctx.get .rax) := by
  unfold Control.scrubContext at shown
  unfold Contracts.Attempt.callValue
  cases found : s.external.task? pid1 with
  | none => simp [found] at shown
  | some t =>
    cases phase : t.phase with
    | user =>
      by_cases cur : s.external.current = some pid1
      · simp [found, phase, cur, guard, bind, Option.bind, pure] at shown ⊢
        rw [← shown]
      · simp [found, phase, cur, guard, bind, Option.bind, failure] at shown
    | parked saved =>
      simp [found, phase, bind, Option.bind, pure] at shown ⊢
      rw [shown]
    | _ => simp [found, phase, bind, Option.bind] at shown

/-- No marker at a visible `0x40034b` or `0x40384e`. -/
theorem enterSite_none {s : KernelState} {ctx : Machine.ThreadContext}
    (shown : Control.scrubContext s = some ctx)
    (pc : ctx.RIP = 0x40034b ∨ ctx.RIP = 0x40384e) : enterSite s = none := by
  by_cases sel : Control.selected s
  · have cap := Option.some.inj ((Control.activeContext sel.1 sel.2).symm.trans shown)
    have rip : s.RIP = ctx.RIP := by rw [← cap]; rfl
    unfold enterSite
    have c1 : (s.external.current != some pid1 ||
        !(s.external.task? pid1).any (fun t => t.phase.isUser)) = false := by
      simp [sel.1, sel.2]
    rw [c1]
    rcases pc with p | p <;> rw [rip, p] <;> first | rfl | simp [ReleasePC.failHeaders]
  · unfold enterSite
    have c1 : (s.external.current != some pid1 ||
        !(s.external.task? pid1).any (fun t => t.phase.isUser)) = true := by
      unfold Control.selected at sel
      by_cases cur : s.external.current = some pid1
      · have user : ¬ (s.external.task? pid1).any (fun t => t.phase.isUser) = true :=
          fun u => sel ⟨cur, u⟩
        simp [cur] at user ⊢
        exact user
      · simp [cur]
    rw [c1]
    rfl

/-- No marker while PID 1 holds a call. -/
theorem enterSite_none_of_carries {s : KernelState} {task : Task} {entry : SyscallEntry}
    (found : s.external.task? pid1 = some task) (carries : Coverage.Carries task.phase entry) :
    enterSite s = none := by
  unfold enterSite
  have c1 : (s.external.current != some pid1 ||
      !(s.external.task? pid1).any (fun t => t.phase.isUser)) = true := by
    rcases carries with e | ⟨_, e⟩ | ⟨_, e⟩ <;> simp [found, e, Task.Phase.isUser]
  rw [c1]
  rfl

/-- Edges whose sources enter no site keep the site. -/
theorem siteAt_skip {pre tail : List Edge} {s t : KernelState}
    (quiet : ∀ x ∈ tail, enterSite x.before = none) (here : enterSite t = none)
    (src : enterSite s = none) : siteAt (pre ++ tail) t = siteAt pre s := by
  unfold siteAt
  rw [here, src, List.foldl_append]
  simp only [Option.getD_none]
  generalize pre.foldl (fun site e => (enterSite e.before).getD site) .boot = start
  induction tail generalizing start with
  | nil => rfl
  | cons x rest ih =>
    rw [List.foldl_cons, quiet x List.mem_cons_self, Option.getD_none]
    exact ih (fun y m => quiet y (List.mem_cons_of_mem _ m)) start

/-! ## The walk -/

set_option maxHeartbeats 1000000 in
/-- **SleepReturn** at a state with source facts, from the kernel premise `Pid1SleepKept` and the
launch site at the continuation, both asked at states with source facts. -/
theorem sleepReturn_at (kept : Launch.Pid1SleepKeptAt) (site : Launch.CollectSiteAt) :
    Launch.SleepReturnAt := by
  intro h s w inv src sel pc
  have hereS : parentAt s 0x40384e := ⟨_, Control.activeContext sel.1 sel.2, pc⟩
  obtain ⟨pre, r, idle, v, i, f, older, split, before, decision, on, ran, arrived, op, stack, sp,
    cont, quiet⟩ := lastWrapperReturn (target := 0x40384e) inv src (by decide +kernel) hereS
  change Engine.step P r.before (.run i) = .next r.after r.events at ran
  -- the frame is the sleep CALL's
  have memF : f ∈ callStack pre := by rw [stack]; exact List.mem_cons_self
  obtain ⟨_, _, _, _, _, size⟩ := callStack_origin memF
  have contN := MTruncate.cont_toNat size
  rw [cont] at contN
  obtain ⟨callPC, len⟩ := sleep_call_of size (by simpa using contN.symm)
  have srcR := srcBefore src split
  obtain ⟨inW, _⟩ := MTruncate.wrapperFrame (b := (0x400349, Wrappers.pre400349))
    (by decide) before srcR.prefixMachine (by rw [stack]; rfl)
    (by rw [size, len]) (by rw [callPC]; decide +kernel)
  have capR := Control.activeContext on.1 on.2
  have ripR : r.before.RIP = 0x40034b := by
    have w : MTruncate.inWrapper (0x400349, Wrappers.pre400349) r.before.RIP := (inW _ capR).1
    have notBody : ∀ n ∈ (0x400349 :: Wrappers.pre400349.map Census.Prov.Instruction.pc),
        Qemu.image.byte (0x23000 + (n - 0x400000)) ≠ 0xc3 := by decide +kernel
    rcases w with body | issue | ret
    · exact absurd op.2.2 (notBody _ (List.mem_cons_of_mem _ body))
    · exact absurd op.2.2 (notBody _ (by rw [issue]; exact List.mem_cons_self))
    · rw [ret]; rfl
  -- the RET keeps rax, and the edges after it keep PID 1's context
  have raxR : r.after.regValue .rax = r.before.regValue .rax :=
    RegRows.R400330.reg40034b before on (by rw [ripR]; rfl) ran .rax (by decide)
  obtain ⟨_, _, extR⟩ := gate_ret_step before.endpoint.refined.machine on op.1 op.2.1 op.2.2 ran
  have selA : Control.selected r.after := by
    unfold Control.selected; rw [extR]; exact on
  have inH : ∀ x ∈ idle, x ∈ h := fun x m => by rw [split]; simp [m]
  have shownA := idle_back (last_segment (e := r) (split ▸ inv.reached)).2
    (fun x m => invs_of inv x (inH x m)) (fun x m => src.prefixMachine x (inH x m)) quiet
    (Control.activeContext sel.1 sel.2)
  have capA : Machine.ThreadContext.capture r.after = Machine.ThreadContext.capture s :=
    Option.some.inj ((Control.activeContext selA.1 selA.2).symm.trans shownA)
  have raxS : s.regValue .rax = r.before.regValue .rax := by
    rw [← raxR]; exact (regValue_of_gpr (congrArg (·.GPR) capA) .rax).symm
  -- the last arrival at the SYSCALL continuation
  have hereR : parentAt r.before 0x40034b := ⟨_, capR, ripR⟩
  obtain ⟨pre0, e0, idle0, v0, split0, before0, step0, atE0, changed0, quiet0, _⟩ :=
    last_arrival before (by decide) hereR
  obtain ⟨⟨mi0, extra0⟩, _⟩ := srcR.past split0
  cases seen : parentInstruction e0 with
  | some pc0 =>
    exfalso
    obtain ⟨i0, decision0, on0, _⟩ := parentInstruction_source seen
    have ran0 := decision0 ▸ step0
    change Engine.step P e0.before (.run i0) = .next e0.after e0.events at ran0
    cases strict_run_census_at before0 on0 ran0 (extra0.stack.toSS.switch.bound on0) with
    | syscall t entry found phase _ =>
      obtain ⟨ctx, vis, _⟩ := atE0
      simp [Control.scrubContext, found, phase, bind, Option.bind] at vis
    | ordinary row cases_ =>
      have selE : Control.selected e0.after := ⟨row.current.trans on0.1, row.task ▸ on0.2⟩
      have dst := (parentAt_selected_eq selE atE0).symm
      rcases cases_ with live | static | ret
      · rcases live_gate_arrival live ran0 atE0 (by decide) (by decide) with silent | ⟨_, _, _, _, _, call⟩
        · have impossible := silent.1
          simp [parentInstruction, on0.1, on0.2] at impossible
        · have crypto : ∀ q ∈ ReleasePC.cryptoCalls, q.2.2 ≠ (0x40034b : BitVec 64).toNat := by
            decide +kernel
          exact crypto _ call.call rfl
      · rcases static with adj | ⟨low, high, br⟩ | repeated | indirect
        · have prev : previousStart (0x40034b : BitVec 64).toNat = some e0.before.RIP.toNat :=
            dst ▸ adj
          have known : previousStart (0x40034b : BitVec 64).toNat = some 0x400349 := by
            decide +kernel
          have at349 : e0.before.RIP.toNat = 0x400349 :=
            (Option.some.inj (prev.symm.trans known))
          have ripE : e0.before.RIP = 0x400349 := BitVec.eq_of_toNat_eq (by rw [at349]; rfl)
          exact MTruncate.runRow_not_syscall before0 on0 row (by rw [ripE]; decide +kernel) ran0
        · have origin := relative_source_listed low high (by decide) (by decide) (dst ▸ br)
          have empty : gateDirectSources (0x40034b : BitVec 64).toNat = [] := by decide +kernel
          rw [empty] at origin
          cases origin
        · exact absurd (dst ▸ repeated) (by decide +kernel)
        · exact absurd (dst ▸ indirect) (by decide +kernel)
      · obtain ⟨f0, older0, stack0, top0⟩ := (privconst% ProvableZdr.Gate.Census.StackAligned
          ProvableZdr.Gate.Proof.Census.retAligned_of_stackAndSwitch) extra0.stack.toSS before0 on0
          ret.1 ret.2.1 ret.2.2
        obtain ⟨rip0, _, _⟩ := gate_ret_step before0.endpoint.refined.machine on0 ret.1 ret.2.1
          ret.2.2 ran0
        have top := (extra0.liveFrames f0 (stack0 ▸ List.mem_cons_self)).stackTop_eq on0 top0
        have c0 : f0.continuation = 0x40034b := top.symm.trans (rip0.symm.trans dst)
        obtain ⟨_, _, _, _, _, size0⟩ := callStack_origin (stack0 ▸ List.mem_cons_self)
        have sum := MTruncate.cont_toNat size0
        rw [c0] at sum
        exact no_call_ends_at size0 (by simpa using sum.symm)
  | none =>
    have notOwn : ∀ i, e0.decision = .run i → ¬ Control.selected e0.before := fun i run sel0 => by
      simp [parentInstruction, run, sel0.1, sel0.2] at seen
    obtain ⟨frame, _⟩ := Census.nonPid1Frame_step Sub.Pid1Stack.handlers before0 mi0 step0 notOwn
    obtain ⟨ctx, shown0, rip0⟩ := atE0
    rcases frame.visible ctx shown0 with prev | ⟨old, entry, val, found, carries, complete⟩
    · exact (changed0 ⟨seen, ⟨ctx, prev, rip0⟩⟩).elim
    -- the held call is the measured sleep at 0x400349
    obtain ⟨pcE, ret', registers, _⟩ := Coverage.MeasuredEntry.of_carries (mi0.pid1Ctx.2 old found)
      carries
    have rp : entry.returnPoint.rip = 0x40034b := by
      rw [← rip0, complete, Census.syscallComplete_rip]
    have pcE' : pcE = 0x400349 := by
      have e2 := ret'.symm.trans rp
      have sub := congrArg (fun x : BitVec 64 => x - 2) e2
      change pcE + 2 - 2 = (0x40034b : BitVec 64) - 2 at sub
      rw [BitVec.add_sub_cancel] at sub
      exact sub.trans (by decide)
    have nr : (Engine.syscallNumber entry.context).toNat = 230 := by
      have row := registers.row
      rw [pcE'] at row
      exact sleep_row row
    -- the completing edge reports PID 1's call
    have reported : ∃ c, e0.call = some c ∧ c.tid = pid1 := by
      apply Classical.byContradiction
      intro none_
      have quietE : ∀ c, (Edge.mk e0.before e0.decision e0.after e0.events).call = some c →
          c.tid ≠ pid1 := fun c call who => none_ ⟨c, call, who⟩
      obtain ⟨task', found', carries'⟩ :=
        kept before0 (srcBefore srcR split0) mi0 step0 found carries nr quietE
      exact not_carries shown0 found' carries'
    obtain ⟨c, call, who⟩ := reported
    -- Copy (`MTruncate.pid1_record_entry`), keeping the saved phase
    have record : ∃ entry', Launch.Saved old.phase entry' ∧
        c.nr = (Engine.syscallNumber entry'.context).toNat ∧
        c.args = Engine.syscallArguments entry'.context ∧
        c.result = (Contracts.Attempt.callValue e0.after c.tid).map BitVec.toInt := by
      rcases Contracts.Attempt.call_cases call with ⟨a, d, _⟩ | ⟨a, d⟩
      · obtain ⟨ref, _, nr', args', res'⟩ := Contracts.Attempt.call_reply d call
        obtain ⟨found', phase', _⟩ := Contracts.Attempt.ref_task ref
        have found'' : e0.before.external.task? pid1 = some ref.task := by rw [← who]; exact found'
        cases Option.some.inj (found.symm.trans found'')
        exact ⟨ref.entry, .inl phase', nr', args', res'⟩
      · obtain ⟨_, task', entry', wait, found', blocked, nr', args', res'⟩ :=
          Contracts.Attempt.call_resume d call
        have found'' : e0.before.external.task? pid1 = some task' := by rw [← who]; exact found'
        cases Option.some.inj (found.symm.trans found'')
        exact ⟨entry', .inr ⟨wait, blocked⟩, nr', args', res'⟩
    obtain ⟨entry', saved, nrC, argsC, resC⟩ := record
    have sameE : entry' = entry := by
      refine carries_unique ?_ carries
      rcases saved with e | ⟨wt, e⟩
      · exact .inl e
      · exact .inr (.inl ⟨wt, e⟩)
    subst sameE
    -- the recorded value is the rax at the RET
    have inP : ∀ x ∈ idle0, x ∈ pre := fun x m => by rw [split0]; simp [m]
    have shownR := idle_back (last_segment (e := e0) (split0 ▸ before.reached)).2
      (fun x m => invs_of before x (inP x m)) (fun x m => srcR.prefixMachine x (inP x m)) quiet0 capR
    have ctxEq : ctx = Machine.ThreadContext.capture r.before :=
      Option.some.inj (shown0.symm.trans shownR)
    have resV : c.result = some (s.regValue .rax).toInt := by
      rw [resC, who, callValue_of_shown shown0, ctxEq, raxS]
      rfl
    have callEq : e0.call = some ⟨pid1, 230, Engine.syscallArguments entry'.context,
        some (s.regValue .rax).toInt⟩ := by
      rw [call]
      obtain ⟨ct, cn, ca, cr⟩ := c
      simp only at who nrC argsC resV
      subst who; subst argsC; subst resV
      rw [nrC, nr]
    -- the site
    have siteE : siteAt pre0 e0.before = .launch := by
      have full : h = pre0 ++ (e0 :: idle0 ++ r :: idle) := by rw [split, split0]; simp
      rw [← site inv src sel pc, full]
      symm
      refine siteAt_skip ?_ (enterSite_none (Control.activeContext sel.1 sel.2) (.inr pc))
        (enterSite_none_of_carries found carries)
      intro x m
      simp only [List.cons_append, List.mem_cons, List.mem_append] at m
      rcases m with rfl | m0 | rfl | m1
      · exact enterSite_none_of_carries found carries
      · obtain ⟨_, ⟨cx, sx, rx⟩, _⟩ := quiet0 x m0
        exact enterSite_none sx (.inl rx)
      · exact enterSite_none capR (.inl ripR)
      · obtain ⟨_, ⟨cx, sx, rx⟩, _⟩ := quiet x m1
        exact enterSite_none sx (.inr rx)
    refine ⟨pre0, e0, idle0 ++ r :: idle, v0, old, entry', by rw [split, split0]; simp, before0,
      ⟨siteE, found, saved, nr⟩, callEq, ?_⟩
    intro x m c' call' who'
    simp only [List.mem_append, List.mem_cons] at m
    rcases m with m0 | rfl | m1
    · exact no_pid1_call (quiet0 x m0).2.1 c' call' who'
    · rw [run_call decision] at call'; cases call'
    · exact no_pid1_call (quiet x m1).2.1 c' call' who'

/-- **SleepReturn** from source facts, the kernel premise `Pid1SleepKept` and the launch site at
the continuation. -/
theorem sleepReturn_of (facts : ∀ {h s w}, Invariant installed h s w → SourceFacts h s)
    (kept : Launch.Pid1SleepKept)
    (site : ∀ {h s w}, Invariant installed h s w → Control.selected s → s.RIP = 0x40384e →
      siteAt h s = .launch) :
    Launch.SleepReturn := fun inv sel pc =>
  sleepReturn_at (fun inv _ => kept inv) (fun inv _ => site inv) inv (facts inv) sel pc

end ProvableZdr.Gate.Proof.Sub.Pid1OpenSites.Kill
