import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.Guard.ChildArmFacts
import ProvableZdr.Gate.Proof.Sub.Kept.OfSrc
import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.Guard.PrevStep

/-! # PID 1 never takes the child arm, from source facts

`Sub.Kept.childArm_off` (`Sub/Kept/ChildArm.lean`) reads the engine's parts through `OfInv`
(`Invariant.sourceFacts`). The copies here take `SourceFacts` at the
current state and read every earlier state's parts from its archive (`src_prefix`,
`parts_of_src`, `past_of_src`), so `childArm_off_src` does not go through `OfInv`. The program facts and `hidden_install` come from
`Guard/ChildArmFacts.lean` (copies that do not import `OfInv`), so this module's closure stays
clear of `HistoryInduction`:

* `forkEntry_current_src`, `own_not_400216_src`, `fork_reply_before_src`, `fork_test_nonzero_src`,
  `fork_branch_flag_src`, `childArm_never_src`: the main proof's lemmas with `parts_of_inv` replaced by the
  source-fact archive and `Row.holds_regs` by `Row.holds_regs_src`.
* `childArm_off_src`: PID 1 with source facts is never selected in the child arm.
* `RunAfter.not_childArm`: no residue run ends at the child-arm loads `armTargets`: every step
  into them starts in the child arm (`armSrcs`, one kernel check), where PID 1 never is. -/

namespace ProvableZdr.Gate.Proof
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserProofs X86Proofs CallSetup Census Census.Prov

namespace QuietRest.Uncovered.Guard.ArmSrc
open Sub.Kept

local macro "visibleHistoryOfPrior" : term =>
  `(privconst% ProvableZdr.Gate.Proof.Sub.Kept.R14Steps ProvableZdr.Gate.Proof.Sub.Kept.R14.visible_history_of_prior)

/-- `Sub.Kept.forkEntry_current`, from source facts. -/
theorem forkEntry_current_src {h s w} (inv : Invariant installed h s w) (sf : SourceFacts h s)
    {entry : SyscallEntry} (saved : Contracts.Reply.SavedEntry s entry)
    (nr : Engine.syscallNumber entry.context = 57) :
    s.external.current = some pid1 := by
  have reach := inv.reached
  induction reach generalizing w with
  | boot ok loaded =>
    obtain ⟨t, found, user⟩ := (boot_pid1_process loaded).2
    obtain ⟨u, hit, phase⟩ := saved
    cases Option.some.inj (hit.symm.trans found)
    rw [user] at phase
    rcases phase with eq | ⟨_, eq⟩ <;> contradiction
  | @snoc hist src d dst es _ step ih =>
    let e : Edge := ⟨src, d, dst, es⟩
    obtain ⟨v, archived⟩ := inv.prefix hist.length e (by simp [e])
    have before : Invariant installed hist src v := by simpa using archived
    have sfB : SourceFacts hist src := src_prefix sf (pre := hist) (e := e) (tail := []) rfl
    have mi : MachineInv src := sfB.machine
    have nr57 : (Engine.syscallNumber entry.context).toNat = 57 := by rw [nr]; rfl
    by_cases prior : Contracts.Reply.SavedEntry src entry
    · have cur := ih before sfB prior
      obtain ⟨t, found, phase⟩ := prior
      have pend : t.phase = .syscall entry := by
        rcases phase with p | ⟨wait, b⟩
        · exact p
        · exact absurd nr57 (mi.pid1Ctx.blocked_number found b)
      by_cases isReply : ∃ answers, d = .reply answers
      · obtain ⟨answers, rfl⟩ := isReply
        obtain ⟨call, pending, _, same⟩ := pendingSyscall?_of cur found pend
        obtain ⟨_, _, _, user, _⟩ := fork_reply_returns_user before pending (same ▸ nr) step
        obtain ⟨u, hit, tag⟩ := saved
        rw [hit, Option.map_some] at user
        rw [Option.some.inj user] at tag
        rcases tag with eq | ⟨_, eq⟩ <;> contradiction
      · exact (pending_nonreply_frame cur found pend (fun a eq => isReply ⟨a, eq⟩) step).1
    · have interval : Contracts.Reply.EntryInterval (hist ++ [e]) entry hist e [] :=
        ⟨rfl, step, prior, saved, by simp⟩
      obtain ⟨pc, record, back⟩ := interval.issuedSaved before mi
      obtain ⟨i, decision, on, loc⟩ := parentInstruction_source record
      have miD : MachineInv dst := sf.machine
      obtain ⟨t, found, phase⟩ := saved
      have pend : t.phase = .syscall entry := by
        rcases phase with p | ⟨wait, b⟩
        · exact p
        · exact absurd nr57 (miD.pid1Ctx.blocked_number found b)
      obtain ⟨pc', ret', regs, _, _⟩ := miD.pid1Ctx.pending found pend
      have row := List.all_eq_true.mp fork_only_row _ regs.row
      simp only [nr57, bne_self_eq_false, Bool.false_or, beq_iff_eq] at row
      have same : pc = pc' := by
        have two : pc + 2 = pc' + 2 := back.symm.trans ret'
        have := congrArg (fun x : BitVec 64 => x - 2) two
        simpa only [BitVec.add_sub_cancel] using this
      have pcEq : src.RIP = 0x400214 := by
        rw [loc, same]
        exact BitVec.eq_of_toNat_eq row
      change d = .run i at decision
      subst decision
      obtain ⟨t0, _, actual⟩ := launch_syscall_entry before on (Or.inl pcEq) i
      obtain ⟨rfl, rfl⟩ := Step.Result.next.inj (step.symm.trans actual)
      simpa [Syscall.pending] using on.1

/-- `Sub.Kept.own_not_400216`, from source facts. -/
theorem own_not_400216_src {h s w i u es} (inv : Invariant installed h s w) (sf : SourceFacts h s)
    (active : Control.selected s) (step : Engine.step P s (.run i) = .next u es) :
    ¬ parentAt u 0x400216 := by
  rintro ⟨ctx, shown, rip⟩
  have parts := parts_of_src sf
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
      have uR : u.RIP.toNat = 0x400216 := by
        rw [Control.activeContext selU.1 selU.2] at shown
        cases Option.some.inj shown
        rw [show u.RIP = (ThreadContext.capture u).RIP from rfl, rip]
        rfl
      have avoid := List.all_eq_true.mp flows_avoid_400216
      cases se with
      | retPop =>
        obtain ⟨_, f, tail, cs, _, urip⟩ := ret_target inv parts active mem holds next
        have frow := selected_top_frame_flow inv parts (past_of_src sf) active reached cs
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
        obtain ⟨ts, flow, uIn⟩ := next_step (se := .retireConst v) parts.stack.toSS active next ok.2
        have a := avoid _ (flow ▸ row_mem mem)
        simp only [avoids, Bool.not_eq_true'] at a
        rw [uR] at uIn
        exact absurd uIn (by simpa using a)
      | keep | add _ | setConst _ | fromR12 =>
        obtain ⟨ts, flow, uIn⟩ := next_step parts.stack.toSS active next (rowFn_of_mem mem)
        have a := avoid _ (flow ▸ row_mem mem)
        simp only [avoids, Bool.not_eq_true'] at a
        rw [uR] at uIn
        exact absurd uIn (by simpa using a)
  · rcases live_gate_arrival live step ⟨ctx, shown, rip⟩ (by decide) (by decide) with
      ⟨quiet, _⟩ | ⟨_, _, _, _, _, call⟩
    · simp [parentInstruction, active.1, active.2] at quiet
    · have c := List.all_eq_true.mp crypto_avoid_400216 _ call.call
      simp at c

/-- `Sub.Kept.fork_reply_before`, from source facts. -/
theorem fork_reply_before_src {h s w} (inv : Invariant installed h s w) (sf : SourceFacts h s)
    (sel : Control.selected s) (pc : s.RIP = 0x400216) :
    ∃ pre p answers resumed es middle, h = (pre ++ [⟨p, .reply answers, resumed, es⟩]) ++ middle ∧
      (∃ call : KernelData.PendingSyscall p.external pid1, p.external.pendingSyscall? pid1 = some call ∧
        Engine.syscallNumber call.entry.context = 57) ∧
      ∀ e ∈ middle, Control.scrubContext e.after = Control.scrubContext e.before := by
  have pos : parentAt s 0x400216 := ⟨_, Control.activeContext sel.1 sel.2, pc⟩
  obtain ⟨pre, e, idle, cursor, split, src, step, arrived, changed, quiet, _⟩ :=
    last_arrival inv (by decide) pos
  have sfE : SourceFacts pre e.before := src_prefix sf split
  have mi : MachineInv e.before := sfE.machine
  have peers : ∀ x ∈ idle, Control.scrubContext x.after = Control.scrubContext x.before := by
    intro x mem
    obtain ⟨none_, ⟨ctx, shown, _⟩, _⟩ := quiet x mem
    obtain ⟨left, right, part⟩ := List.append_of_mem mem
    have whole : h = (pre ++ e :: left) ++ x :: right := by simp [split, part]
    obtain ⟨_, invX⟩ := inv_split inv whole
    have ran := Cleanup.reached_member_step inv.reached
      (show x ∈ h by rw [whole]; exact List.mem_append_right _ List.mem_cons_self)
    rw [Census.idle_keeps_scrub Receive.pid1VisibleKept_closed invX (src_prefix sf whole).machine ran
      none_ shown, shown]
  cases who : parentInstruction e with
  | some q =>
    obtain ⟨i, dec, selE, _⟩ := parentInstruction_source who
    rw [dec] at step
    exact (own_not_400216_src src sfE selE step arrived).elim
  | none =>
    cases hid : Control.scrubContext e.before with
    | some ctx =>
      have keep := Census.idle_keeps_scrub Receive.pid1VisibleKept_closed src mi step who hid
      obtain ⟨c2, shown, rip⟩ := arrived
      rw [keep] at shown
      cases shown
      exact (changed ⟨who, _, hid, rip⟩).elim
    | none =>
      obtain ⟨task, entry, found, carries, ret⟩ := hidden_install src mi step hid arrived
      obtain ⟨pc0, ret0, regs, _, _⟩ :=
        Coverage.MeasuredEntry.of_carries (mi.pid1Ctx.2 task found) carries
      have pcEq : pc0 = 0x400214 := by
        have two : pc0 + 2 = 0x400216 := ret0.symm.trans ret
        have := congrArg (fun x : BitVec 64 => x - 2) two
        simp only [BitVec.add_sub_cancel] at this
        exact this.trans (by decide)
      have row0 := List.all_eq_true.mp fork_row _ regs.row
      rw [pcEq] at row0
      have row : (Engine.syscallNumber entry.context).toNat = 57 := by simpa using row0
      have nr : Engine.syscallNumber entry.context = 57 := BitVec.eq_of_toNat_eq row
      have pend : task.phase = .syscall entry := by
        rcases carries with p | ⟨wait, b⟩ | ⟨code, i⟩
        · exact p
        · exact absurd row (mi.pid1Ctx.blocked_number found b)
        · exact (mi.pid1Ctx.not_interrupted found i).elim
      have cur := forkEntry_current_src src sfE ⟨task, found, .inl pend⟩ nr
      by_cases isReply : ∃ answers, e.decision = .reply answers
      · obtain ⟨answers, dec⟩ := isReply
        obtain ⟨call, pending, _, same⟩ := pendingSyscall?_of cur found pend
        refine ⟨pre, e.before, answers, e.after, e.events, idle, ?_, ⟨call, pending, same ▸ nr⟩, peers⟩
        rw [split]
        cases e
        simp only at dec
        subst dec
        simp
      · obtain ⟨_, found', _⟩ :=
          pending_nonreply_frame cur found pend (fun a eq => isReply ⟨a, eq⟩) step
        obtain ⟨c, shownC, _⟩ := arrived
        simp [Control.scrubContext, found', pend, bind, Option.bind] at shownC

/-- `Sub.Kept.fork_test_nonzero`, from source facts. -/
theorem fork_test_nonzero_src {h s w} (inv : Invariant installed h s w) (sf : SourceFacts h s)
    (sel : Control.selected s) (pc : s.RIP = 0x4037aa) : s.regValue .rax ≠ 0 := by
  have holds := Row.holds_regs_src forkRet forkRet_closed (by simp [forkRet]) rfl
    (by simp [forkRet]) inv sf
  have on : ∃ p ∈ forkRet.live, onSpan h (ThreadContext.capture s) p :=
    ⟨⟨0x4037aa, 0x4037aa, []⟩, by simp [forkRet],
      by show 0x4037aa ≤ s.RIP.toNat; rw [pc]; decide,
      by show s.RIP.toNat ≤ 0x4037aa; rw [pc]; decide, List.nil_prefix⟩
  obtain ⟨h0, e0, w0, rest, i, hEq, inv0, dec, sel0, anch, regs, _, _, _⟩ :=
    holds _ (here_capture sel) on
  have sf0 : SourceFacts h0 e0.before := src_prefix sf hEq
  have val : (ThreadContext.capture s).get .rax = e0.after.regValue .rax :=
    regs .rax (by simp [forkRet])
  have anch' : ReleasePC.reached e0.before.RIP.toNat = true ∧
      ∃ p ∈ forkRet.anchors, onSpan h0 (ThreadContext.capture e0.before) p := by
    rcases anch with a | ⟨p, pm, _⟩
    · exact a
    · simp [forkRet] at pm
  obtain ⟨reached0, p, pm, pon⟩ := anch'
  simp only [forkRet, List.mem_singleton] at pm
  subst pm
  obtain ⟨lo, hi, chain⟩ := pon
  have ip0 : e0.before.RIP = 0x400216 := by
    apply BitVec.eq_of_toNat_eq
    change _ ≤ (ThreadContext.capture e0.before).RIP.toNat at lo
    change (ThreadContext.capture e0.before).RIP.toNat ≤ _ at hi
    exact Nat.le_antisymm hi lo
  have reach : Reached installed (h0 ++ e0 :: rest) s := hEq ▸ inv.reached
  obtain ⟨step0, after⟩ := after_edge reach
  rw [dec] at step0
  obtain ⟨kind, mem, specFn⟩ := All.stepSpec_of_reached reached0
  have isR : isRetKind kind = true := by
    have k := List.all_eq_true.mp kind_400216 _ mem
    simp only [ip0, bne_self_eq_false, Bool.false_or] at k
    exact k
  obtain rfl := isRetKind_eq isR
  obtain ⟨row, holdsR, next⟩ := specFn inv0 sel0 rfl step0
  obtain ⟨_, f, tail, cs, _, urip⟩ := ret_target inv0 (parts_of_src sf0) sel0 mem holdsR next
  have site : f.edge.before.RIP.toNat = 0x4037a5 := by
    unfold callSites at chain
    rw [cs] at chain
    exact (List.cons_prefix_cons.mp chain).1.symm
  obtain ⟨_, _, _, _, _, len⟩ := callStack_origin (cs ▸ List.mem_cons_self : f ∈ callStack h0)
  rw [site, call_len_4037a5] at len
  have atTest : e0.after.RIP = 0x4037aa := by
    have siteEq : f.edge.before.RIP = 0x4037a5 := BitVec.eq_of_toNat_eq site
    rw [urip, CallFrame.continuation, siteEq, ← Option.some.inj len]
    rfl
  obtain ⟨pre, p, answers, resumed, es, middle, split0, ⟨call, pending, nr⟩, peers⟩ :=
    fork_reply_before_src inv0 sf0 sel0 ip0
  have e0eq : e0 = ⟨e0.before, .run i, e0.after, e0.events⟩ := by
    cases e0
    simp only at dec ⊢
    rw [dec]
  have inv' : ∃ w', Invariant installed
      (((pre ++ [⟨p, .reply answers, resumed, es⟩]) ++ middle) ++ [⟨e0.before, .run i, e0.after, e0.events⟩])
      e0.after w' := by
    rcases after with ⟨rfl, rfl⟩ | ⟨x, post, rfl, xb⟩
    · refine ⟨w, ?_⟩
      rw [← split0, ← e0eq, ← hEq]
      exact inv
    · obtain ⟨c, invx⟩ := inv_split inv (show h = (h0 ++ [e0]) ++ x :: post by simp [hEq])
      rw [xb, e0eq, split0] at invx
      exact ⟨c, invx⟩
  obtain ⟨_, inv'⟩ := inv'
  have nz := fork_ret_nonzero inv' pending nr peers sel0 ip0 atTest
  intro zero
  apply nz
  rw [← val]
  exact zero

/-- `Sub.Kept.fork_test_history`, on the source facts' own transfer classification
(`PriorTransfers`) instead of `Coverage.gateTransferCoverage_local`. -/
theorem fork_test_history_src {h s w} (inv : Invariant installed h s w) (sf : SourceFacts h s)
    (atZero : parentAt s 0x4037b3) :
    ∃ pre tail, h = pre ++ tail ∧ tail.filterMap parentInstruction = [0x4037aa, 0x4037ad] ∧
      ∀ e ∈ tail, ∃ pc, parentAt e.before pc := by
  let path : InstructionPath :=
    ⟨fun i => ([0x4037aa, 0x4037ad, 0x4037b3] : List (BitVec 64))[i]?.getD 0, 2⟩
  have away : ∀ j < path.steps, path.pc (j+1) ≠ 0x400000 := by
    intro j bound
    have test : ∀ k : Fin 2, path.pc (k.val+1) ≠ 0x400000 := by decide +kernel
    exact test ⟨j, bound⟩
  obtain ⟨pre, suffix, eq, pcs, vis⟩ := visibleHistoryOfPrior (p := path) sf.extra.transfers inv
    (by unfold ProtectedInterior; decide +kernel) (by decide +kernel) away atZero
  exact ⟨pre, suffix, eq, pcs.trans rfl, vis⟩

private theorem selected_zero_flag {s} (active : Control.selected s) :
    zeroFlag s = some (StatusFlags.ofRFLAGS s.RFLAGS).ZF := by
  unfold zeroFlag
  rw [Control.activeContext active.1 active.2]
  rfl

/-- `Sub.Kept.fork_branch_flag`, from source facts. -/
theorem fork_branch_flag_src {h s w} (inv : Invariant installed h s w) (sf : SourceFacts h s)
    (active : Control.selected s) (pc : s.RIP = 0x4037b3) :
    (StatusFlags.ofRFLAGS s.RFLAGS).ZF = false := by
  have pos : parentAt s 0x4037b3 := ⟨_, Control.activeContext active.1 active.2, pc⟩
  obtain ⟨pre, tail, hist, pcs, visible⟩ := fork_test_history_src inv sf pos
  obtain ⟨before, test, rest, split, _, record, onlySign⟩ := List.filterMap_eq_cons_iff.mp pcs
  have full : h = ((pre ++ before) ++ [test]) ++ rest := by simp [hist, split, List.append_assoc]
  have testMem : test ∈ h := by simp [full]
  have cutT : h = (pre ++ before) ++ test :: rest := by simp [full]
  obtain ⟨_, src⟩ := inv_split inv cutT
  obtain ⟨i, run, sel, ip⟩ := parentInstruction_source record
  have step := Cleanup.reached_member_step inv.reached testMem
  rw [run] at step
  obtain ⟨u, actual, _, ext, _, _, zf⟩ := Cleanup.fork_test_step src sel ip i
  have eq := (Step.Result.next.inj (step.symm.trans actual)).1
  subst u
  have selected : Control.selected test.after := by
    unfold Control.selected
    rw [ext]
    exact sel
  have zero : zeroFlag test.after = some false := by
    have nonzero := fork_test_nonzero_src src (src_prefix sf cutT) sel ip
    change (StatusFlags.ofRFLAGS test.after.RFLAGS).ZF = (test.before.regValue .rax == 0) at zf
    rw [selected_zero_flag selected, zf, beq_eq_false_iff_ne.mpr nonzero]
  have preserve (e) (mem : e ∈ rest) : zeroFlag e.after = zeroFlag e.before := by
    have member : e ∈ h := full ▸ List.mem_append_right _ mem
    have near : e ∈ tail := split ▸ List.mem_append_right _ (List.mem_cons_of_mem _ mem)
    obtain ⟨left, right, part⟩ := List.append_of_mem member
    obtain ⟨_, atEdge⟩ := inv_split inv part
    have ran := Cleanup.reached_member_step inv.reached member
    cases who : parentInstruction e with
    | none =>
      obtain ⟨_, ctx, found, _⟩ := visible e near
      have frame := Census.idle_keeps_scrub Receive.pid1VisibleKept_closed atEdge
        (src_prefix sf part).machine ran who found
      simp only [zeroFlag, frame, found]
    | some addr =>
      have inSign : addr ∈ rest.filterMap parentInstruction := List.mem_filterMap.mpr ⟨e, mem, who⟩
      have atSign : addr = 0x4037ad := List.mem_singleton.mp (onlySign ▸ inSign)
      obtain ⟨j, run, chosen, rip⟩ := parentInstruction_source who
      rw [run] at ran
      obtain ⟨kernel, flags⟩ := Cleanup.fork_sign_preserves atEdge chosen (rip.trans atSign) ran
      have after : Control.selected e.after := by
        unfold Control.selected
        rw [kernel]
        exact chosen
      rw [selected_zero_flag after, selected_zero_flag chosen, flags]
  have same := Cleanup.reached_observation_across zeroFlag (e := test) (full ▸ inv.reached) preserve
  exact Option.some.inj ((selected_zero_flag active).symm.trans (same.trans zero))

/-- `Sub.Kept.childArm_never`, from source facts. -/
theorem childArm_never_src {h s w ctx} (inv : Invariant installed h s w) (sf : SourceFacts h s)
    (here : Here s ctx) : ¬ ∃ p ∈ childArm.live, onSpan h ctx p := by
  intro on
  have holds := Row.holds_regs_src childArm childArm_closed (by simp [childArm]) rfl
    (by simp [childArm]) inv sf
  obtain ⟨h0, e0, w0, rest, i, hEq, inv0, dec, sel0, anch, _, _, stay, _⟩ := holds ctx here on
  have anch' : ∃ p ∈ childArm.anchors, onSpan h0 (ThreadContext.capture e0.before) p := by
    rcases anch with a | ⟨p, pm, _⟩
    · exact a.2
    · simp [childArm] at pm
  obtain ⟨p, pm, pon⟩ := anch'
  simp only [childArm, List.mem_singleton] at pm
  subst pm
  obtain ⟨lo, hi, _⟩ := pon
  have ip0 : e0.before.RIP = 0x4037b3 := by
    apply BitVec.eq_of_toNat_eq
    change _ ≤ (ThreadContext.capture e0.before).RIP.toNat at lo
    change (ThreadContext.capture e0.before).RIP.toNat ≤ _ at hi
    exact Nat.le_antisymm hi lo
  have zf := fork_branch_flag_src inv0 (src_prefix sf hEq) sel0 ip0
  have reach : Reached installed (h0 ++ e0 :: rest) s := hEq ▸ inv.reached
  have step0 := (after_edge reach).1
  rw [dec] at step0
  obtain ⟨ext, dest⟩ := Cleanup.fork_zero_run inv0 sel0 ip0 step0
  rw [zf] at dest
  simp only [Bool.false_eq_true, ite_false] at dest
  have selU : Control.selected e0.after := by
    unfold Control.selected
    rw [ext]
    exact sel0
  obtain ⟨g, p, pm, pon⟩ := after_anchor_on inv here on hEq stay selU (by rw [dest]; decide +kernel)
  exact not_on_of_all (L := childArm.live ++ childArm.anchors) (pc := 0x4037b9) (by decide)
    (by show e0.after.RIP.toNat = _; rw [dest]; rfl) ⟨p, pm, pon⟩

/-- PID 1 with source facts is never selected in the child arm. -/
theorem childArm_off_src {h s w} (inv : Invariant installed h s w) (sf : SourceFacts h s)
    (sel : Control.selected s) (pc : childArmPC s.RIP.toNat = true) : False := by
  apply childArm_never_src inv sf (here_capture sel)
  unfold childArmPC childArmRanges at pc
  simp only [List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true, Bool.and_eq_true,
    decide_eq_true_eq] at pc
  rcases pc with ⟨l, u⟩ | ⟨l, u⟩ | ⟨l, u⟩ | ⟨l, u⟩ | ⟨l, u⟩
  · exact ⟨⟨0x404444, 0x4046b6, []⟩, by simp [childArm], l, u, List.nil_prefix⟩
  · exact ⟨⟨0x405d3e, 0x405d46, []⟩, by simp [childArm], l, u, List.nil_prefix⟩
  · exact ⟨⟨0x405d8b, 0x405d98, []⟩, by simp [childArm], l, u, List.nil_prefix⟩
  · exact ⟨⟨0x405da9, 0x405dd6, []⟩, by simp [childArm], l, u, List.nil_prefix⟩
  · exact ⟨⟨0x405df0, 0x405df5, []⟩, by simp [childArm], l, u, List.nil_prefix⟩

end QuietRest.Uncovered.Guard.ArmSrc

namespace QuietRest.Uncovered.Guard

/-- The child-arm residue loads of `f_4011a0`. -/
def armTargets : List Nat := [0x40444b, 0x40445e, 0x4044c3, 0x4044e3, 0x4046a2, 0x405db1]

/-- Every measured step into `armTargets` starts at one of these PCs, all in the child arm. -/
def armSrcs : List Nat :=
  [0x404444, 0x404458, 0x40446f, 0x40447c, 0x404492, 0x40449f, 0x4044b5, 0x4044bb, 0x4044db,
    0x40469a, 0x4046b6, 0x405d41, 0x405d46, 0x405d8e, 0x405d93, 0x405d98, 0x405dac, 0x405dae]

set_option maxRecDepth 65536 in
private theorem arm_rows : All.allEntries.all (notInto armSrcs armTargets) = true := by
  decide +kernel

set_option maxRecDepth 65536 in
private theorem arm_conts : All.allEntries.all (contNotInto armTargets) = true := by
  decide +kernel

private theorem arm_srcs : armSrcs.all (fun pc => Sub.Kept.childArmPC pc) = true := by
  decide +kernel

/-- No residue run ends at a child-arm load. -/
theorem RunAfter.not_childArm {h s w i u} (r : RunAfter h s w i u)
    (intoT : u.RIP.toNat ∈ armTargets) : False :=
  ArmSrc.childArm_off_src r.inv r.src r.on
    (List.all_eq_true.mp arm_srcs _ (r.prev_of_into arm_rows arm_conts intoT))

end QuietRest.Uncovered.Guard
end ProvableZdr.Gate.Proof
