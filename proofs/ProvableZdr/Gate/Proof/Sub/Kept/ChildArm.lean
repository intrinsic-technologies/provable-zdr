import ProvableZdr.Gate.Proof.Sub.Kept.ChildArmCore
import ProvableZdr.Gate.Proof.Sub.Kept.ForkRows
import ProvableZdr.Gate.Proof.Sub.Kept.BodyLengthCore
import ProvableZdr.Gate.Proof.Sub.Kept.ChildArmDefs
import ProvableZdr.Gate.Proof.Sub.Kept.OfInv
import ProvableZdr.Gate.Proof.Sub.Kept.Closed
import ProvableZdr.Gate.Contracts.Cleanup.ForkHistory
import ProvableZdr.Gate.Contracts.CallSetup.RetStep
import ProvableZdr.Gate.Contracts.CallSetup.RetCensus
import ProvableZdr.Gate.Contracts.CallSetup.VisibleHistory
import ProvableZdr.Gate.Contracts.CallSetup.IncomingTransfers
import ProvableZdr.Gate.Contracts.CallSetup.BlockCrypto
import ProvableZdr.Gate.Contracts.CallSetup.PendingFrame
import ProvableZdr.Gate.Contracts.CallSetup.LastArrival
import ProvableZdr.Gate.Contracts.Reply.SavedEntryIssue
import ProvableZdr.Gate.Contracts.Launch.ForkUserFresh
import ProvableZdr.Gate.Contracts.Launch.SyscallEntry
import ProvableZdr.Gate.Contracts.Receive.Pid1VisibleKept
import ProvableZdr.Gate.Census.IdleScrub
import ProvableZdr.Gate.Proof.Machine.ParentFrame

/-! # PID 1 never takes the child arm of the fork

`childArm_off : ChildArmOff` (`ChildArmDefs.lean`): PID 1 is never selected at a PC of the child
arm. The chain:

* `forkEntry_current`: while PID 1's saved `fork` entry exists, PID 1 is current. Only its own
  SYSCALL at `0x400214` introduces the entry; a current task with a pending call moves only on a
  reply; the reply to a fork returns PID 1 to user mode.
* `fork_reply_before`: PID 1 selected at the fork wrapper's RET `0x400216`. Its last arrival there
  is the reply to its pending fork: no measured flow lands at `0x400216` except the SYSCALL's
  (`own_not_400216`), a peer keeps a visible context (`Census.idle_keeps_scrub`), and a hidden
  context comes back only as the completion of PID 1's saved call (`hidden_install`), here the
  fork, pending (a blocked call is never `fork`), so a reply.
* `fork_test_nonzero`: at the TEST `0x4037aa` RAX is non-zero. Row `forkRet` (anchor: the RET
  under the CALL at `0x4037a5`, live: the TEST, keeps RAX) finds the RET; `fork_ret_nonzero`
  (a repaired copy of `Cleanup.reached_fork_test_nonzero`, whose file no longer builds) reads the
  fork result off the reply.
* `fork_branch_flag`: at the JE `0x4037b3` ZF is clear (TEST set it, JS kept it, other edges kept
  PID 1's visible context; `Cleanup.reached_fork_zero_flag` without its no-child premise).
* `childArm_never`: row `childArm` (anchor: the JE; live: the arm and the child-only wrappers it
  calls). PID 1's last anchor step would be the JE, which then went to `0x4037b9`, off the row. -/

namespace ProvableZdr.Gate.Proof
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserProofs X86Proofs CallSetup Census Census.Prov

namespace Sub.Kept

/-! ## The history-induction forms -/

/-- `fork_reply_before_src` with the source facts of `Invariant.sourceFacts`. -/
theorem fork_reply_before {h s w} (inv : Invariant installed h s w) (sel : Control.selected s)
    (pc : s.RIP = 0x400216) :
    ∃ pre p answers resumed es middle, h = (pre ++ [⟨p, .reply answers, resumed, es⟩]) ++ middle ∧
      (∃ call : KernelData.PendingSyscall p.external pid1, p.external.pendingSyscall? pid1 = some call ∧
        Engine.syscallNumber call.entry.context = 57) ∧
      ∀ e ∈ middle, Control.scrubContext e.after = Control.scrubContext e.before :=
  fork_reply_before_src inv inv.sourceFacts sel pc

/-! ## RAX at PID 1's fork TEST -/

/-- `Cleanup.reached_fork_test_nonzero` (`Contracts/Cleanup/ForkArrival.lean`, which no longer
builds on the main proof), with its selection step repaired. -/
theorem fork_ret_nonzero {h p resumed middle ret s w answers es i retEvents}
    (inv : Invariant installed (((h ++ [⟨p,.reply answers,resumed,es⟩]) ++ middle) ++ [⟨ret,.run i,s,retEvents⟩]) s w)
    {call : KernelData.PendingSyscall p.external pid1} (pending : p.external.pendingSyscall? pid1 = some call)
    (nr : Engine.syscallNumber call.entry.context = 57)
    (peers : ∀ e ∈ middle, Control.scrubContext e.after = Control.scrubContext e.before)
    (active : Control.selected ret) (atRet : ret.RIP = 0x400216) (atTest : s.RIP = 0x4037aa) :
    s.regValue .rax ≠ 0 := by
  let past := (h ++ [Edge.mk p (.reply answers) resumed es]) ++ middle
  let back := Edge.mk ret (.run i) s retEvents
  have ix : (past ++ [back])[past.length]? = some back := by simp
  obtain ⟨_, prior⟩ := inv.prefix _ _ ix
  have m := prior.endpoint.refined.machine
  have lo : 0x400000 ≤ ret.RIP.toNat := by rw [atRet]; decide
  have hi : ret.RIP.toNat < 0x407000 := by rw [atRet]; decide
  have op : Qemu.image.byte (0x23000 + (ret.RIP.toNat-0x400000)) = 0xc3 := by
    rw [atRet]; decide +kernel
  have ran := Cleanup.reached_member_step inv.reached (List.mem_of_getElem? ix)
  obtain ⟨ip, _, _⟩ := CallSetup.gate_ret_step m active lo hi op ran
  have read := (CallSetup.reached_gate_ret_readable m active lo hi op i).1
  obtain ⟨_, _, n, _, value, range⟩ := Cleanup.reached_parent_fork_return_value inv pending nr peers
    active atRet read (ip.symm.trans atTest)
  intro eq
  rw [eq] at value
  change (0 : Int) = n at value
  omega

/-- PID 1's fork result, tested at `0x4037aa`, is non-zero. The `forkRet` row finds PID 1's last
step at the wrapper's RET under the CALL at `0x4037a5` (which keeps RAX); before it, the last
arrival at the RET is the reply to the pending fork. -/
theorem fork_test_nonzero {h s w} (inv : Invariant installed h s w) (sel : Control.selected s)
    (pc : s.RIP = 0x4037aa) : s.regValue .rax ≠ 0 := by
  have holds := Row.holds_regs forkRet forkRet_closed (by simp [forkRet]) rfl (by simp [forkRet]) inv
  have on : ∃ p ∈ forkRet.live, onSpan h (ThreadContext.capture s) p :=
    ⟨⟨0x4037aa, 0x4037aa, []⟩, by simp [forkRet],
      by show 0x4037aa ≤ s.RIP.toNat; rw [pc]; decide,
      by show s.RIP.toNat ≤ 0x4037aa; rw [pc]; decide, List.nil_prefix⟩
  obtain ⟨h0, e0, w0, rest, i, hEq, inv0, dec, sel0, anch, regs, _, _, _⟩ :=
    holds _ (here_capture sel) on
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
  obtain ⟨_, f, tail, cs, _, urip⟩ := ret_target inv0 (parts_of_inv inv0) sel0 mem holdsR next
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
    fork_reply_before inv0 sel0 ip0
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

/-! ## The zero flag at `je 0x404444` -/

/-- PID 1's zero flag, visible on the processor and while parked. -/
def zeroFlag (s : KernelState) : Option Bool :=
  (Control.scrubContext s).map fun c => (StatusFlags.ofRFLAGS c.RFLAGS).ZF

private theorem selected_zero_flag {s} (active : Control.selected s) :
    zeroFlag s = some (StatusFlags.ofRFLAGS s.RFLAGS).ZF := by
  unfold zeroFlag
  rw [Control.activeContext active.1 active.2]
  rfl

/-- `Cleanup.parent_fork_test_history`, on the invariant's own transfer coverage. -/
private theorem fork_test_history {h s w} (inv : Invariant installed h s w)
    (atZero : parentAt s 0x4037b3) :
    ∃ pre tail, h = pre ++ tail ∧ tail.filterMap parentInstruction = [0x4037aa, 0x4037ad] ∧
      ∀ e ∈ tail, ∃ pc, parentAt e.before pc := by
  let path : InstructionPath :=
    ⟨fun i => ([0x4037aa, 0x4037ad, 0x4037b3] : List (BitVec 64))[i]?.getD 0, 2⟩
  have cov : GateTransferCoverage := Coverage.gateTransferCoverage_local
  have safe : NoExceptionalIncoming path := NoExceptionalIncoming.of_transfers (p := path)
    (by unfold ProtectedInterior; decide +kernel) (by decide +kernel) cov
  have away : ∀ j < path.steps, path.pc (j+1) ≠ 0x400000 := by
    intro j bound
    have test : ∀ k : Fin 2, path.pc (k.val+1) ≠ 0x400000 := by decide +kernel
    exact test ⟨j, bound⟩
  exact safe.visible_history inv away (k := 2) (Nat.le_refl 2) atZero

/-- PID 1's zero flag at the JE `0x4037b3` is clear: TEST at `0x4037aa` set it from the non-zero
fork result, JS kept it, and the other edges since kept PID 1's visible context. -/
theorem fork_branch_flag {h s w} (inv : Invariant installed h s w) (active : Control.selected s)
    (pc : s.RIP = 0x4037b3) : (StatusFlags.ofRFLAGS s.RFLAGS).ZF = false := by
  have pos : parentAt s 0x4037b3 := ⟨_, Control.activeContext active.1 active.2, pc⟩
  obtain ⟨pre, tail, hist, pcs, visible⟩ := fork_test_history inv pos
  obtain ⟨before, test, rest, split, _, record, onlySign⟩ := List.filterMap_eq_cons_iff.mp pcs
  have full : h = ((pre ++ before) ++ [test]) ++ rest := by simp [hist, split, List.append_assoc]
  have testMem : test ∈ h := by simp [full]
  obtain ⟨_, src⟩ := inv_split inv (show h = (pre ++ before) ++ test :: rest by simp [full])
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
    have nonzero := fork_test_nonzero src sel ip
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
        (parts_of_inv atEdge).machine ran who found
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

/-! ## The child arm -/

/-- PID 1 is never on the child arm: its last anchor step would be the JE at `0x4037b3`, whose
zero flag is clear, so it went on to `0x4037b9`, off the row. -/
theorem childArm_never {h s w ctx} (inv : Invariant installed h s w) (here : Here s ctx) :
    ¬ ∃ p ∈ childArm.live, onSpan h ctx p := by
  intro on
  have holds := Row.holds_regs childArm childArm_closed (by simp [childArm]) rfl
    (by simp [childArm]) inv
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
  have zf := fork_branch_flag inv0 sel0 ip0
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

/-- `ChildArmOff`: PID 1 is never selected in the child arm. -/
theorem childArm_off : ChildArmOff := by
  intro h s w inv sel pc
  apply childArm_never inv (here_capture sel)
  unfold childArmPC childArmRanges at pc
  simp only [List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true, Bool.and_eq_true,
    decide_eq_true_eq] at pc
  rcases pc with ⟨l, u⟩ | ⟨l, u⟩ | ⟨l, u⟩ | ⟨l, u⟩ | ⟨l, u⟩
  · exact ⟨⟨0x404444, 0x4046b6, []⟩, by simp [childArm], l, u, List.nil_prefix⟩
  · exact ⟨⟨0x405d3e, 0x405d46, []⟩, by simp [childArm], l, u, List.nil_prefix⟩
  · exact ⟨⟨0x405d8b, 0x405d98, []⟩, by simp [childArm], l, u, List.nil_prefix⟩
  · exact ⟨⟨0x405da9, 0x405dd6, []⟩, by simp [childArm], l, u, List.nil_prefix⟩
  · exact ⟨⟨0x405df0, 0x405df5, []⟩, by simp [childArm], l, u, List.nil_prefix⟩

end Sub.Kept
end ProvableZdr.Gate.Proof
