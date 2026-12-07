import ProvableZdr.Gate.Proof.Sub.EmitCuts.OpenStorage
import ProvableZdr.Gate.Proof.Sub.Kept.OfSrc
import ProvableZdr.Gate.Proof.Sub.Kept.PhaseSrc
import ProvableZdr.Gate.Proof.Sub.Kept.Closed
import ProvableZdr.Gate.Proof.Machine.KernelFrame.Pid1FdsFrame

namespace ProvableZdr.Gate.Proof.Sub.EmitCuts.CleanupReturn
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs ForkHistory Pid1OpenSites KernelFrame
open Kept Census Census.Prov CallSetup

/-- Adapted from KernelFrame.pid1Fds_frame_of_backed.
The reached prefix supplies the descriptor backing needed by peer and exit replies. -/
theorem pid1FdsFrame : Pid1FdsFrame := by
  intro h s w d u es inv mi step decision skipped
  have backed := KernelFrame.AllEntriesBacked.of_prefix inv.reached inv inv.prefixMachineInv
  rcases decision with ⟨answers,rfl⟩ | ⟨tid,answers,rfl⟩
  · cases reply mi step with
    | @syscall tid call r pending ran done_ _ _ ready quiet =>
      by_cases init : tid = pid1
      · subst tid
        apply Pid1FdsEq.trans _ (Pid1FdsEq.TablesOpenEq.completeSyscall ready quiet done_).toPid1FdsEq
        obtain ⟨_, found, phase⟩ := pendingSyscall_lookup call
        obtain ⟨_, _, regs⟩ := mi.pid1Ctx.pending found phase
        have splitAt : ∀ n ∈ [0,1,2,3,9,16,34,41,42,57,61,62,228,230,293,318],
            n ∉ [2,3,41,293,32,33] → n = 57 ∨ n ∈ [0,1,9,16,34,42,61,62,228,230,318] := by decide
        rcases splitAt _ regs.1.allowed (skipped answers call rfl pending) with fork | ordinary
        · exact pid1Fds_fork_result mi call (BitVec.eq_of_toNat_eq fork) ran
        · exact (privconst% ProvableZdr.Gate.Proof.Machine.KernelFrame.Pid1FdsFrame ProvableZdr.Gate.Proof.KernelFrame.init_ordinary) inv mi call pending step done_ ordinary ran
      · exact pid1Fds_peer_completed_of_backed inv mi backed call pending init ran done_
    | exit r current found phase ran done_ stage _ _ _ _ quiet =>
      exact ((privconst% ProvableZdr.Gate.Proof.Machine.KernelFrame.Pid1FdsFrame ProvableZdr.Gate.Proof.KernelFrame.exit_stage) mi backed current found phase ran).trans
        (Pid1FdsEq.TablesOpenEq.completeSyscall
          (stage.ready (.of_process mi.pid1.pid1Process mi.defaultActions)) quiet.1 done_).toPid1FdsEq
    | @start tid task ctx addr r current found phase ran done_ _ _ handled =>
      have a := Pid1FdsEq.TablesOpenEq.cloneStart ran
      have b := Pid1FdsEq.TablesOpenEq.modifyTask r.kernel tid (fun t => {t with phase := .user})
        (fun _ _ => ⟨rfl, fun _ => rfl⟩)
      have c := Pid1FdsEq.TablesOpenEq.delivery
        ((handled.started tid).2 (.of_process mi.pid1.pid1Process mi.defaultActions)) done_
      exact ((a.trans b).trans c).toPid1FdsEq
  · exact pid1Fds_resume inv mi step


/-- In the truncating open wrapper, the last CALL was one of the two open
instructions covered by the overflow cut. -/
private def openWrapper : Row where
  anchors := [Span.at 0x4008c9 [], Span.at 0x400900 []]
  live := [⟨0x4003d0,0x4003e8,[]⟩, ⟨0x4008ce,0x4008d1,[]⟩,
    ⟨0x4008e6,0x4008f0,[]⟩, ⟨0x400905,0x400970,[]⟩, ⟨0x400330,0x40034b,[0x400951]⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem wrapper_closed : openWrapper.closed = true := by kept_closed openWrapper

private theorem step_pipes {h s w d u es} (inv : Invariant installed h s w) (mi : MachineInv s)
    (step : Engine.step P s d = .next u es)
    (numbers : ∀ c, (Edge.mk s d u es).call = some c → c.tid = pid1 → c.nr ∈ [2,230])
    (empty : NoGatePipes s) : NoGatePipes u := by
  by_cases kind : (∃ a, d = .reply a) ∨ ∃ t a, d = .resume t a
  · by_cases seen : ∃ c, (Edge.mk s d u es).call = some c ∧ c.tid = pid1
    · obtain ⟨c,call,who⟩ := seen
      apply QuietRest.replies_of_frame pid1FdsFrame inv mi inv.prefixMachineInv step kind _ empty
      intro other eq
      cases Option.some.inj (call.symm.trans eq)
      exact ⟨who,fun pipe => by simpa [pipe] using numbers c call who⟩
    · apply QuietRest.noGatePipes_of_fdsEq mi (pid1FdsFrame inv mi step kind _) empty
      intro a caller dec hit _
      subst d
      apply seen
      have cur := (pendingSyscall_lookup caller).1
      simp [Edge.call,cur,hit]
  · exact QuietRest.noGatePipes_step mi step kind empty

private theorem no_new_overflow {e : Edge}
    (numbers : ∀ c, e.call = some c → c.tid = pid1 → c.nr ∈ [2,230]) : ¬ DeadlineOverflow e := by
  rintro ⟨c,_,call,who,nr,_⟩
  have := numbers c call who
  simp [nr] at this

/-- Carry the archived overflow cut from the actual CALL to the pending open.
The wrapper can be descheduled while a child runs, so its instruction row
alone does not identify either endpoint's descriptor table. -/
private theorem carry_pipes {h s w} (inv : Invariant installed h s w)
    (rest : List Edge) {g : List Edge} {last : Edge} (split : h = g ++ last :: rest)
    (old : OverflowSeen (g ++ [last]) → NoGatePipes last.after)
    (numbers : ∀ x ∈ rest, ∀ c, x.call = some c → c.tid = pid1 → c.nr ∈ [2,230]) :
    OverflowSeen h → NoGatePipes s := by
  induction rest generalizing g last with
  | nil =>
    have atEnd := (PhaseSrc.reached_link inv.reached split).1 rfl
    rw [atEnd,split]
    exact old
  | cons x xs ih =>
    have link := (PhaseSrc.reached_link inv.reached split).2.1 x xs rfl
    have atX : h = (g ++ [last]) ++ x :: xs := by simp [split]
    obtain ⟨v,snap⟩ := inv.prefix (g ++ [last]).length x (by simp [atX])
    have before : Invariant installed (g ++ [last]) x.before v := by simpa only [atX,List.take_left] using snap
    have nr := numbers x List.mem_cons_self
    apply ih atX _ (fun y mem => numbers y (List.mem_cons_of_mem _ mem))
    intro overflow
    have prior := QuietPid1.overflowSeen_init overflow (no_new_overflow nr)
    exact step_pipes before (Kept.src_prefix inv.sourceFacts atX).machine
      (PhaseSrc.reached_link inv.reached atX).2.2 nr (link ▸ old prior)


private theorem in_wrapper_numbers {x : Edge} {g} (mi : MachineInv x.before)
    (onRow : ∀ ctx, Here x.before ctx → ReleasePC.reached ctx.RIP.toNat = true →
      ∃ p ∈ openWrapper.live ++ openWrapper.anchors, onSpan g ctx p)
    {c} (call : x.call = some c) (who : c.tid = pid1) : c.nr ∈ [2,230] := by
  have classify {task entry} (found : x.before.external.task? pid1 = some task)
      (saved : Coverage.Carries task.phase entry) (num : c.nr = (Engine.syscallNumber entry.context).toNat) :
      c.nr ∈ [2,230] := by
    have row := PhaseSrc.saved_row mi found saved
    obtain ⟨p,mem,lo,hi,_⟩ := onRow _ (.inr ⟨_,_,found,saved,rfl⟩) (syscall_fn row).1
    have census : ∀ a ∈ Coverage.syscallRows, ∀ p ∈ openWrapper.live ++ openWrapper.anchors,
        p.has a.1 = true → a.2 ∈ [2,230] := by decide +kernel
    rw [num]
    exact census _ row p mem (by simp [Span.has,lo,hi])
  rcases Contracts.Attempt.call_cases call with ⟨a,dec,_⟩ | ⟨a,dec⟩
  · obtain ⟨p,_,num,_,_⟩ := Contracts.Attempt.call_reply dec call
    obtain ⟨found,phase,_⟩ := Contracts.Attempt.ref_task p
    exact classify (who ▸ found) (.inl phase) num
  · obtain ⟨_,_,_,wt,found,phase,num,_,_⟩ := Contracts.Attempt.call_resume dec call
    exact classify (who ▸ found) (.inr (.inl ⟨wt,phase⟩)) num

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem source_position {h s w task entry} (inv : Invariant installed h s w)
    (src : SourceFacts h s) (site : siteAt h s = .cleanup)
    (found : s.external.task? pid1 = some task) (saved : Coverage.Carries task.phase entry)
    (nr : (Engine.syscallNumber entry.context).toNat ∈ [2,230]) :
    ∃ p ∈ openWrapper.live, onSpan h (Pid1Prov.savedIssueContext entry) p := by
  obtain ⟨pc,ret,regs,_,_⟩ := Pid1Stack.measured_of_carries src.machine found saved
  change entry.returnPoint.rip = pc + 2 at ret
  have small : pc.toNat < 0x407000 := (syscall_fn regs.row).2.1
  have returnPc : (entry.complete 0).RIP.toNat = pc.toNat + 2 := by
    change entry.returnPoint.rip.toNat = _
    rw [ret,BitVec.toNat_add]
    change (pc.toNat + 2) % 2^64 = pc.toNat + 2
    exact Nat.mod_eq_of_lt (by omega)
  have issuedPc : (Pid1Prov.savedIssueContext entry).RIP = pc := by
    change entry.returnPoint.rip - 2 = _
    rw [ret,BitVec.add_sub_cancel]
  have ctrl := Pid1Sites.cleanup_control (fun inv sel pc => Kept.Overflow.overflow_chain inv sel pc)
    Pid1Sites.launchReturnChain Pid1Sites.launchReturnBranch inv site (entry.complete 0)
    (.inr (.inr ⟨_,_,_,found,saved,rfl⟩))
  change _ = 0x400083 ∨ (_,callSites h) ∈ Pid1Sites.cleanupTable at ctrl
  rw [returnPc] at ctrl
  rcases ctrl with stop | listed
  · have away : ∀ a ∈ Coverage.syscallRows, a.1 + 2 ≠ 0x400083 := by decide +kernel
    exact (away _ regs.row stop).elim
  have lookup : ∀ a ∈ Coverage.syscallRows, a.2 ∈ [2,230] → ∀ b ∈ Pid1Sites.cleanupTable,
      b.1 = a.1 + 2 → a.1 = 0x4003e6 ∨ (a.1 = 0x400349 ∧ [0x400951] <+: b.2) := by decide +kernel
  rcases lookup _ regs.row nr _ listed rfl with openPc | ⟨sleepPc,chain⟩
  · refine ⟨⟨0x4003d0,0x4003e8,[]⟩,by decide,?_,?_,List.nil_prefix⟩
    all_goals rw [issuedPc]; change pc.toNat = 0x4003e6 at openPc; dsimp; omega
  · refine ⟨⟨0x400330,0x40034b,[0x400951]⟩,by decide,?_,?_,chain⟩
    all_goals rw [issuedPc]; change pc.toNat = 0x400349 at sleepPc; dsimp; omega

/-- The saved cleanup timer instruction is under the CALL in the relative retry loop. -/
theorem cleanup_sleep_position {h s w task entry} (inv : Invariant installed h s w)
    (src : SourceFacts h s) (site : siteAt h s = .cleanup)
    (found : s.external.task? pid1 = some task) (saved : Coverage.Carries task.phase entry)
    (nr : (Engine.syscallNumber entry.context).toNat = 230) :
    (Pid1Prov.savedIssueContext entry).RIP.toNat = 0x400349 ∧ [0x400951] <+: callSites h := by
  have row := PhaseSrc.saved_row src.machine found saved
  have pc := (by decide +kernel : ∀ a ∈ Coverage.syscallRows, a.2 = 230 → a.1 = 0x400349) _ row nr
  change (Pid1Prov.savedIssueContext entry).RIP.toNat = 0x400349 at pc
  refine ⟨pc,?_⟩
  obtain ⟨p,mem,lo,hi,chain⟩ := source_position inv src site found saved (by simp [nr])
  simp only [openWrapper,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl
  all_goals first | exact chain | (rw [pc] at lo; exact (by decide : ¬ _) lo |>.elim)

private theorem pipes_at_entry {h s w task entry} (inv : Invariant installed h s w)
    (src : SourceFacts h s) (site : siteAt h s = .cleanup)
    (found : s.external.task? pid1 = some task) (saved : Coverage.Carries task.phase entry)
    (nr : (Engine.syscallNumber entry.context).toNat ∈ [2,230]) : OverflowSeen h → NoGatePipes s := by
  have holds := openWrapper.holds_regs_src wrapper_closed (by simp [openWrapper]) rfl
    (by simp [openWrapper]) inv src
  obtain ⟨g,last,_,rest,i,split,before,dec,sel,anchor,_,_,stay,_⟩ :=
    holds _ (.inr ⟨_,_,found,saved,rfl⟩) (source_position inv src site found saved nr)
  apply carry_pipes inv rest split
  · intro overflow
    have prior := QuietPid1.overflowSeen_init overflow (QuietPid1.not_overflow_run dec)
    have atCall : last.before.RIP.toNat ∈ ReleasePC.cleanup :: ReleasePC.truncateOpens := by
      rcases anchor with ⟨_,p,mem,lo,hi,_⟩ | ⟨p,mem,_⟩
      · simp only [openWrapper,List.mem_cons,List.mem_nil_iff,or_false] at mem
        rcases mem with rfl | rfl
        all_goals change _ ≤ last.before.RIP.toNat at lo; change last.before.RIP.toNat ≤ _ at hi
        all_goals simp [ReleasePC.truncateOpens]; dsimp [Span.at] at lo hi; omega
      · simp [openWrapper] at mem
    exact QuietPid1.noGatePipes_run (Kept.src_prefix src split).machine
      (dec ▸ (PhaseSrc.reached_link inv.reached split).2.2)
      ((before.endpoint.overflow prior).2.2 (.inl ⟨sel.1,atCall⟩))
  · intro x mem c seen who
    obtain ⟨pre,post,hx⟩ := List.append_of_mem mem
    have splitX : h = ((g ++ [last]) ++ pre) ++ x :: post := by simp [split,hx]
    exact in_wrapper_numbers (Kept.src_prefix src splitX).machine (stay pre x post hx) seen who

/-- The last truncating CALL supplies the pre-edge cut and both cleanup calls
preserve it through their reply or resume. -/
theorem open_retry_pipes {h s w d u es c} (inv : Invariant installed h s w) (mi : MachineInv s)
    (site : gateSite h s d = .cleanup) (step : Engine.step P s d = .next u es)
    (issued : Cleanup.IssuedCall h ⟨s,d,u,es⟩ c) (nr : c.nr ∈ [2,230])
    (overflow : OverflowSeen h) : NoGatePipes s ∧ NoGatePipes u := by
  have parentSite := gateSite_parent_of_ne_launch site (by decide)
  have source : NoGatePipes s := by
    rcases Contracts.Attempt.call_cases issued.observed with ⟨a,dec,_⟩ | ⟨a,dec⟩
    · obtain ⟨p,_,num,_,_⟩ := Contracts.Attempt.call_reply dec issued.observed
      obtain ⟨found,phase,_⟩ := Contracts.Attempt.ref_task p
      exact pipes_at_entry inv inv.sourceFacts parentSite (issued.parent ▸ found) (.inl phase) (num ▸ nr) overflow
    · obtain ⟨_,_,_,wt,found,phase,num,_,_⟩ := Contracts.Attempt.call_resume dec issued.observed
      exact pipes_at_entry inv inv.sourceFacts parentSite (issued.parent ▸ found) (.inr (.inl ⟨wt,phase⟩)) (num ▸ nr) overflow
  exact ⟨source,step_pipes inv mi step (fun q call _ => (Option.some.inj (issued.observed.symm.trans call)) ▸ nr) source⟩

theorem openNoGatePipes : Cleanup.C1.OpenNoGatePipes := by
  intro h s w d u es c inv mi _ site step _ issued nr
  exact open_retry_pipes inv mi site step issued (by simp [nr])

theorem retryNoGatePipes : Cleanup.C1.RetryNoGatePipes := by
  intro h s w d u es c inv mi _ site step _ issued nr _ seen
  exact (open_retry_pipes inv mi site step issued (by simp [nr]) seen).2

end ProvableZdr.Gate.Proof.Sub.EmitCuts.CleanupReturn
