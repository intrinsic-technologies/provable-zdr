import ProvableZdr.Gate.Proof.Sub.ChildReadEnds.LiveChildIssue
import ProvableZdr.Gate.Proof.Pid1Prov.Wait4Rows

namespace ProvableZdr.Gate.Proof.Sub.ChildReadEnds
open Spec Spec.Gate LinuxUser LinuxUser.Machine CallSetup Census Census.Prov Kept Pid1Prov.Wait4Selector

namespace WaitArgument

private def toWait (l : Lane) : Row where
  anchors := [Span.at l.kill []]
  live := [⟨0x400280, 0x400297, [l.kill]⟩, ⟨l.kill + 5, l.waitCall, []⟩,
    ⟨0x400260, 0x400270, [l.waitCall]⟩]
  regs := [l.carrier]

private def copyRow (l : Lane) (wait : Bool) : Row where
  anchors := [Span.at (if wait then l.body.getLast! else l.move) []]
  live := if wait then [Span.at l.waitCall [], ⟨0x400260, 0x400270, [l.waitCall]⟩]
          else [Span.at l.kill []]
  regs := [.rdi, l.carrier]

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem toWait_closed (l : Lane) : (toWait l).closed = true := by cases l <;> decide +kernel

private theorem copyRow_closed (l : Lane) (w : Bool) : (copyRow l w).closed = true := by
  cases l <;> cases w <;> decide +kernel

private theorem anchorPC {r : Row} {h e n} (one : r.anchors = [Span.at n []])
    (ret : r.returns = []) (anch : r.Anchored h e) : e.before.RIP.toNat = n := by
  rcases anch with ⟨_, p, mem, lo, hi, _⟩ | ⟨p, mem, _⟩
  · rw [one, List.mem_singleton] at mem
    subst p; exact Nat.le_antisymm hi lo
  · rw [ret] at mem; cases mem

private theorem setsWait (l : Lane) : Assigns (BitVec.ofNat 64 l.body.getLast!) .rdi (.copy l.carrier) := by
  cases l
  · exact assignGate F400400.row400443 .rdi (.copy .r14) (fun _ _ _ e => e.writes)
  · exact assignGate F4005f0.row400640 .rdi (.copy .rbx) (fun _ _ _ e => e.writes)
  · exact assignFast F4011a0P10.row403892 .rdi (.copy .r13) (fun _ _ _ e => e.writes)
  · exact assignFast F4011a0P10.row4039bf .rdi (.copy .r15) (fun _ _ _ e => e.writes)

private theorem same_at (l : Lane) (w : Bool) {h s v ctx} (inv : Invariant installed h s v)
    (src : SourceFacts h s) (here : Here s ctx) (pos : ∃ p ∈ (copyRow l w).live, onSpan h ctx p) :
    ctx.get .rdi = ctx.get l.carrier := by
  have holds := (copyRow l w).holds_regs_src (copyRow_closed l w) (by simp [copyRow]) rfl
    (by simp [copyRow]) inv src
  obtain ⟨pre, e, _, rest, i, split, prior, dec, sel, anch, kept, _⟩ := holds ctx here pos
  have n := anchorPC (r := copyRow l w) rfl rfl anch
  have step := reached_edge_step inv.reached (show e ∈ h by rw [split]; simp)
  rw [dec] at step
  have assigns : Assigns (BitVec.ofNat 64 (if w then l.body.getLast! else l.move)) .rdi
      (.copy l.carrier) := by cases w <;> first | exact seed l | exact setsWait l
  have act := assigns prior.endpoint.refined.machine sel (by rw [← n]; simp) step
  have diff : l.carrier ≠ .rdi := by cases l <;> decide
  rw [kept .rdi (by simp [copyRow]), kept l.carrier (by simp [copyRow]), act .rdi, act l.carrier,
    ite_eq_left rfl, ite_eq_right diff]
  rfl

private def checkCaller (r : Nat × Flow) : Bool :=
  match r.2 with
  | .call t _ => t != 0x400260 || ([.request,.cleanup,.collect,.failure] : List Lane).any
      (fun l => l.waitCall == r.1)
  | _ => true

private theorem callerCheck : successors.all checkCaller = true := by decide +kernel

private theorem waitCaller {h s w ctx} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (here : Here s ctx) (pc : ctx.RIP.toNat = 0x400270) : ∃ l : Lane, [l.waitCall] <+: callSites h := by
  have parts := parts_of_src src
  have seen : ReleasePC.reached ctx.RIP.toNat = true := by rw [pc]; decide
  cases stack : callStack h with
  | nil =>
    have top := (fnTop_of_parts inv parts (past_of_src src)).top _ here seen
    rw [stack, pc] at top
    exact (show ¬ (fnOf 0x400270 ∈ rootFns) by decide) top |>.elim
  | cons f tail =>
    have flow := top_frame_flow inv parts (past_of_src src) here seen stack
    rw [pc] at flow
    have check := List.all_eq_true.mp callerCheck _ flow
    simp only [checkCaller, show fnOf 0x400270 = 0x400260 by decide, bne_self_eq_false,
      Bool.false_or, List.any_eq_true, beq_iff_eq] at check
    obtain ⟨l, _, eq⟩ := check
    refine ⟨l, ?_⟩
    rw [callSites_of stack, List.map_cons, eq]
    exact (List.prefix_cons_inj _).mpr List.nil_prefix

/-- The PID argument at the measured wait4 instruction or its saved issuing
context. The kill-to-wait region contains no instruction that can fork. -/
theorem argument {h s w tid ctx} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (out : outstandingChild h = some tid) (here : Here s ctx) (pc : ctx.RIP.toNat = 0x400270) :
    ctx.get .rdi = BitVec.ofNat 64 tid.val := by
  obtain ⟨l, chain⟩ := waitCaller inv src here pc
  have wrapper : onSpan h ctx ⟨0x400260,0x400270,[l.waitCall]⟩ :=
    ⟨by change 0x400260 ≤ ctx.RIP.toNat; rw [pc]; decide, Nat.le_of_eq pc, chain⟩
  have same := same_at l true inv src here ⟨_, by simp [copyRow], wrapper⟩
  have holds := (toWait l).holds_regs_src (toWait_closed l) (by simp [toWait]) rfl
    (by simp [toWait]) inv src
  obtain ⟨h0, e, _, rest, i, split, prior, dec, sel, anch, kept, _, within, _⟩ :=
    holds ctx here ⟨_, by simp [toWait], wrapper⟩
  have atKill := anchorPC (r := toWait l) rfl rfl anch
  obtain ⟨_, q, k, act, att, elig, child, _, _, arg, _⟩ :=
    prior.endpoint.refined.kill.call sel (by rw [atKill]; cases l <;> decide)
  have priorOut : outstandingChild h0 = some k := by
    rw [Launch.outstandingChild_eq_active installed h0 prior.endpoint.monitor]
    simp [Launch.activeChild, act, att, elig.2.1, child]
  have src0 := src_prefix src split
  have copied := same_at l false prior src0 (here_capture sel)
    ⟨Span.at l.kill [], by simp [copyRow], Nat.le_of_eq atKill.symm, Nat.le_of_eq atKill, List.nil_prefix⟩
  have get (r : X86.Syntax.Reg) : (ThreadContext.capture e.before).get r = e.before.regValue r := by
    cases r <;> rfl
  rw [get, get] at copied
  have step := reached_edge_step inv.reached (show e ∈ h by rw [split]; simp)
  rw [dec] at step
  obtain ⟨_, _, _, _, _, regs, _⟩ := Receive.direct_call_exec (dest := 0x400280)
    prior.endpoint.refined.machine sel (by rw [atKill]; cases l <;> decide +kernel)
    (by rw [atKill]; cases l <;> decide +kernel) step
  have frame : e.after.regValue l.carrier = e.before.regValue l.carrier := by
    cases l
    · exact regs 14 (by decide)
    · exact regs 3 (by decide)
    · exact regs 13 (by decide)
    · exact regs 15 (by decide)
  have nf : ∀ x ∈ e :: rest, ∀ c n, x.call = some c → c.tid = pid1 →
      c.nr = 57 → c.result = some n → False := by
    intro x mem c _ call who nr _
    rcases List.mem_cons.mp mem with rfl | later
    · rcases fork_observation_origin call who nr with ⟨_, dh, _⟩ | ⟨_, _, _, _, dh, _⟩ <;>
        rw [dec] at dh <;> contradiction
    obtain ⟨pre, post, cut⟩ := List.append_of_mem later
    have split' : h = (h0 ++ e :: pre) ++ x :: post := by rw [split, cut]; simp
    have mi := (src_prefix src split').machine
    rcases fork_observation_origin call who nr with ⟨_, _, ref, _, num⟩ |
        ⟨_, t, en, _, _, found, blocked, num⟩
    · obtain ⟨found, pending, _⟩ := Contracts.Attempt.ref_task ref
      obtain ⟨site, ret, row, _, _⟩ := mi.pid1Ctx.pending found pending
      have forkSite : ∀ a ∈ Coverage.syscallRows, a.2 = 57 → a.1 = 0x400214 := by decide
      have atSite : site = (0x400214 : BitVec 64) := BitVec.eq_of_toNat_eq (forkSite _ row.row num)
      have issue : (Pid1Prov.savedIssueContext ref.entry).RIP = 0x400214 := by
        change ref.entry.returnPoint.rip - 2 = _
        rw [ret, atSite]; decide
      have here' : Here x.before (Pid1Prov.savedIssueContext ref.entry) :=
        .inr ⟨ref.task, ref.entry, found, .inl pending, rfl⟩
      obtain ⟨p, listed, lo, hi, _⟩ := within pre x post cut _ here' (by rw [issue]; decide)
      rw [issue] at lo hi
      have off : ∀ p ∈ (toWait l).live ++ (toWait l).anchors, ¬(p.lo ≤ 0x400214 ∧ 0x400214 ≤ p.hi) :=
        by cases l <;> decide
      exact off p listed ⟨lo, hi⟩
    · exact mi.pid1Ctx.blocked_number found blocked num
  have final : (e :: rest).foldl childAfter (outstandingChild h0) = some tid := by
    simpa [split, outstandingChild, List.foldl_append] using out
  rcases MTruncate.fold_noFork _ _ nf with eq | gone
  · have id := Option.some.inj (priorOut.symm.trans (eq.symm.trans final))
    rw [same, kept l.carrier (by simp [toWait]), frame, ← copied, arg, id]
  · rw [gone] at final; contradiction

end WaitArgument
end ProvableZdr.Gate.Proof.Sub.ChildReadEnds
