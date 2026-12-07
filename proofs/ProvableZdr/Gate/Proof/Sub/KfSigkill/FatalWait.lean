import ProvableZdr.Gate.Proof.Sub.KfSigkill.FatalSite
import ProvableZdr.Gate.Contracts.Attempt
import ProvableZdr.Gate.Contracts.Launch.ChildPremises
import ProvableZdr.Gate.Contracts.Launch.WaitCallRegisters
import ProvableZdr.Gate.Proof.Machine.Extra.StaleWait
import ProvableZdr.Gate.Proof.Machine.Extra.Wait4Status

/-! # The reaped status of a child whose published status is a SIGSEGV

PID 1's reap of the child is at the release's call site (`WaitSite`): the measured wrappers pass
a stack local as the status pointer (`wait4_status_nonzero_at_issue`, the argument of
`KernelStop.wait4_status_range_at_issue` with conclusion `≠ 0`), the wait4 row passes no rusage
buffer, PID 1 has no rseq area, and a blocked PID 1 waits for this call's child (a stale-PID wait
returns an error, `stale_wait_not_collected`). The kernel's reap (`wait_reap_step`) then reports
the published status in the word PID 1 records. -/

namespace ProvableZdr.Gate.Proof.KfSigkill
open Spec Spec.Gate LinuxUser LinuxUserPrelude
open Contracts.Attempt

section Wait4Status
open LinuxUser.Machine LinuxUserProofs Contracts.Reply CallSetup Census Census.Prov

/-- The four wait wrappers pass the address of a stack local, which is not zero (the argument of
`Extra.KernelStop.wait4_status_range_at_issue`). -/
theorem wait4_status_nonzero_at_issue {h s w} (inv : Invariant installed h s w)
    (past : PriorTransfers h) (archive : FrameArchive h)
    (machines : ∀ e ∈ h, MachineInv e.before)
    (on : Control.selected s) (pc : s.RIP = 0x400270) :
    (Engine.syscallArguments (ThreadContext.capture s)).arg2 ≠ 0 := by
  obtain ⟨f,top,call,addr⟩ := Pid1Prov.waitStatus_of_table inv past machines on pc
  have sites : ∀ p ∈ gateDirectSources 0x400260,
      p = 0x400446 ∨ p = 0x400643 ∨ p ∈ [0x403895,0x4039c2] := by decide +kernel
  rcases sites _ call with helper | cleanup | direct
  · obtain ⟨_,_,_,_,_,_,_,_,_,_,sp⟩ := requestCallerFrames inv past archive top
      (by rw [helper]; decide) (by rw [helper]; decide) (by rw [helper]; decide +kernel)
    rw [addr,sp,helper]; decide
  · obtain ⟨_,_,_,_,sp⟩ := cleanupCallerFrames inv past archive top
      (by rw [cleanup]; decide) (by rw [cleanup]; decide) (by rw [cleanup]; decide +kernel)
    rw [addr,sp,cleanup]; decide
  · obtain ⟨_,_,prior,_,_,sel⟩ := callerArchive inv past machines (List.mem_of_head? top)
    have bounds : ∀ ip ∈ [0x403895,0x4039c2], 0x4011b1 ≤ ip ∧ ip ≤ 0x4057e4 ∧
        Pid1Prov.waitOffset ip = 0x1e0 := by decide +kernel
    obtain ⟨lo,hi,off⟩ := bounds _ direct
    have sp := prior.endpoint.refined.machine.dispatcher.stack _ (Control.activeContext sel.1 sel.2) (.inl ⟨lo,hi⟩)
    have stack : f.edge.before.regValue .rsp = BitVec.ofNat 64 Control.phaseSP := BitVec.toNat_inj.mp sp
    rw [addr,stack,off]; decide

end Wait4Status

/-- The release's call site at a PID-1 wait4 edge that returns a positive value. -/
theorem waitSite_at {h : List Edge} {s : KernelState} {w : Cursor} {pre tail : List Edge} {x : Edge}
    {c : Call} {n : Int} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (split : h = pre ++ x :: tail) (call : x.call = some c) (who : c.tid = pid1) (nr : c.nr = 61)
    (res : c.result = some n) (pos : 0 < n) : WaitSite x c := by
  obtain ⟨⟨v, invX⟩, srcX, step⟩ := facts_at inv src split
  have mi := srcX.machine
  obtain ⟨task, entry, found, phase, number, args⟩ := pid1_call_entry call who
  have num : Engine.syscallNumber entry.context = 61 :=
    BitVec.eq_of_toNat_eq (by rw [← number, nr]; rfl)
  have status : c.args.arg2 ≠ 0 := by
    rw [args]
    exact Extra.KernelStop.wait4_saved_arguments invX mi
      (fun _ _ _ eq => ⟨(srcX.past eq).1.1, (srcX.past eq).1.2.liveFrames, (srcX.past eq).1.2.stack.toSS⟩)
      srcX.extra.transfers ⟨task, found, phase⟩ num (fun raw => raw.arg2 ≠ 0)
      (fun prior past archive machines on pc _ =>
        wait4_status_nonzero_at_issue prior past archive machines on pc)
  obtain ⟨arg4, rseq⟩ := fork_facts_waitRegisters mi.pid1Ctx call who nr
    (fun _ _ row => (row.wait rfl).2)
    (fun t found => ⟨(mi.pid1.settled t found).rseq, (mi.pid1.settled t found).notify⟩)
  have mem : x ∈ h := by rw [split]; simp
  apply ChildPremises.wait_site_of_rseq inv mem status arg4 (fun t found => (rseq t found).2)
  intro t found' entry' reason blocked
  cases Option.some.inj (found.symm.trans found')
  rcases phase with pending | ⟨wait', blocked'⟩
  · rw [blocked] at pending; cases pending
  · rw [blocked] at blocked'
    cases blocked'
    obtain ⟨wa, _, _, parent⟩ :=
      srcX.extra.stop.blocked pid1 task entry reason found blocked (.inl rfl)
    obtain ⟨target, addr, usage, rfl⟩ := (parent rfl).wait4 num
    simp only [Extra.KernelStop.waitArgs] at wa
    obtain ⟨_, _, hstatus, huse, _, _, child, _, _, sel, tgt⟩ := wa
    rcases tgt with rfl | rfl
    · rw [args, hstatus, huse, sel]
    · exfalso
      rcases call_cases call with ⟨a, d, cur⟩ | ⟨a, d⟩
      · obtain ⟨ref, pend, _⟩ := call_reply d call
        obtain ⟨_, found'', ph⟩ := pendingSyscall_lookup ref
        have at1 : x.before.external.task? pid1 = some ref.task := who ▸ found''
        have same := Option.some.inj (found.symm.trans at1)
        rw [← same, blocked] at ph; cases ph
      · rw [who] at d
        obtain ⟨s', d', u', es'⟩ := x
        simp only at d
        subst d
        have neg := Extra.ChildTrack.stale_wait_not_collected mi found blocked step call res
        omega

/-- A child whose published status at its reap is a SIGSEGV is recorded with a waited status
reporting SIGSEGV. -/
theorem waited_segv {h : List Edge} {s : KernelState} {w : Cursor} {idx : Nat} {q : Attempt}
    {tid : Tid} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (index : (monAt installed h).attempts[idx]? = some q) (child : q.child = some tid)
    (published : ∀ x ∈ attemptEdges ⟨h, none⟩ q, Reaps tid x → ∀ p st,
      x.before.external.process? tid.toProcessId = some p → p.exitStatus = some st →
      ∃ core, st = .killed Signal.SIGSEGV core)
    {st : UInt32} (waited : q.waited = some st) : st.toNat % 128 = Signal.SIGSEGV := by
  obtain ⟨lo, hi, _⟩ := (inv.endpoint.refined.attempts.processes idx q index).child tid child
  obtain ⟨k, x, c, bs, atK, call, who, nr, res, arg1, arg3, mem, rfl⟩ :=
    (recorded_of index child).2.1 st waited
  have inside : x ∈ attemptEdges ⟨h, none⟩ q := List.mem_of_getElem? atK
  have xh : x ∈ h := List.mem_of_mem_take (List.mem_of_mem_drop inside)
  obtain ⟨pre, tail, split⟩ := List.append_of_mem xh
  have step := (facts_at inv src split).2.2
  have pos : (0 : Int) < Int.ofNat tid.val := by simp; omega
  have site := waitSite_at inv src split call who nr res pos
  obtain ⟨p, es, found, pub, reports⟩ :=
    wait_reap_step x c tid step call who nr res lo hi arg1 arg3 site
  obtain ⟨core, rfl⟩ := published x inside ⟨c, call, who, nr, res⟩ p es found pub
  have rep := reports bs mem (by simp [StatusRange]; decide)
  have eleven : Signal.SIGSEGV = 11 := rfl
  simp only [Reports, eleven] at rep ⊢
  omega

end ProvableZdr.Gate.Proof.KfSigkill
