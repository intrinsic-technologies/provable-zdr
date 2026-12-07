import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.ParentCreateReply
import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.ParentLoadPhase
import ProvableZdr.Gate.Proof.Sub.Pid1Entries.Idle
import ProvableZdr.Gate.Proof.Files.ForkHistory

namespace ProvableZdr.Gate.Proof.QuietRest.ParentWire.Create
open Spec Spec.Gate LinuxUser LinuxUserProofs CallSetup Census Sub.Kept Pid1Entries

set_option maxRecDepth 65536
set_option maxHeartbeats 2000000

private def beforeReply : Row where
  anchors := [.at 0x4003b0]
  live := [⟨0x4003b7,0x4003c6,[]⟩]

private theorem closed : beforeReply.closed = true := by decide +kernel

private theorem only_issue {h s pc task entry} (mi : MachineInv s) (found : s.external.task? pid1 = some task)
    (carried : Coverage.Carries task.phase entry) (atPC : (Pid1Prov.savedIssueContext entry).RIP.toNat = pc)
    {p : Span} (mem : p ∈ beforeReply.live ++ beforeReply.anchors)
    (on : onSpan h (Pid1Prov.savedIssueContext entry) p) : pc = 0x4003c6 := by
  have ok : (beforeReply.live ++ beforeReply.anchors).all (fun span =>
    Coverage.syscallRows.all (fun row => !span.has row.1 || decide (row.1 = 0x4003c6))) = true := by decide +kernel
  have test := List.all_eq_true.mp (List.all_eq_true.mp ok _ mem) _ (PhaseSrc.saved_row mi found carried)
  rw [Bool.or_eq_true] at test
  rcases test with off | hit
  · exact (PhaseSrc.not_has (by simpa only [Bool.not_eq_true'] using off) on.1 on.2.1).elim
  · exact atPC ▸ of_decide_eq_true hit

/-- At the saved creating SYSCALL, the monitor still holds the creating phase of
the wrapper's entry. Any completion would already have advanced PID 1 to its RET. -/
theorem pending_phase {h s w ctx} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (here : Here s ctx) (pc : ctx.RIP.toNat = 0x4003c6) :
    ∃ kw keys, (monAt installed h).session.phase = .creating kw keys := by
  have pos : ∃ p ∈ beforeReply.live, onSpan h ctx p :=
    ⟨⟨0x4003b7,0x4003c6,[]⟩,by decide,by change 0x4003b7 ≤ ctx.RIP.toNat; omega,
      by change ctx.RIP.toNat ≤ 0x4003c6; omega,List.nil_prefix⟩
  obtain ⟨pre,e,_,tail,i,cut,prior,decision,sel,anchor,_,_,stay,_⟩ := Row.holds_regs_src beforeReply closed
    (by simp [beforeReply]) rfl (by simp [beforeReply]) inv src _ here pos
  have ip : e.before.RIP = 0x4003b0 := by
    rcases anchor with ⟨_,a,mem,lo,hi,_⟩ | ⟨_,bad,_⟩
    · obtain rfl := List.mem_singleton.mp mem
      exact BitVec.eq_of_toNat_eq (Nat.le_antisymm hi lo)
    · simp [beforeReply] at bad
  obtain ⟨kw,keys,old⟩ := prior.endpoint.memory.createOpen sel ip
  obtain ⟨first,path⟩ := last_segment (cut ▸ inv.reached)
  have initial : (monAt installed (pre ++ [e])).session.phase = .creating kw keys := by
    obtain ⟨b,d,t,es⟩ := e
    cases decision
    rw [(Launch.pid1_run_noEmission (h := pre) (src_prefix src cut).machine sel.1 first).2.2.2.2]
    exact old
  refine ⟨kw,keys,?_⟩
  suffices walk : ∀ {k rest t}, DispatcherPath k rest t → ∀ visited : List Edge, tail = visited ++ rest →
      (monAt installed (pre ++ e :: visited)).session.phase = .creating kw keys →
      (monAt installed h).session.phase = .creating kw keys from walk path [] rfl initial
  intro k rest t edges
  induction edges with
  | nil =>
    intro visited split phase
    simpa [cut,split] using phase
  | @cons k d next es rest t step _ _ ih =>
    intro visited whole phase
    let x := Edge.mk k d next es
    let front := pre ++ e :: visited
    have split : h = front ++ x :: rest := by simpa [front,x,whole] using cut
    obtain ⟨_,arch⟩ := Sub.Pid1FdSources.inv_at inv split
    have sf := src_prefix src split
    have empty : outstandingChild front = none := by
      cases seen : outstandingChild front with
      | none => rfl
      | some tid =>
        have late := Files.outstanding_post arch seen
        change (monAt installed front).session.phase = _ at phase
        rw [phase] at late
        exact late.elim
    apply ih (visited ++ [x]) (by simp [whole,x])
    suffices keep : (monAt installed (front ++ [x])).session = (monAt installed front).session by
      change (monAt installed (pre ++ e :: (visited ++ [x]))).session.phase = _
      simpa [front] using (congrArg Session.phase keep).trans phase
    by_cases own : ∃ j, d = .run j ∧ Control.selected k
    · obtain ⟨j,rfl,on⟩ := own
      have silent := (Launch.pid1_run_noEmission (h := front) sf.machine on.1 step).2.2.2.2
      have same := congrArg Monitor.session silent
      exact same
    cases call : x.call with
    | none =>
      exact (idleFrame arch sf.machine empty step (fun j eq active => own ⟨j,eq,active⟩) call).session
    | some c =>
      have site {task entry} (found : k.external.task? pid1 = some task) (carried : Coverage.Carries task.phase entry) :
          (Pid1Prov.savedIssueContext entry).RIP.toNat = 0x4003c6 := by
        have measured := PhaseSrc.saved_row sf.machine found carried
        have census : Coverage.syscallRows.all (fun row => ReleasePC.reached row.1) = true := by decide +kernel
        obtain ⟨p,member,onp⟩ := stay visited x rest whole (Pid1Prov.savedIssueContext entry) (.inr ⟨task,entry,found,carried,rfl⟩)
          (List.all_eq_true.mp census ((Pid1Prov.savedIssueContext entry).RIP.toNat,(Engine.syscallNumber entry.context).toNat) measured)
        exact only_issue sf.machine found carried rfl member onp
      obtain ⟨on,ret,_⟩ := reply arch sf step (call_pid1 arch empty call) call (fun _ _ => site)
      have after := (Sub.Kept.after_edge (split ▸ inv.reached)).2
      rcases after with ⟨_,eq⟩ | ⟨z,post,ht,hz⟩
      · have pe := Sub.Kept.here_selected (eq ▸ on) here
        have bad := congrArg (fun c : Machine.ThreadContext => c.RIP.toNat) pe
        change ctx.RIP.toNat = s.RIP.toNat at bad
        rw [pc,eq,ret] at bad
        contradiction
      · have wh : tail = (visited ++ [x]) ++ z :: post := by simp [whole,ht,x]
        have afterOn : Control.selected z.before := hz ▸ on
        have exitPC : z.before.RIP = 0x4003c8 := hz ▸ ret
        obtain ⟨p,member,lo,hi,_⟩ := stay (visited ++ [x]) z post wh _ (here_capture afterOn)
          (by change ReleasePC.reached z.before.RIP.toNat = true; rw [exitPC]; decide +kernel)
        have avoid : ∀ p ∈ beforeReply.live ++ beforeReply.anchors, ¬ (p.lo ≤ 0x4003c8 ∧ 0x4003c8 ≤ p.hi) := by decide
        exact False.elim (avoid _ member ⟨by change p.lo ≤ z.before.RIP.toNat at lo; rwa [exitPC] at lo,
          by change z.before.RIP.toNat ≤ p.hi at hi; rwa [exitPC] at hi⟩)

/-- A nonnegative completion of this saved open advances the same keys to chunk zero. -/
theorem successful_phase {h s w d u es c ctx} (inv : Invariant installed h s w)
    (src : SourceFacts h s) (here : Here s ctx) (pc : ctx.RIP.toNat = 0x4003c6)
    (step : Engine.step P s d = .next u es) (pid : c.tid = pid1) (called : (Edge.mk s d u es).call = some c)
    (ok : 0 ≤ (u.regValue .rax).toInt) :
    ∃ kw keys, (monAt installed h).session.phase = .creating kw keys ∧
      (monAt installed (h ++ [⟨s,d,u,es⟩])).session.phase = .weights kw keys 0 := by
  obtain ⟨kw,keys,phase⟩ := pending_phase inv src here pc
  obtain ⟨_,_,empty,nr,flags,result,log⟩ := reply inv src step pid called (by
    intro task entry found held
    have eq := Here.unique (show Here s (Pid1Prov.savedIssueContext entry) from .inr ⟨_,_,found,held,rfl⟩) here
    rw [eq,pc])
  have idle : (monAt installed h).active = none := by
    cases active : (monAt installed h).active with
    | none => rfl
    | some j =>
      obtain ⟨q,_,valid⟩ := (Contracts.Attempt.monitor_inv installed (history h)).active j active
      change Contracts.Attempt.PhaseOk (monAt installed h).session.phase q at valid
      rw [phase] at valid
      exact valid.elim
  have session := (Receive.create_reply_fields (m := installed) (h := h) phase idle
    (inv.endpoint.memory.sendPending.creating phase) (by change es.filterMap _ = []; rw [empty]; rfl)
    (nsm_silent log) called pid nr flags result).1
  exact ⟨kw,keys,phase,by simpa [ok] using congrArg Session.phase session⟩

end ProvableZdr.Gate.Proof.QuietRest.ParentWire.Create
