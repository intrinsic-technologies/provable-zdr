import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.KillLoadLive
import ProvableZdr.Gate.Proof.Machine.Quiet.Uncovered.KillCollectTarget

namespace ProvableZdr.Gate.Proof.QuietRest.ParentKill
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserPrelude LinuxUserProofs
open Sub.MTruncate Sub.Kept Sub.Pid1FdSources Sub.ChildReadEnds CallSetup Census

private def requestIngress : Row where
  anchors := [Span.at 0x4057d3]
  live := [Span.at 0x4057d6,⟨0x400400,0x400417,[0x4057d6]⟩]

set_option maxRecDepth 65536
set_option maxHeartbeats 4000000

private theorem ingressClosed : requestIngress.closed = true := by kept_closed requestIngress

private def incomingError : List Nat :=
  [0x4037e1,0x403805,0x403829,0x403857,0x40386e,0x40389d,0x4038e6,0x403965,0x40578f,0x405794]

def liveErrors : List Nat := [0x4037e1,0x403805,0x403829,0x403857,0x40386e]

/-- Recover the branch into request cleanup. A still-live child excludes all five
predecessors that execute after wait or outside the fork arm. -/
theorem request_error_origin {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (on : Control.selected s) (pc : s.RIP.toNat = 0x400417) :
    ∃ pre x post v i tid, h = pre ++ x :: post ∧ Invariant installed pre x.before v ∧
      Control.selected x.before ∧ x.decision = .run i ∧ x.before.RIP.toNat ∈ liveErrors ∧
      x.after.RIP.toNat = 0x4057d3 ∧ OnlyCalls [] (x :: post) ∧
      Live pre tid ∧ s.regValue .r14 = tidV tid := by
  obtain ⟨tid,live,word⟩ := request_live inv src on pc
  obtain ⟨p,listed,lo,hi,chain⟩ := region_before_failed_wait inv src live _ (here_capture on)
  have atPC : p.lo ≤ 0x400417 ∧ 0x400417 ≤ p.hi := by
    change p.lo ≤ s.RIP.toNat at lo
    change s.RIP.toNat ≤ p.hi at hi
    rw [pc] at lo hi
    exact ⟨lo,hi⟩
  have paths : ∀ p ∈ forkWaitSpans, p.lo ≤ 0x400417 → 0x400417 ≤ p.hi → [0x4057d6] <+: p.chain := by decide
  obtain ⟨base,e,_,tail,j,split,prior,run,sel,anchor,_,_,stays,_⟩ :=
    requestIngress.holds_regs_src ingressClosed (by simp [requestIngress]) rfl (by simp [requestIngress]) inv src
      _ (here_capture on) ⟨⟨0x400400,0x400417,[0x4057d6]⟩,by decide,
        by change _ ≤ s.RIP.toNat; rw [pc]; decide, Nat.le_of_eq pc,(paths _ listed atPC.1 atPC.2).trans chain⟩
  have ep : e.before.RIP.toNat = 0x4057d3 := by
    rcases anchor with ⟨_,span,mem,lo,hi,_⟩ | ⟨_,bad,_⟩
    · cases List.mem_singleton.mp mem
      exact Nat.le_antisymm hi lo
    · cases bad
  obtain ⟨pre,x,rest,i,cut,dec,selected,origin,shown,idle⟩ :=
    setter_own prior (src_at src split) sel (Q := incomingError) (by rw [ep]; decide +kernel) (by rw [ep]; decide)
  obtain ⟨v,before⟩ := inv_at prior cut
  have step := step_at prior cut
  rw [dec] at step
  have active := own_selected before selected step shown
  have cap := Option.some.inj ((Control.activeContext active.1 active.2).symm.trans shown)
  have landed : x.after.RIP.toNat = 0x4057d3 := (congrArg (fun cx : ThreadContext => cx.RIP.toNat) cap).trans ep
  have whole : h = pre ++ x :: (rest ++ e :: tail) := by simp [split,cut]
  have quiet : OnlyCalls [] (rest ++ e :: tail) := by
    intro y mem c hit pid
    rcases List.mem_append.mp mem with earlier | later
    · exact (Cut.visible_peer (idle _ earlier).1 c hit pid).elim
    · rcases List.mem_cons.mp later with rfl | end_
      · simp [Edge.call,run] at hit
      · exact calls_on_spans src split stays (by decide +kernel) y end_ c hit pid
  rw [whole] at live
  have beforeLive := live_quiet (by simp [Edge.call,dec]) (fun y mem c hit pid =>
    (List.not_mem_nil (quiet y mem c hit pid)).elim) live
  obtain ⟨r,listed,lo,hi,_⟩ := region_before_failed_wait before (src_at src whole) beforeLive _ (here_capture selected)
  have filter : ∀ n ∈ incomingError, ∀ r ∈ forkWaitSpans, r.lo ≤ n → n ≤ r.hi → n ∈ liveErrors := by decide
  refine ⟨pre,x,rest ++ e :: tail,v,i,tid,whole,before,selected,dec,filter _ origin _ listed lo hi,landed,?_,beforeLive,word⟩
  intro y mem
  rcases List.mem_cons.mp mem with rfl | tail
  · intro c hit
    simp [Edge.call,dec] at hit
  · exact quiet y tail

end ProvableZdr.Gate.Proof.QuietRest.ParentKill
