import ProvableZdr.Gate.Proof.Sub.Pid1Table.CloseSites
import ProvableZdr.Gate.Proof.Sub.MTruncate.SlotRows

namespace ProvableZdr.Gate.Proof.Sub.Pid1Table
open Spec Spec.Gate LinuxUser LinuxUser.Machine CallSetup Census Census.Prov
open Sub.Kept Sub.Pid1FdSources Sub.Pid1OpenSites

/-- The boot-to-activation path followed by the main-loop backward closure.
Cleanup's truncate and stop callers have no edge back to this region. -/
private def toWeights : Row where
  anchors := [Span.at 0x400000]
  live := Sub.MTruncate.bootRow.live ++ [⟨0x400b4b,0x400b56,[]⟩] ++ Sub.MTruncate.armPath.live

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem toWeights_closed : toWeights.closed = true := by
  apply Row.closed_of_live
  · decide +kernel
  · decide +kernel
  · simp only [toWeights,Sub.MTruncate.bootRow,Sub.MTruncate.armPath,List.cons_append,List.nil_append]
    kept_spans

/-- Call sites which remain after imposing the eventual WEIGHTS load. -/
def preWeightsCloses : List Nat :=
  [0x400a6c,0x4005cb,0x4004c7,0x4032ad,0x403409,0x4037d9,0x4037fd,0x403821,0x403a28]

private theorem row_callers : (toWeights.live ++ toWeights.anchors).all (fun p =>
    !p.has 0x400232 || preWeightsCloses.any (fun caller => decide ([caller] <+: p.chain))) = true := by decide +kernel

private theorem unmoved_at_entry {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (on : Control.selected s) (ip : s.RIP.toNat = 0x400000) : Unmoved (ThreadContext.capture s) h := by
  rcases lastSet inv src _ (Control.activeContext on.1 on.2) with still | ⟨pre,x,tail,cut,set,how,_⟩
  · exact still
  · exfalso
    obtain ⟨_,prior⟩ := inv_at inv cut
    have old := src_at src cut
    have step := step_at inv cut
    by_cases own : OwnRun x
    · obtain ⟨j,dx,sel⟩ := own
      exact own_not_entry prior (Pid1FdSources.parts_of_src old) sel (dx ▸ step) set ip
    · obtain ⟨frame,_⟩ := nonPid1Frame_step Sub.Pid1Stack.handlers prior old.machine step
        (fun i eq sel => own ⟨i,eq,sel⟩)
      rcases frame.visible _ set with prev | ⟨task,entry,v,found,carries,eq⟩
      · exact (how.resolve_left own) prev
      · exact complete_not_entry old.machine found carries v (by rw [← eq]; exact ip)

/-- Compare the actual occurrences of two edges, including repetitions of equal edge values. -/
theorem compare_history_cuts {α : Type _} {a b c d : List α} {x y : α}
    (eq : a ++ x :: c = b ++ y :: d) :
    (∃ m, c = m ++ y :: d ∧ b = a ++ x :: m) ∨ (a = b ∧ x = y ∧ c = d) ∨
      (∃ m, d = m ++ x :: c ∧ a = b ++ y :: m) := by
  rcases List.append_eq_append_iff.mp eq with ⟨a', hb, hc⟩ | ⟨c', ha, hd⟩
  · cases a' with
    | nil =>
      simp only [List.append_nil, List.nil_append, List.cons.injEq] at hb hc
      exact .inr (.inl ⟨hb.symm, hc.1, hc.2⟩)
    | cons z zs =>
      simp only [List.cons_append, List.cons.injEq] at hc
      obtain ⟨rfl, rfl⟩ := hc
      exact .inl ⟨zs, rfl, hb⟩
  · cases c' with
    | nil =>
      simp only [List.append_nil, List.nil_append, List.cons.injEq] at ha hd
      exact .inr (.inl ⟨ha, hd.1.symm, hd.2.symm⟩)
    | cons z zs =>
      simp only [List.cons_append, List.cons.injEq] at hd
      obtain ⟨rfl, rfl⟩ := hd
      exact .inr (.inr ⟨zs, rfl, ha⟩)

theorem close_before_weights_at {h s w x n pre tail} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (on : Control.selected s) (pc : s.RIP = 0x4031cb) (cut : h = pre ++ x :: tail) (close : ClosedSlot n x) :
    ∃ caller ∈ preWeightsCloses, [caller] <+: callSites pre := by
  have site : ∃ p ∈ toWeights.live, onSpan h (ThreadContext.capture s) p :=
    ⟨⟨0x40133a,0x40443f,[]⟩,by decide,by change _ ≤ s.RIP.toNat; rw [pc]; decide,
      by change s.RIP.toNat ≤ _; rw [pc]; decide,List.nil_prefix⟩
  obtain ⟨g,a,_,rest,i,split,first,dec,sel,anchor,_,_,stays,_⟩ :=
    Row.holds_of_regs toWeights toWeights_closed (by simp [toWeights]) rfl (by simp [toWeights])
      inv (Pid1FdSources.parts_of_src src) (fun cut => Pid1FdSources.parts_of_src (src_at src cut))
      _ (here_capture on) site
  rcases anchor with ⟨_,p,pm,lo,hi,_⟩ | ⟨_,bad,_⟩
  · obtain rfl := List.mem_singleton.mp pm
    have firstPc : a.before.RIP.toNat = 0x400000 := Nat.le_antisymm hi lo
    obtain ⟨_,ix⟩ := inv_at inv cut
    obtain ⟨_,reply,call,_,_,ip,_,_⟩ := close_site_of_event ix (src_at src cut) close
    rcases compare_history_cuts (cut.symm.trans split) with ⟨m,_,gEq⟩ | ⟨_,same,_⟩ | ⟨m,restEq,preEq⟩
    · have before : x ∈ g := gEq ▸ List.mem_append_right _ List.mem_cons_self
      have shown := (unmoved_at_entry first (src_at src split) sel firstPc x before).1
      have eq := Here.unique (here_pending call) (.inl shown)
      have rip := congrArg (fun c : ThreadContext => c.RIP.toNat) eq
      change (Pid1Prov.savedIssueContext call.entry).RIP.toNat = a.before.RIP.toNat at rip
      rw [ip,firstPc] at rip
      contradiction
    · subst same
      rw [dec] at reply
      contradiction
    · subst preEq
      obtain ⟨p,pm,atPC⟩ := stays m x tail restEq _ (here_pending call) (by rw [ip]; decide +kernel)
      have has := has_of_on atPC
      rw [ip] at has
      change p.has 0x400232 = true at has
      have which := List.all_eq_true.mp row_callers _ pm
      change (!p.has 0x400232 || preWeightsCloses.any (fun c => decide ([c] <+: p.chain))) = true at which
      rw [has] at which
      obtain ⟨c,hit,pr⟩ := List.any_eq_true.mp (show preWeightsCloses.any _ = true from which)
      exact ⟨c,hit,(of_decide_eq_true pr).trans atPC.2.2⟩
  · cases bad

end ProvableZdr.Gate.Proof.Sub.Pid1Table
