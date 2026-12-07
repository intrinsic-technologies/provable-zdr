import ProvableZdr.Gate.Proof.Sub.ChildSetup.RenderStage
import ProvableZdr.Gate.Proof.Sub.Kept.PhaseSrc
import ProvableZdr.Gate.Contracts.Launch.ParentSilent

namespace ProvableZdr.Gate.Proof.Sub.ChildSetup
open Spec Spec.Gate LinuxUser LinuxUser.Machine CryptoBridge CallSetup Census Sub.Kept Launch

/-- A pending pipe2 or close, a returned write, or either exit from preparation. -/
def writeExits : List Nat := [0x400115,0x400232,0x400170,0x405df7,0x405e01,0x4036db]

def BeforeWriteReply (s : KernelState) : Prop :=
  ∀ ctx, Here s ctx → ctx.RIP.toNat ∉ writeExits

private theorem savedHere {s : KernelState} (c : KernelData.PendingSyscall s.external pid1) :
    Here s (Pid1Prov.savedIssueContext c.entry) := by
  obtain ⟨_, found, phase⟩ := pendingSyscall_lookup c
  exact .inr ⟨c.task,c.entry,found,.inl phase,rfl⟩

private theorem soloOrWrite {h s} (stage : PrepStage h s) (inside : BeforeWriteReply s) :
    Solo pid1 s ∨ ∃ input fd count, PipesState h 3 input ∧ PendingPipeWrite input fd count s := by
  cases stage with
  | inWritePending _ ex => exact .inr ex
  | inClosePending _ ex =>
    obtain ⟨_,_,_,p⟩ := ex
    obtain ⟨c,_,_,_,rip,_⟩ := p.call
    apply False.elim (inside _ (savedHere c) _)
    change (BitVec.sub c.entry.returnPoint.rip 2).toNat ∈ writeExits
    rw [rip]; decide
  | pipes st =>
    cases st <;> first | exact .inl ‹Solo pid1 s› | skip
    case inPipe2Pending _ _ p _ =>
      obtain ⟨c,_,_,_,_,rip,_⟩ := p.call
      apply False.elim (inside _ (savedHere c) _)
      change (BitVec.sub c.entry.returnPoint.rip 2).toNat ∈ writeExits
      rw [rip]; decide
  | format st => cases st with | f1 st => exact .inl st.solo | f2 st => exact .inl st.solo
  | writeSetup st | postWrite _ st | wipeClose _ st | toClock st => exact .inl st.solo
  | _ => exact .inl ‹Solo pid1 s›

private theorem active_step {pre s w d u es v}
    (inv : Invariant installed pre s w) (source : SourceFacts pre s)
    (after : Invariant installed (pre ++ [⟨s,d,u,es⟩]) u v) (stage : PrepStage pre s)
    (inside : BeforeWriteReply s) (next : BeforeWriteReply u) (step : Engine.step P s d = .next u es) :
    (monAt installed (pre ++ [⟨s,d,u,es⟩])).active = (monAt installed pre).active := by
  rcases soloOrWrite stage inside with solo | ⟨input,fd,count,ps,pend⟩
  · by_cases run : ∃ i, d = .run i
    · obtain ⟨i,rfl⟩ := run
      rw [(pid1_run_noEmission (h := pre) source.machine solo.current step).2.2.2.2]
    · obtain ⟨qv,nc,_⟩ := nonrun_solo_silent_prep source.machine solo (fun i eq => run ⟨i,eq⟩) step
      rw [monAt_snoc_silent nc (nsm_silent (e := ⟨s,d,u,es⟩) qv.nsm) after.endpoint.monitor]
  · by_cases reply : ∃ a, d = .reply a
    · obtain ⟨a,rfl⟩ := reply
      obtain ⟨keys,idx,q,phase,attempt,_,_,three⟩ := ps
      obtain ⟨solo,rip,_⟩ := pipe_write_reply_step inv source.machine after phase attempt (three rfl).2 pend step
      apply False.elim (next _ (here_capture (selected_of_solo_prep solo)) _)
      change u.RIP.toNat ∈ writeExits
      rw [rip]; decide
    · obtain ⟨c,_⟩ := pend.call
      obtain ⟨qv,nc,_⟩ := pending_nonreply_silent_prep source.machine c.selected (Option.get_mem c.present)
        (Cleanup.phase_of_pending c) pend.zombies (fun a eq => reply ⟨a,eq⟩) step
      rw [monAt_snoc_silent nc (nsm_silent (e := ⟨s,d,u,es⟩) qv.nsm) after.endpoint.monitor]

/-- The active attempt is constant from the final formatter increment to the pending write. -/
theorem activeThroughWrite {h t w} (inv : Invariant installed h t w) (src : SourceFacts h t)
    {pre s tail} (path : DispatcherPath s tail t) (split : h = pre ++ tail)
    (stage : PrepStage pre s) (last : BeforeWriteReply t)
    (inside : ∀ e ∈ tail, BeforeWriteReply e.before) :
    (monAt installed h).active = (monAt installed pre).active := by
  induction path generalizing pre with
  | nil => simp [split]
  | @cons s d u es tail t step _ path ih =>
    let e : Edge := ⟨s,d,u,es⟩
    have cut : h = pre ++ e :: tail := split
    have source := src_prefix src cut
    obtain ⟨_, old⟩ := inv.prefix pre.length e (by simp [cut])
    rw [cut,List.take_left] at old
    obtain ⟨v,after⟩ := PhaseSrc.after_inv inv cut
    have ok : BeforeWriteReply u := by
      cases path with | nil => exact last | cons => exact inside _ (List.mem_cons_of_mem _ List.mem_cons_self)
    have mi : MachineInv u := by
      cases path with
      | nil => exact src.machine
      | cons => exact (src_prefix src (pre := pre ++ [e]) (by simpa [List.append_assoc] using cut)).machine
    have next : PrepStage (pre ++ [e]) u := by
      rcases prepStage_step old source.machine after mi stage step with st | ⟨_,sel,exit⟩ | ⟨solo,_,rip,_⟩
      · exact st
      · apply False.elim (ok _ (here_capture sel) _)
        change u.RIP.toNat ∈ writeExits
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at exit
        rcases exit with p | p <;> rw [p] <;> decide
      · apply False.elim (ok _ (here_capture (selected_of_solo_prep solo)) _)
        change u.RIP.toNat ∈ writeExits
        rw [rip]; decide
    have split' : h = (pre ++ [e]) ++ tail := by simpa only [List.append_assoc, List.singleton_append] using cut
    exact (ih inv src split' next last (fun x m => inside x (List.mem_cons_of_mem _ m))).trans
      (active_step old source after stage (inside _ List.mem_cons_self) ok step)

end ProvableZdr.Gate.Proof.Sub.ChildSetup
