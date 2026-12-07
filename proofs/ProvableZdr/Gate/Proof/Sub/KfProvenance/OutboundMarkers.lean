import ProvableZdr.Gate.Proof.Sub.KfProvenance.WeightsMarker
import ProvableZdr.Gate.Proof.Sub.MTruncate.ReqEntryArrival
import ProvableZdr.Gate.Proof.Sub.Pid1Entries.SendReplyRow
import ProvableZdr.Gate.Proof.Files.ForkHistory
import ProvableZdr.Gate.Proof.Sub.Pid1Entries.ReadyArms
import ProvableZdr.Gate.Proof.Sub.Pid1FdSources.AfterAnchor

namespace ProvableZdr.Gate.Proof.Sub.KfProvenance
open Spec Spec.Gate LinuxUser LinuxUser.Machine Sub.Kept Pid1Entries

/-- The launch header follows a REQ/END record whose receiving phase was READY.
All subsequent session phases stay past the model-writing stage. -/
theorem launch_marker_post {h s w} (inv : Invariant installed h s w) (src : SourceFacts h s)
    (on : Control.selected s) (pc : s.RIP.toNat = 0x400eb5) :
    Files.PostLaunch (monAt installed h).session.phase := by
  have site : ∃ p ∈ State.sendReply.live, onSpan h (ThreadContext.capture s) p :=
    ⟨⟨0x400e90,0x400fa9,[]⟩,List.mem_cons_self,by change 0x400e90 ≤ s.RIP.toNat; omega,
      by change s.RIP.toNat ≤ 0x400fa9; omega,List.nil_prefix⟩
  obtain ⟨g,e,_,tail,_,cut,prior,_,active,anchor,_⟩ := Row.holds_regs_src State.sendReply
    State.sendReply_closed (fun _ m => nomatch m) rfl (fun _ m => nomatch m)
    inv src _ (here_capture on) site
  rcases anchor with ⟨_,p,mem,lo,hi,_⟩ | ⟨_,bad,_⟩
  · obtain rfl : p = Span.at 0x400e89 := List.mem_singleton.mp mem
    have ip : e.before.RIP.toNat = 0x400e89 := Nat.le_antisymm hi lo
    have vis := (FrameBoundary.trace prior (fun split =>
      ⟨Kept.parts_of_src (Kept.src_prefix (Kept.src_prefix src cut) split),
       (Kept.src_prefix (Kept.src_prefix src cut) split).extra.session⟩)).live active
    unfold Vis at vis
    rw [ip,show locTable.lookup 0x400e89 = some .request from by decide] at vis
    obtain ⟨_,_,_,h0,s0,w0,_,since,_,_,_,_,state⟩ := vis.1
    have state0 := (since.static 0x5510e0 (.inr ⟨by decide,by decide⟩)).symm.trans state
    obtain ⟨keys,index,ready,_⟩ := Sub.MTruncate.ReqEntry.record_ready since.record state0
    obtain ⟨rest,record,_⟩ := since.tail
    rw [cut,record,List.append_assoc]
    exact Files.post_launch_append installed h0 _ (by rw [ready]; trivial)
  · cases bad

open Pid1FdSources

/-- Before the READY dispatch leaves its prologue, every saved or running context
carries the measured instruction position and the READY tag at that position. -/
private def ReadyPrefix (s : KernelState) : Prop :=
  ∀ ctx, Here s ctx → ∃ j : Fin 21, ctx.RIP = readyPrepPC j ∧ readyCtxTag j ctx

private theorem ready_prefix_step {h s w d u es} (inv : Invariant installed h s w)
    (src : SourceFacts h s) (initial : ReadyPrefix s) (step : Engine.step P s d = .next u es)
    (away : Control.selected s → s.RIP.toNat ≠ 0x4012ad) : ReadyPrefix u := by
  intro ctx here
  by_cases own : ∃ i, d = .run i ∧ Control.selected s
  · obtain ⟨i,rfl,active⟩ := own
    obtain ⟨j,pc,tag⟩ := initial _ (here_capture active)
    change s.RIP = readyPrepPC j at pc
    have below : j.val < 20 := by
      apply Classical.byContradiction
      intro other
      have last : j.val = 20 := by omega
      exact away active (by rw [pc]; change (readyPrepPC j.val).toNat = _; rw [last]; rfl)
    obtain ⟨selected,ip,state⟩ := ready_prep_step ⟨j.val,by omega⟩ inv active pc (tag s rfl) step
    obtain rfl := Here.unique here (here_capture selected)
    exact ⟨⟨j.val+1,by omega⟩,ip,fun t eq => readyTag_of_context eq state⟩
  · obtain ⟨frame,_⟩ := Census.nonPid1Frame_step Sub.Pid1Stack.handlers inv src.machine step
      (fun i run active => own ⟨i,run,active⟩)
    rcases here with shown | ⟨task,entry,found,carries,rfl⟩
    · rcases frame.visible ctx shown with old | ⟨task,entry,_,found,carries,rfl⟩
      · exact initial _ (.inl old)
      · obtain ⟨j,atPC,_⟩ := initial _ (.inr ⟨task,entry,found,carries,rfl⟩)
        obtain ⟨pc,rip,regs,_⟩ := Sub.Pid1Stack.measured_of_carries src.machine found carries
        have saved : (Pid1Prov.savedIssueContext entry).RIP = pc := by
          change entry.returnPoint.rip - 2 = pc
          rw [rip]; exact BitVec.add_sub_cancel _ _
        have sys := regs.site
        rw [← saved,atPC] at sys
        exact ((by decide +kernel : ∀ n : Fin 21, readyPrepPC n ∉ CallSetup.syscallPCs) j sys).elim
    · obtain ⟨prev,was,held⟩ := frame.carries task entry found carries
      exact initial _ (.inr ⟨prev,entry,was,held,rfl⟩)

/-- The READY marker dispatches tag 0x85 through the outbound branch. Any later
visit to the model's counter load has passed through that branch. -/
theorem ready_marker_crossing_at_load {h s w pre e tail} (inv : Invariant installed h s w)
    (src : SourceFacts h s) (cut : h = pre ++ e :: tail) (marker : Control.selected e.before)
    (pc : e.before.RIP.toNat = 0x400e30) (on : Control.selected s) (load : s.RIP = 0x40320e ∨ s.RIP = 0x403115) :
    ∃ x ∈ e :: tail, Control.selected x.before ∧ x.before.RIP.toNat = 0x4012ad := by
  apply Classical.byContradiction
  intro absent
  have away : ∀ x ∈ e :: tail, Control.selected x.before → x.before.RIP.toNat ≠ 0x4012ad :=
    fun x mem active ip => absent ⟨x,mem,active,ip⟩
  have start : ReadyPrefix e.before := by
    intro ctx here
    obtain rfl := Here.unique here (here_capture marker)
    exact ⟨0,BitVec.eq_of_toNat_eq pc,fun _ _ => True.intro⟩
  obtain ⟨_,prior⟩ := inv_at inv cut
  have first := ready_prefix_step prior (src_at src cut) start (step_at inv cut) (away e List.mem_cons_self)
  have finish : ReadyPrefix s := by
    apply after_anchor (C := fun _ t => ReadyPrefix t) inv cut first
    intro p x t split old
    have atX : h = (pre ++ e :: p) ++ x :: t := by simp [cut,split]
    obtain ⟨_,atInv⟩ := inv_at inv atX
    exact ready_prefix_step atInv (src_at src atX) old (step_at inv atX)
      (away x (List.mem_cons_of_mem _ (split ▸ List.mem_append_right _ List.mem_cons_self)))
  obtain ⟨n,ip,_⟩ := finish _ (here_capture on)
  rcases load with last | first
  · exact (by decide +kernel : ∀ j : Fin 21, readyPrepPC j ≠ 0x40320e) n (ip.symm.trans last)
  · exact (by decide +kernel : ∀ j : Fin 21, readyPrepPC j ≠ 0x403115) n (ip.symm.trans first)

end ProvableZdr.Gate.Proof.Sub.KfProvenance
