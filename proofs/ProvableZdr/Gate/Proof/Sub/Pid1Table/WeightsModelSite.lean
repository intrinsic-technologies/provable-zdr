import ProvableZdr.Gate.Proof.Sub.Pid1Table.WeightsPipeCloses
import ProvableZdr.Gate.Proof.Sub.Pid1Table.WeightsPriorCloses
import ProvableZdr.Gate.Proof.Sub.Pid1Table.WeightsRecord
import ProvableZdr.Gate.Proof.Sub.Pid1Table.BootCloses

namespace ProvableZdr.Gate.Proof.Sub.Pid1Table
open Spec Spec.Gate LinuxUser LinuxUser.Machine LinuxUserPrelude
open CallSetup Census Sub.Pid1FdSources Sub.Pid1OpenSites Sub.Kept

/-- Any successful close before the fd load precedes the read-frame record
which witnessed WEIGHTS, even when the same edge value occurs elsewhere. -/
theorem prelaunch_at_earlier_close (spill : SlotCalls.OutputSpill) {h s w pre x tail n}
    (inv : Invariant installed h s w) (src : SourceFacts h s) (on : Control.selected s)
    (pc : s.RIP = 0x4031cb) (cut : h = pre ++ x :: tail) (event : ClosedSlot n x) :
    ¬ Files.PostLaunch (monAt installed pre).session.phase := by
  obtain ⟨g,e,rest,v,i,kw,keys,j,recCut,_,_,dec,_,_,ph,quiet⟩ := weights_record_origin spill inv src on pc
  rcases compare_history_cuts (cut.symm.trans recCut) with ⟨m,_,same⟩ | ⟨_,same,_⟩ | ⟨m,inside,_⟩
  · intro late
    have post := Files.post_launch_append installed pre (x :: m) late
    rw [← same,ph] at post
    exact post
  · subst same
    obtain ⟨_,seen,_⟩ := event
    simp [Edge.call,dec] at seen
  · have mem : x ∈ rest := inside ▸ List.mem_append_right _ List.mem_cons_self
    exact (quiet x mem n event).elim

/-- Of the twelve PID-1 close callers, only the model-word caller can
successfully close fd 2 before this WEIGHTS load. -/
theorem close_two_before_weights_model_site_of_agreement (agree : SourceAgreement) (bss : BssFdStepSrc)
    (spill : SlotCalls.OutputSpill) {h s w pre x tail}
    (inv : Invariant installed h s w) (src : SourceFacts h s) (on : Control.selected s)
    (pc : s.RIP = 0x4031cb) (cut : h = pre ++ x :: tail) (event : ClosedSlot 2 x) :
    [0x4032ad] <+: callSites pre := by
  obtain ⟨caller,hit,chain⟩ := close_before_weights_at inv src on pc cut event
  obtain ⟨_,prior⟩ := inv_at inv cut
  have old := src_at src cut
  have step := step_at inv cut
  have early := prelaunch_at_earlier_close spill inv src on pc cut event
  have classes : ∀ c ∈ preWeightsCloses, c = 0x400a6c ∨ c = 0x4005cb ∨ c = 0x4032ad ∨
      ∃ word ∈ pipeCloseSites, word.caller = c := by decide +kernel
  rcases classes _ hit with boot | heartbeat | rfl | ⟨word,mem,rfl⟩
  · exact (close_two_not_boot_of_agreement agree prior old step event (.inl boot) chain).elim
  · exact (close_two_not_boot_of_agreement agree prior old step event (.inr heartbeat) chain).elim
  · exact chain
  · obtain ⟨_,_,ref,_,_,ip,fd,_⟩ := close_site_of_event prior old event
    exact (prelaunch_pipe_close_ne_two_of_agreement agree bss prior old early (here_pending ref)
      (congrArg BitVec.toNat ip) word mem chain fd).elim

end ProvableZdr.Gate.Proof.Sub.Pid1Table
