import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.ChildSyscallSite
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.SiteImage

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay.Src
open Spec Spec.Gate ProvableZdr.Gate.FrameProofs LinuxUser LinuxUserPrelude LinuxUserProofs
open LinuxUserProofs.Generated LinuxUserProofs.EngineProjection

/-- The file and stdin observations to recover from the recorded history at the pending call. -/
def SiteResources (run : ChildRun) (j s : KernelState) : Prop :=
  ReplyFdTargets run j s ∧ Llama2c.pipeBytes j run.source = Llama2c.pipeBytes s soloPorts.source ∧
    j.external.pipeHasWriter run.source = s.external.pipeHasWriter soloPorts.source

/-- The standalone half of a pending site: the call facts at the selected task. -/
def SoloPendingAt (run : ChildRun) (s : KernelState) (e : SyscallEntry) : Prop :=
  ∀ st, s.external.current = some run.tid → s.external.task? run.tid = some st → st.phase = .syscall e →
    StartupCall.Pending s run.tid st e

theorem bareSite {run j s jt e}
    (joint : StartupCall.Pending j run.tid jt e) (solo : SoloPendingAt run s e)
    (saved : (s.external.task? run.tid).map Task.phase = some (.syscall e))
    (related : Rel (ChildExternal run.tid run.sink soloPorts.sink (LiveFiles run.tid 7)) Flags.none j s)
    (files : OpenAgree run.tid j.external s.external) (policy : ChildEngineEntry e) :
    ∃ st, ChildSyscallSite run j s jt st e := by
  obtain ⟨st, found, phase⟩ := Option.map_eq_some_iff.mp saved
  exact ⟨st, joint, solo st related.ext.soloSelected found phase, related, ⟨policy.allowed,policy.args⟩, files⟩

private theorem buildSite {run loaded j s jt e}
    (origin : ReplySiteOrigin run loaded j s) (resources : SiteResources run j s)
    (joint : StartupCall.Pending j run.tid jt e) (solo : SoloPendingAt run s e)
    (saved : (s.external.task? run.tid).map Task.phase = some (.syscall e))
    (related : Rel (ChildExternal run.tid run.sink soloPorts.sink (LiveFiles run.tid 7)) Flags.none j s)
    (files : OpenAgree run.tid j.external s.external) (policy : ChildEngineEntry e) :
    ∃ st, ChildSyscallSiteSrc run loaded j s jt st e := by
  obtain ⟨st, site⟩ := bareSite joint solo saved related files policy
  exact ⟨st, ⟨site, origin, resources.1, resources.2.1, resources.2.2⟩⟩

/-- Recover the joint pending context, the saved entry policy and the paired registers at the
actual source. Only the standalone return frame and the paired resources are additional inputs. -/
theorem siteOfSource_of_frames {h j w i q run joint b req weights loaded past s jt entry}
    (inv : Invariant installed h j w) (src : SourceFacts h j) (rec : Recorded h i q run joint)
    (cur : Current h i q run.tid) (launch : runqLaunch gateElf b req weights run loaded)
    (pre : ProjectionPrefix run joint loaded run.steps past s) (source : NextSource run past j s)
    (current : j.external.current = some run.tid) (found : j.external.task? run.tid = some jt)
    (phase : jt.phase = .syscall entry) (solo : SoloPendingAt run s entry)
    (resources : SiteResources run j s) : ∃ st, ChildSyscallSiteSrc run loaded j s jt st entry := by
  have live : jt.exitWork = none := by simp [Task.exitWork,phase]
  have image := currentImageAtSource inv src rec cur found live
  have lo := ((inv.endpoint.refined.attempts.processes i q rec.attempt).child run.tid rec.channels.1).1
  have child : run.tid ≠ pid1 := fun eq => Nat.ne_of_gt lo (congrArg Tid.val eq)
  obtain ⟨call, _, _, savedEq⟩ := pendingSyscall?_of current found phase
  have rule : ChildEngineEntry entry := savedEq ▸ (src.machine.childCalls.engine.pending _ child call image).1
  obtain ⟨_,procs⟩ := src.machine.procs
  have pending : StartupCall.Pending j run.tid jt entry :=
    ⟨current,found,phase,src.machine.seccomp _ _ found,currentEngineQuiet inv src rec cur found live image,
      src.machine.childCalls.refresh procs.tasks found,src.machine.pid1.noKvm⟩
  obtain ⟨saved,related,files⟩ := ChildMode.syscall_rel (saved := entry)
    (source.context jt found (.inr (.inr ⟨entry,phase⟩))) (by simp [found,phase])
  exact buildSite (.source ⟨h,w,i,q,joint,b,req,weights,past,inv,src,rec,cur,launch,pre,source⟩)
    resources pending solo saved related files rule

end ProvableZdr.Gate.Proof.Extra.EngineReplay.Src
