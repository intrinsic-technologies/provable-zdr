import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.ChildSyscallSite
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.OpenTreeSource
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.OpenGrowReply
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.OpenNofile

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay.Src
open Spec Spec.Gate ProvableZdr.Gate.FrameProofs LinuxUser LinuxUserPrelude LinuxUserProofs
open LinuxUser.Syscalls LinuxUser.Syscalls.Files LinuxUserProofs.EngineProjection LinuxUserProofs.VM

/-- Both descriptor reservations consult the same soft limit, even if the table IDs differ. -/
theorem openLimitsAt {run j s jt st e jr sr} (site : ChildSyscallSite run j s jt st e)
    (jreads : OpenReads j.external jr) (sreads : OpenReads s.external sr) : jr.descriptorLimit = sr.descriptorLimit := by
  obtain ⟨_,jp,atJ,jproc,jlim,jspace,_⟩ := jreads.read
  obtain ⟨_,sp,atS,sproc,slim,sspace,_⟩ := sreads.read
  have jtAt : j.external.currentTask? = some jt := by simp [KernelData.currentTask?,site.joint.current,site.joint.found]
  have stAt : s.external.currentTask? = some st := by simp [KernelData.currentTask?,site.solo.current,site.solo.found]
  simp only [KernelData.currentSpace?,KernelData.currentProcess?,jtAt,stAt,Option.bind_some] at jspace sspace jproc sproc
  have resource := (site.related.ext.extra.repair.selected _ _ _ _ site.joint.found site.solo.found jspace sspace).2.2.2
  simp only [KernelData.limits?,jproc,sproc,Option.map_some,Option.getD_some] at resource
  have both : Open.nofileLimit jp = Open.nofileLimit sp := by simp only [Open.nofileLimit,resource]
  exact Option.some.inj (jlim.symm.trans ((congrArg Recorded.toOption both).trans slim))

/-- Every joint H0 open has actual kernel resources and the deployment's limit of five. -/
theorem jointOpenRows {run loaded j s jt st e} (site : ChildSyscallSiteSrc run loaded j s jt st e) :
    ∃ r, OpenReads j.external r ∧ r.descriptorLimit = Llama2c.nofileLimit := by
  obtain ⟨_,facts⟩ := siteJointProcs site
  have live : jt.holdsResources = true := by simp [Task.holdsResources,Task.exitWork,site.joint.phase]
  obtain ⟨⟨p,proc⟩,⟨sp,space⟩,⟨ft,files⟩,⟨fs,context⟩⟩ := KernelFrame.task_resources facts.tasks site.joint.found live
  let r : Open.Resources := ⟨sp,ft,fs,jt.credentials,jt.fileTable,Llama2c.nofileLimit,j.external.descriptorCeilingNat⟩
  have cur : j.external.currentTask? = some jt := by simp [KernelData.currentTask?,site.joint.current,site.joint.found]
  refine ⟨r,⟨jt,p,cur,?_,?_,?_,?_,?_,rfl⟩,rfl⟩
  · simpa only [KernelData.currentProcess?,cur,Option.bind_some] using proc
  · rw [siteOpenNofile site proc]; rfl
  · simpa only [KernelData.currentSpace?,cur,Option.bind_some] using space
  · simpa only [KernelData.currentFileTable?,cur,Option.bind_some] using files
  · simpa only [KernelData.currentFsContext?,cur,Option.bind_some] using context

/-- Remaining pre-call kernel facts after deriving the joint resources, both file trees, the
joint path and agreement of the descriptor limits. No fact of either machine's memory past the
path: a path check that reaches the stack window is paired by `openReplyGrowing`. -/
structure OpenKernelAt (j s : KernelState) (raw : RawArguments) where
  solo : Open.Resources
  soloRows : OpenReads s.external solo
  soloHost : s.external.hostFacts.fileIdentitiesMapped = .known true
  leases : ∀ n : EngineOpenName, Open.writersExcludeLeases s.external n.file = false

/-- The open-growth site at a reached open: the joint resources and limit, the file trees of the
named file on both machines, the host facts, the occupied slots, the solo writers and the joint
path bytes. -/
theorem openResourcesAtSite {b req weights run loaded j s jt st e past}
    (launch : runqLaunch gateElf b req weights run loaded) (safe : Llama2c.PrefixConfined engineElf)
    (site : ChildSyscallSiteSrc run loaded j s jt st e)
    (hist : AdmittedEdges loaded past s) (live : ∀ x ∈ past, Ladder.exitStatus? x.events = none)
    (path : Llama2c.OpenPathOk j (Engine.syscallArguments e.context).arg1)
    (rows : OpenKernelAt j s (Engine.syscallArguments e.context)) («slots» : OpenSlotsAgree run.tid j s) :
    Nonempty (OpenGrowSite j.external s.external (Engine.syscallArguments e.context).arg1) := by
  obtain ⟨joint,jointRows,limit⟩ := jointOpenRows site
  obtain ⟨a,atA,which⟩ := path
  obtain ⟨n,letter,nonzero,bytes,literal⟩ : ∃ (n : EngineOpenName) (letter : UInt8), letter ≠ 0 ∧
      n.bytes = [47,letter] ∧
      (a.readPrefix j.external.backing .read (Engine.syscallArguments e.context).arg1.toNat 3).bytes =
        [47,letter,0] := by
    rcases which with model | tokenizer
    · exact ⟨.model,109,by decide,rfl,model.trans (by decide +kernel)⟩
    · exact ⟨.tokenizer,116,by decide,rfl,tokenizer.trans (by decide +kernel)⟩
  obtain ⟨⟨jtree⟩,⟨stree⟩⟩ := siteOpenTrees launch safe site hist live n
  have jcur : j.external.currentTask? = some jt := by
    simp [KernelData.currentTask?,site.joint.current,site.joint.found]
  have scur : s.external.currentTask? = some st := by
    simp [KernelData.currentTask?,site.solo.current,site.solo.found]
  obtain ⟨ja,_⟩ := jointRows.tableAt jcur
  obtain ⟨sb,_⟩ := rows.soloRows.tableAt scur
  exact ⟨⟨n,letter,nonzero,bytes,joint,rows.solo,jointRows,rows.soloRows,jtree,stree,siteOpenHost site.origin,
    rows.soloHost,openLimitsAt site.toChildSyscallSite jointRows rows.soloRows,Nat.le_of_eq limit,
    «slots» site.joint.found site.solo.found ja sb,rows.leases n,⟨a,atA,literal⟩⟩⟩

/-- Given standalone entry coverage, the H0 inputs to this open handler only concern resource
lookup, host identity mapping and solo file writers. The path check may grow a stack on either
machine; `openReplyGrowing` pairs every growth. -/
theorem openHandlerOfKernel {b req weights run loaded} (launch : runqLaunch gateElf b req weights run loaded)
    (safe : Llama2c.PrefixConfined engineElf) (ready : Sub.GenModel.EngineUserReady) (policy : SavedEntryPolicy)
    (rows : ∀ {j s jt st e past}, ChildSyscallSiteSrc run loaded j s jt st e →
      (Engine.syscallNumber e.context).toNat = Llama2c.SYS_open → AdmittedEdges loaded past s →
      (∀ x ∈ past, Ladder.exitStatus? x.events = none) → Nonempty (OpenKernelAt j s (Engine.syscallArguments e.context))) :
    LiveReplyHandler run loaded Llama2c.SYS_open := by
  intro j s jt st e answers finish events past bare extra nr hist live actual
  have site := extra.toSite bare
  obtain ⟨kernel⟩ := rows site nr hist live
  have allowed := (coveredOpenPaths policy launch bare nr hist live).1
  obtain ⟨h⟩ := openResourcesAtSite launch safe site hist live allowed kernel extra.openSlots
  exact openReplyGrowing launch ready (safe _ _ _ _ _ _ _ _ launch.2.1) hist live bare nr h actual

end ProvableZdr.Gate.Proof.Extra.EngineReplay.Src
