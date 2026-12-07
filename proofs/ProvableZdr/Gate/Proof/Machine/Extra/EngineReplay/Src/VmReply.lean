import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.ReturnEvent
import ProvableZdr.Gate.TraceProofs.ChildReplyHandlers

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay.Src
open Spec Spec.Gate ProvableZdr.Gate.FrameProofs LinuxUser LinuxUserProofs LinuxUserProofs.VM
open LinuxUserProofs.EngineProjection LinuxUserProofs.Generated

theorem pendingTask {k : KernelState} {tid t e} (p : StartupCall.Pending k tid t e) :
    k.external.currentTask? = some t := by simp [KernelData.currentTask?,p.current,p.found]

theorem vmRows {run j s jt st e} (site : ChildSyscallSite run j s jt st e) :
    ∃ rho, j.external.currentSpace? = some (LinuxUserProofs.Memory.space j.external) ∧
      s.external.currentSpace? = some (LinuxUserProofs.Memory.space s.external) ∧
      ChildSpace rho (LinuxUserProofs.Memory.space j.external) (LinuxUserProofs.Memory.space s.external)
        j.external.backing s.external.backing := by
  obtain ⟨a,b,rho,ja,sb,h⟩ := site.related.ext.pages
  simpa only [LinuxUserProofs.Memory.space,ja,sb,Option.getD_some] using
    (show ∃ r, some a = some a ∧ some b = some b ∧ ChildSpace r a b j.external.backing s.external.backing
      from ⟨rho,rfl,rfl,h⟩)

theorem selectedSpaceRow {k : KernelData} {t : Task} {a : AddressSpace}
    (task : k.currentTask? = some t) (vm : k.currentSpace? = some a) : k.space? t.space = some a := by
  simpa only [KernelData.currentSpace?,task,Option.bind_some] using vm

theorem vmIdentity {run j s jt st e} (site : ChildSyscallSite run j s jt st e) :
    SpaceUpdatePair j.external s.external jt.space st.space j.external s.external := by
  obtain ⟨r,ja,sb,h⟩ := vmRows site
  have jr := selectedSpaceRow (pendingTask site.joint) ja
  have sr := selectedSpaceRow (pendingTask site.solo) sb
  have resources := site.related.ext.extra.repair.selected jt st _ _ site.joint.found site.solo.found jr sr
  exact ⟨rfl,rfl,_,_,r,jr,sr,h,resources.2.1,resources.2.2.1⟩

/-- Complete a paired virtual-memory edit, using the admitted solo return for readiness. -/
theorem vmReply {b req weights run loaded j s jt st e past answers finish events u v value}
    (launch : runqLaunch gateElf b req weights run loaded) (safe : Llama2c.PrefixSafe loaded run.tid soloPorts)
    (ready : Sub.GenModel.EngineUserReady) (site : ChildSyscallSite run j s jt st e)
    (hist : AdmittedEdges loaded past s) (live : ∀ x ∈ past, Ladder.exitStatus? x.events = none)
    (joint : Syscalls.execute j.external (e.context.get .rax &&& 0xffffffff) (Engine.syscallArguments e.context)
      answers profileCpu = .ok ⟨.returns value,u,[]⟩)
    (solo : Syscalls.execute s.external (e.context.get .rax &&& 0xffffffff) (Engine.syscallArguments e.context)
      answers profileCpu = .ok ⟨.returns value,v,[]⟩)
    (update : SpaceUpdatePair j.external s.external jt.space st.space u v)
    (inode : TrackedFile run.tid 7 u v)
    (actual : Engine.step P j (.reply answers) = .next finish events) : ReplyPair run j s finish answers events := by
  let je : PendingEntry j run.tid jt e := ⟨site.joint.current,site.joint.found,site.joint.phase,site.joint.filters⟩
  let se : PendingEntry s run.tid st e := ⟨site.solo.current,site.solo.found,site.solo.phase,site.solo.filters⟩
  obtain ⟨res,ran,guard⟩ := je.accepted actual
  cases Except.ok.inj (ran.symm.trans joint)
  have ret {k : KernelState} {t : Task} {n : KernelData} (p : StartupCall.Pending k run.tid t e)
      (tables : n = {k.external with spaces := n.spaces, backing := n.backing})
      (exec : Syscalls.execute k.external (e.context.get .rax &&& 0xffffffff) (Engine.syscallArguments e.context)
        answers profileCpu = .ok ⟨.returns value,n,[]⟩) (area : Rseq.areasKept k.external n = true) :
      ReturningReply k run.tid e answers n t e value [] :=
    ⟨exec,(congrArg KernelData.current tables).trans p.current,
      (congrArg (fun x : KernelData => x.task? run.tid) tables).trans p.found,p.phase,p.quiet,p.refresh,area⟩
  have jl := ret site.joint update.jointTables joint guard
  have sl := ret site.solo update.soloTables solo (se.areasKept_of_prefix safe hist live solo)
  have afterQueue : Llama2c.pipeBytes {j with external := u} run.sink =
      Llama2c.pipeBytes {s with external := v} soloPorts.sink := by
    rw [update.jointTables,update.soloTables]; exact site.related.ext.sink
  have step := (pair_returning_reply je se jl sl (accepted_return_normal je joint actual) site.related.ext.sink afterQueue).2.1
  have event := eventOfReturn launch ready site hist live sl.current step
  obtain ⟨_,ja,sb,_⟩ := vmRows site
  have frame : SpaceUpdatePair j.external s.external (LinuxUserProofs.Memory.spaceId j.external)
      (LinuxUserProofs.Memory.spaceId s.external) u v := by
    simpa only [LinuxUserProofs.Memory.spaceId,pendingTask site.joint,pendingTask site.solo,Option.map_some,Option.getD_some] using update
  obtain ⟨rfl,_,stand,same,entry⟩ := paired_profile_vm_states
    { site.related with ext := { site.related.ext with extra := site.related.ext.extra.repair } }
    event je se jl sl ja sb frame safe hist live actual
  have jk := keepsTables_returned_vm (entry := e) (value := value) site.joint.found update.jointTables
  have sk := keepsTables_returned_vm (entry := e) (value := value) site.solo.found update.soloTables
  exact ⟨_,stand,same,childSem_user (ProfileEntry.withLiveFile entry
    (trackedFile_setTask inode jl.found sl.found {jt with phase := .user} {st with phase := .user} rfl rfl)
    (site.related.ext.extra.jointFds.kept jk) (site.related.ext.extra.soloFds.kept sk)) (site.files.kept jk sk)⟩

end ProvableZdr.Gate.Proof.Extra.EngineReplay.Src
