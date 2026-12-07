import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.CloseAgree
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.MissingReply
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.ReturnEvent
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.SoloSite

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay.Src
open Spec Spec.Gate ProvableZdr.Gate.FrameProofs LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUserProofs.VM
open LinuxUser.Syscalls

private theorem closeSite {k : KernelState} {tid t e raw file inode sink}
    (pending : StartupCall.Pending k tid t e)
    (opened : descriptorFile? k tid (raw.arg1.setWidth 32).toNat = some file)
    (kind : file.target = .file inode)
    (stdout : (descriptorFile? k tid 1).map OpenFile.target = some (.pipe sink)) :
    Nonempty (CloseFileSite k.external raw sink) := by
  obtain ⟨out,lookup,target⟩ := Option.map_eq_some_iff.mp stdout
  simp only [descriptorFile?,pending.found,Option.bind_eq_bind,Option.bind_some,Option.bind_eq_some_iff] at opened lookup
  obtain ⟨tab,files,entry,slot,present⟩ := opened
  obtain ⟨_,_,outEntry,_,outPresent⟩ := lookup
  exact ⟨⟨tab,entry,file,inode,by simpa [KernelData.currentFileTable?,KernelData.currentTask?,
    pending.current,pending.found] using files,slot,present,kind,⟨outEntry.openFileId,out,outPresent,target⟩⟩⟩

/-- The remaining standalone file fact for a regular close: the engine still has its stdout.
Descriptor 1 is copied at launch and is outside the engine's permitted close arguments. -/
def StdoutAtClose (run : ChildRun) (loaded : KernelState) : Prop :=
  ∀ {past s t e}, AdmittedEdges loaded past s → (∀ x ∈ past, Ladder.exitStatus? x.events = none) →
    StartupCall.Pending s run.tid t e → (Engine.syscallNumber e.context).toNat = Llama2c.SYS_close →
    (descriptorFile? s run.tid 1).map OpenFile.target = some (.pipe soloPorts.sink)

theorem closeHandler_of_stdout {b req weights run loaded}
    (launch : runqLaunch gateElf b req weights run loaded) (safe : Llama2c.PrefixConfined engineElf)
    (ready : Sub.GenModel.EngineUserReady) (stdout : StdoutAtClose run loaded) :
    ReplyHandlerSrc run loaded Llama2c.SYS_close := by
  intro j s jt st e answers finish events past site nr hist live actual
  let raw := Engine.syscallArguments e.context
  let fd := (raw.arg1.setWidth 32).toNat
  have mask : e.context.get .rax &&& 0xffffffff = Files.Close.number :=
    (maskedSyscallNumber e).trans (BitVec.eq_of_toNat_eq nr)
  have args := site.call.args
  rw [nr] at args
  change Llama2c.fdIn raw.arg1 [3,4] = true at args
  have fdCases : fd = 3 ∨ fd = 4 := by
    simp [Llama2c.fdIn] at args
    rcases args with a | a <;> simp [fd,a]
  have high : 2 < fd := by rcases fdCases with h | h <;> rw [h] <;> decide
  have used : fd ∈ [0,1,2,3,4] := by rcases fdCases with a | a <;> rw [a] <;> decide
  cases slotted : descriptorFile? s run.tid fd with
  | none =>
    exact missingReplyPairOfReturn site (eventOfReturn launch ready site.toChildSyscallSite hist live site.solo.current)
      .close mask used slotted actual
  | some sf =>
    have cut := (extend_solo_prefix hist live []).1
    simp only [Ladder.trace,List.append_nil] at cut
    have opened := (ProvableZdr.Gate.LinuxLemmas.prefix_state (safe _ _ _ _ _ _ _ _ launch.2.1) (past.map Edge.decision)).opened
    rw [cut] at opened
    obtain ⟨inode,kind⟩ : ∃ inode, sf.target = .file inode := by
      rcases opened fd sf slotted with ⟨zero,_⟩ | ⟨std,_⟩ | ⟨model | tokenizer,_⟩
      · simp [zero] at high
      · rcases std with h | h <;> simp [h] at high
      · exact ⟨_,model⟩
      · exact ⟨_,tokenizer⟩
    have targets := site.targets fd used
    rw [slotted,Option.map_some,kind] at targets
    obtain ⟨jf,jfound,jkind⟩ := Option.map_eq_some_iff.mp targets
    have sink := stdout hist live site.solo nr
    have jsink := site.targets 1 (by decide)
    obtain ⟨out,atOut,outKind⟩ := Option.map_eq_some_iff.mp sink
    rw [atOut,Option.map_some,outKind] at jsink
    obtain ⟨jl⟩ := closeSite site.joint jfound (show jf.target = .file inode from jkind) (by
      simpa only [jointTarget,show soloPorts.sink ≠ soloPorts.source by decide,ite_false,ite_true] using jsink)
    obtain ⟨sl⟩ := closeSite site.solo slotted kind sink
    obtain ⟨_,silent,_,paired,_,_⟩ := pair_regular_close site.joint site.solo mask jl sl site.related.ext.sink actual
    rw [silent] at paired
    have current := (closeKernel_releaseKept site.solo.kvm st fd sl.entry.openFileId).current.trans site.solo.current
    have event := eventOfReturn launch ready site.toChildSyscallSite hist live current paired
    exact close_file_pair site.toChildSyscallSite event nr jl sl (closeOpenAgree site.toChildSyscallSite high jl sl) actual


/-- `StdoutAtClose` from the standalone site (`soloStdout`): a pending close is a live call. -/
theorem stdoutAtCloseOf {b req weights run loaded} (replies : SoloSiteReplies)
    (launch : runqLaunch gateElf b req weights run loaded) (safe : Llama2c.PrefixConfined engineElf) :
    StdoutAtClose run loaded :=
  fun hist live pending _ =>
    soloStdout replies launch safe hist live pending.found (by simp [Task.exitWork,pending.phase])

/-- The close handler, from the standalone site. -/
theorem closeHandlerSrc {b req weights run loaded} (replies : SoloSiteReplies)
    (launch : runqLaunch gateElf b req weights run loaded) (safe : Llama2c.PrefixConfined engineElf)
    (ready : Sub.GenModel.EngineUserReady) : ReplyHandlerSrc run loaded Llama2c.SYS_close :=
  closeHandler_of_stdout launch safe ready (stdoutAtCloseOf replies launch safe)

end ProvableZdr.Gate.Proof.Extra.EngineReplay.Src
