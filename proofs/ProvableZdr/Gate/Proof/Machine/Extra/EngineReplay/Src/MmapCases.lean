import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.MmapAnonymous
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.MmapBadFd
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.MmapTokenizer
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.SiteCap

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay.Src
open Spec Spec.Gate ProvableZdr.Gate.FrameProofs LinuxUser LinuxUserPrelude LinuxUserProofs

open LinuxUser.Syscalls LinuxUser.Syscalls.Memory LinuxUserProofs.EngineProjection EngineProjectionCases

/-- File evidence at a usable checkpoint descriptor, before any pages are installed. -/
def CheckpointFdImage (run : ChildRun) (loaded : KernelState) : Prop :=
  ∀ {j s jt st e past sf}, ChildSyscallSiteSrc run loaded j s jt st e →
    (Engine.syscallNumber e.context).toNat = Llama2c.SYS_mmap →
    Engine.syscallArguments e.context = checkpointRaw →
    AdmittedEdges loaded past s → (∀ x ∈ past, Ladder.exitStatus? x.events = none) →
    descriptorFile? s run.tid 3 = some sf → sf.hasFlag Files.OpenFlags.O_PATH = false →
    ∃ file, sf.target = .file file ∧ (file = 7 ∨ file = 5) ∧
      ∃ (js : MmapRegularSite j.external checkpointArgs file)
        (ss : MmapRegularSite s.external checkpointArgs file) (rho : PageRenaming),
      js.size = ss.size ∧ FilePagesMatch rho js.size js.pages ss.pages j.external.backing s.external.backing ∧
      js.source.waits = ss.source.waits ∧ ss.source.waits = false

theorem fdStatus {run j s jt st e fd jf sf} (site : ChildSyscallSite run j s jt st e)
    (jl : descriptorFile? j run.tid fd = some jf) (sl : descriptorFile? s run.tid fd = some sf) :
    jf.status = sf.status := by
  simp only [descriptorFile?,site.joint.found,site.solo.found,Option.bind_eq_bind,Option.bind_some,
    Option.bind_eq_some_iff] at jl sl
  obtain ⟨jtab,jtAt,je,jSlot,jOpen⟩ := jl
  obtain ⟨stab,stAt,se,sSlot,sOpen⟩ := sl
  exact (site.files.agree site.joint.found site.solo.found jtAt stAt jSlot sSlot jOpen sOpen).2

/-- Replay an accepted mmap reply at an engine syscall site. -/
theorem mmapHandler_of_image {b req weights run loaded}
    (launch : runqLaunch gateElf b req weights run loaded) (safe : Llama2c.PrefixConfined engineElf)
    (ready : Sub.GenModel.EngineUserReady) (image : CheckpointFdImage run loaded) :
    ReplyHandlerSrc run loaded Llama2c.SYS_mmap := by
  intro j s jt st e answers finish events past site nr hist live actual
  have prefixSafe := safe _ _ _ _ _ _ _ _ launch.2.1
  have mask : e.context.get .rax &&& 0xffffffff = Mmap.number :=
    (maskedSyscallNumber e).trans (BitVec.eq_of_toNat_eq nr)
  let raw := Engine.syscallArguments e.context
  have args := site.call.args
  rw [nr] at args
  change Llama2c.mmapOk raw = true at args
  rcases Bool.or_eq_true_iff.mp args with model | anonymous
  · simp only [Bool.and_eq_true,beq_iff_eq] at model
    obtain ⟨⟨⟨⟨⟨address,len⟩,prot⟩,flags⟩,fd⟩,off⟩ := model
    have shape : Engine.syscallArguments e.context = checkpointRaw := by
      change raw = _
      calc raw = ⟨raw.arg1,raw.arg2,raw.arg3,raw.arg4,raw.arg5,raw.arg6⟩ := rfl
           _ = checkpointRaw := by rw [address,len,prot,flags,fd,off]; rfl
    have targets := site.targets 3 (by decide)
    cases sfAt : descriptorFile? s run.tid 3 with
    | none =>
      rw [sfAt,Option.map_none] at targets
      have absent := Option.map_eq_none_iff.mp targets
      apply badMmapReply launch prefixSafe ready site.toChildSyscallSite mask shape _ _ hist live actual
      · intro f h; rw [absent] at h; contradiction
      · intro f h; rw [sfAt] at h; contradiction
    | some sf =>
      cases path : sf.hasFlag Files.OpenFlags.O_PATH with
      | false =>
        obtain ⟨file,_,which,js,ss,rho,size,pages,waits,quiet⟩ := image site nr shape hist live sfAt path
        rcases which with rfl | rfl
        · exact checkpointMmapReply launch prefixSafe ready site.toChildSyscallSite mask shape js ss waits size pages hist live actual
        · exact tokenizerMmapReply launch prefixSafe ready site.toChildSyscallSite mask shape js ss waits quiet hist live actual
      | true =>
        have cut := (extend_solo_prefix hist live []).1
        simp only [Ladder.trace,List.append_nil] at cut
        have opened := (ProvableZdr.Gate.LinuxLemmas.prefix_state prefixSafe (past.map Edge.decision)).opened
        rw [cut] at opened
        obtain ⟨inode,kind⟩ : ∃ i, sf.target = .file i := by
          rcases opened 3 sf sfAt with ⟨h,_⟩ | ⟨h,_⟩ | ⟨h|h,_⟩
          · contradiction
          · rcases h with h|h <;> contradiction
          · exact ⟨_,h⟩
          · exact ⟨_,h⟩
        rw [sfAt,Option.map_some,kind] at targets
        obtain ⟨jf,jfAt,jkind⟩ := Option.map_eq_some_iff.mp targets
        have status := fdStatus site.toChildSyscallSite jfAt sfAt
        apply badMmapReply launch prefixSafe ready site.toChildSyscallSite mask shape _ _ hist live actual
        · intro f h
          cases Option.some.inj (h.symm.trans jfAt)
          exact ⟨by simpa only [OpenFile.hasFlag,status] using path, inode,jkind⟩
        · intro f h
          cases Option.some.inj (h.symm.trans sfAt)
          exact ⟨path,inode,kind⟩
  · simp only [Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at anonymous
    -- lean-x86: the anonymous hint is refused below each caller's `cap_mmap_addr` floor,
    -- equal at a recorded site.
    exact anonymousMmapReply launch prefixSafe ready site.toChildSyscallSite mask
      (runq_anonymous_mmap_supported raw anonymous.1.1.2) (siteCapFloor launch safe site hist live) hist live actual

end ProvableZdr.Gate.Proof.Extra.EngineReplay.Src
