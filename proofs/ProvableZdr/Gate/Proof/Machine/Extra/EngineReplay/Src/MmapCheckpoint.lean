import ProvableZdr.Gate.LinuxLemmas.Mmap
import ProvableZdr.Gate.Proof.EngineProjection.CheckpointOutcome
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.VmReply
import ProvableZdr.Gate.TraceProofs.CheckpointCall
import ProvableZdr.Gate.TraceProofs.CheckpointInstall

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay.Src
open Spec Spec.Gate ProvableZdr.Gate.FrameProofs LinuxUser LinuxUserProofs LinuxUserProofs.EngineProjection LinuxUserProofs.VM
open LinuxUser.Syscalls LinuxUser.Syscalls.Memory EngineProjectionCases

theorem regularAccess {run j s jt st e file} (site : ChildSyscallSite run j s jt st e)
    (js : MmapRegularSite j.external checkpointArgs file) (ss : MmapRegularSite s.external checkpointArgs file) :
    js.description.readable?.isNone = ss.description.readable?.isNone := by
  obtain rfl := Option.some.inj ((pendingTask site.joint).symm.trans js.current)
  obtain rfl := Option.some.inj ((pendingTask site.solo).symm.trans ss.current)
  have tab {k : KernelData} {t : Task} {ft : FileTable} (current : k.currentTask? = some t)
      (files : k.currentFileTable? = some ft) : k.fileTable? t.fileTable = some ft := by
    simpa only [KernelData.currentFileTable?,current,Option.bind_some] using files
  have status := (site.files.agree site.joint.found site.solo.found (tab js.current js.files)
    (tab ss.current ss.files) js.fd ss.fd js.opened ss.opened).2
  have equivalent : js.description.Readable ↔ ss.description.Readable := by
    simp only [OpenFile.Readable,OpenFile.hasFlag,status]
  by_cases h : js.description.Readable
  · simp [OpenFile.readable?,h,equivalent.mp h]
  · simp [OpenFile.readable?,h,mt equivalent.mpr h]

theorem regularNoGap {run : ChildRun} {loaded s st e past file}
    (site : StartupCall.Pending s run.tid st e) (ss : MmapRegularSite s.external checkpointArgs file)
    (safe : Llama2c.PrefixSafe loaded run.tid soloPorts) (hist : AdmittedEdges loaded past s)
    (live : ∀ x ∈ past, Ladder.exitStatus? x.events = none) (nr : e.context.get .rax &&& 0xffffffff = Mmap.number)
    (raw : Engine.syscallArguments e.context = checkpointRaw)
    (ch : Mmap.Choice (LinuxUserProofs.Memory.space s.external) s.external.placementFloor checkpointArgs ss.form)
    (reason : String) (gap : ss.choiceEffect ch = .error (.gap reason)) : False := by
  -- lean-x86: `Engine.step` runs the call with `Engine.cpuInfo P`; the type is stated so that
  -- `ch.toAnswers` carries `ch`'s own indices, as in the goal.
  have stopped : Syscalls.execute s.external Mmap.number checkpointRaw ch.toAnswers (Engine.cpuInfo P) =
      .error (.gap reason) :=
    checkpoint_choice_gap (raw := checkpointRaw) (cpu := Engine.cpuInfo P) ss rfl rfl rfl ch gap
  obtain ⟨ref,pending,task,entry⟩ := pendingSyscall?_of site.current site.found site.phase
  apply no_gap_after_prefix safe hist live (.reply ch.toAnswers) (.feature reason)
  simp only [Engine.step,site.current,Option.isNone_some,Bool.false_and,Bool.false_eq_true,ite_false,pending,
    Engine.replySyscall,Engine.seccompVerdict,task,site.filters,entry,syscallNumber_eq,nr,raw,stopped]
  first | rfl | (rw [stopped]; rfl)

/-- Extend the existing PTE renaming to the checkpoint pages at this call, including the EOF tail. -/
theorem checkpointMmapReply {b req weights run loaded j s jt st e answers finish events past r}
    (launch : runqLaunch gateElf b req weights run loaded) (safe : Llama2c.PrefixSafe loaded run.tid soloPorts)
    (ready : Sub.GenModel.EngineUserReady) (site : ChildSyscallSite run j s jt st e)
    (nr : e.context.get .rax &&& 0xffffffff = Mmap.number) (raw : Engine.syscallArguments e.context = checkpointRaw)
    (js : MmapRegularSite j.external checkpointArgs 7) (ss : MmapRegularSite s.external checkpointArgs 7)
    (waits : js.source.waits = ss.source.waits) (size : js.size = ss.size) (file : FilePagesMatch r js.size js.pages ss.pages j.external.backing s.external.backing)
    (hist : AdmittedEdges loaded past s) (live : ∀ x ∈ past, Ladder.exitStatus? x.events = none)
    (actual : Engine.step P j (.reply answers) = .next finish events) : ReplyPair run j s finish answers events := by
  obtain rfl := Option.some.inj ((pendingTask site.joint).symm.trans js.current)
  obtain rfl := Option.some.inj ((pendingTask site.solo).symm.trans ss.current)
  have access := regularAccess site js ss
  obtain ⟨_,ja,sb,space⟩ := vmRows site
  have jr := selectedSpaceRow js.current ja
  have sr := selectedSpaceRow ss.current sb
  have res := site.related.ext.extra.repair.selected _ _ _ _ site.joint.found site.solo.found jr sr
  have inode := site.related.ext.extra.inode
  have sf : s.external.fileSystem.contents.get? 7 = some (.known js.size ss.pages) := size ▸ ss.contents
  obtain ⟨rho,child,matched⟩ := space.withFile file (inode.aliases site.joint.found site.solo.found jr sr js.contents sf)
  let post := Frame.CheckpointUpdate j.external s.external js.task.space ss.task.space js.size js.pages
  have base : post j.external s.external :=
    ⟨rfl,rfl,js.contents,ss.pages,rho,_,_,sf,jr,sr,child,matched,res.2.1,res.2.2.1⟩
  let je : PendingEntry j run.tid js.task e := ⟨site.joint.current,site.joint.found,site.joint.phase,site.joint.filters⟩
  obtain ⟨result,accepted,_⟩ := je.accepted actual
  rw [nr,raw] at accepted
  have noGap := regularNoGap site.solo ss safe hist live nr raw
  obtain ⟨value,u,v,rfl,stand,updated⟩ := paired_checkpoint_syscall_with (raw := checkpointRaw) (post := post)
    js ss space (ProvableZdr.Gate.LinuxLemmas.placementFloor_congr site.related.ext.extra.repair.minimum) rfl rfl rfl access waits noGap
    site.joint.kvm site.solo.kvm (fun h => h.spaceUpdate) base
    (fun _ addr _ _ => base.install inode.jointAllocated inode.soloAllocated _ addr false) accepted
  have tracked : TrackedFile run.tid 7 u v := by
    refine ⟨InodeAllocated.transport inode.jointAllocated (by rw [updated.jointTables]) (by rw [updated.jointTables]; exact Nat.le_refl _),
      InodeAllocated.transport inode.soloAllocated (by rw [updated.soloTables]) (by rw [updated.soloTables]; exact Nat.le_refl _),?_⟩
    intro t task a b n lp rp jt st ja sb jl sl
    rw [updated.jointTables] at jt
    rw [updated.soloTables] at st
    cases Option.some.inj (jt.symm.trans site.joint.found)
    cases Option.some.inj (st.symm.trans site.solo.found)
    cases Option.some.inj (updated.jointFile.symm.trans jl)
    exact updated.aliases ja sb sl
  exact vmReply (value := value) launch safe ready site hist live (by rw [nr,raw]; exact accepted)
    (by rw [nr,raw]; exact stand) updated.spaceUpdate tracked actual

end ProvableZdr.Gate.Proof.Extra.EngineReplay.Src
