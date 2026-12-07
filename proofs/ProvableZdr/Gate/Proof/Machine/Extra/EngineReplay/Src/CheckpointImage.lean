import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.MmapCases
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.CheckpointWriter
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.ExecFiles
import ProvableZdr.Gate.TraceProofs.CheckpointHistory
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.TokenizerPages

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay.Src
open Spec Spec.Gate ProvableZdr.Gate.FrameProofs LinuxUserPrelude LinuxUser LinuxUserProofs LinuxUserProofs.EngineProjection
open LinuxUser.Syscalls LinuxUser.Syscalls.Memory EngineProjectionCases

private theorem recordedExec {h i q run joint} (rec : Recorded h i q run joint) :
    ∃ pre exec tail, h = pre ++ exec :: tail ∧ exec.after = joint ∧ executed exec run.tid = true := by
  have projected := rec.projection
  have start := rec.started
  unfold childProjection at projected
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def] at projected
  obtain ⟨tid,_,source,_,sink,_,projected⟩ := projected
  let es := attemptEdges (history h) q
  let cut := (deadlinePrefix tid es).getD es
  split at projected
  · simp only [Option.bind_eq_some_iff,Option.some.injEq] at projected
    obtain ⟨_,_,rfl⟩ := projected
    cases start
  next exec tail eq =>
    have atExec : cut.dropWhile (fun e => !executed e tid) = exec :: tail := eq
    cases projected
    have head := List.head?_dropWhile_not (fun e => !executed e tid) cut
    rw [atExec] at head
    have inCut : exec ∈ cut := (List.dropWhile_sublist _).subset (by rw [atExec]; exact List.mem_cons_self ..)
    have inWindow : exec ∈ es := by
      cases bounded : deadlinePrefix tid es with
      | none => simpa only [cut,bounded,Option.getD_none] using inCut
      | some p =>
        have inP : exec ∈ p := by simpa only [cut,bounded,Option.getD_some] using inCut
        rw [(deadlinePrefix_cut bounded).1] at inP
        exact List.mem_of_mem_take inP
    have member : exec ∈ h := List.mem_of_mem_take (List.mem_of_mem_drop inWindow)
    obtain ⟨pre,tail,splitAt⟩ := List.mem_iff_append.mp member
    exact ⟨pre,exec,tail,splitAt,Option.some.inj start,by simpa using head⟩

private theorem originFrame {run loaded j s t} (origin : ReplySiteOrigin run loaded j s)
    (found : j.external.task? run.tid = some t) :
    ∃ j₀ s₀, RecordedReplySource run loaded j₀ s₀ ∧ Proof.Files.InodeFrame j₀.external j.external ∧
      (j₀.external.task? run.tid).isSome = true := by
  cases origin with
  | source src => exact ⟨_,_,src,.refl _,Option.isSome_of_eq_some found⟩
  | afterNetwork src step =>
    exact ⟨_,_,src,(Quiet.network_frame step).1.files,Option.isSome_of_eq_some
      (by simpa only [KernelData.task?,(network_child_tables step).1] using found)⟩
  | @afterRun j₀ _ _ _ _ _ src jrun _ =>
    refine ⟨_,_,src,?_⟩
    obtain ⟨_,_,_,_,_,_,_,_,_,inv,facts,_⟩ := src
    refine ⟨(Quiet.runFiles Quiet.Handlers.memoryInodes Quiet.cpuInodes jrun
      (Quiet.sealed_source_final Sub.CatalogFrames.catalogHandlerFrames Quiet.Handlers.sealedFileRows inv facts)
      facts.machine.pid1.noKvm).1,?_⟩
    have back {k : KernelData} (kept : ChildKept j₀.external k) {v} (row : k.task? run.tid = some v) :
        (j₀.external.task? run.tid).isSome = true := by
      obtain ⟨_,before,_⟩ := kept.tasks _ _ row
      exact Option.isSome_of_eq_some before
    rcases ChildKept.run generatedPlatformFrame facts.machine.pid1.pid1Process facts.machine.defaultActions jrun with
      kept | ⟨owner,mid,caller,entry,_,kept,prior,edited⟩
    · exact back kept found
    · rw [edited,task?_setTask] at found
      by_cases same : owner = run.tid
      · exact back kept (same ▸ prior)
      · exact back kept (by simpa only [ite_eq_right same] using found)

local macro "writerFile" : term => `(privconst% ProvableZdr.Gate.TraceProofs.CheckpointHistory ProvableZdr.Gate.Proof.Frame.writer_file)
local macro "fileBytes" : term => `(privconst% ProvableZdr.Gate.TraceProofs.CheckpointHistory ProvableZdr.Gate.Proof.Frame.file_byte_frame)
local macro "fileRead" : term => `(privconst% ProvableZdr.Gate.TraceProofs.CheckpointHistory ProvableZdr.Gate.Proof.Frame.file_read_frame)

private theorem readFrame {k u : KernelData} {n ps} (frame : Proof.Files.InodeFrame k u)
    (row : k.fileSystem.contents.get? 7 = some (.known n ps)) :
    ∀ pos, FileContents.byte ps u.backing pos = FileContents.byte ps k.backing pos :=
  fileBytes (size := n) (fun p inside off small => frame.bytes p
    (List.mem_flatMap.mpr ⟨_,Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr row,inside⟩) off small)

private def ImageRows (j s : KernelState) (file : FileId) : Prop :=
    ∃ n lp rp rho, ∃ jm sm : FileMetadata,
      j.external.fileSystem.metadata.get? file = some jm ∧ jm.kind = .regular ∧ jm.fileSystemType = some .tmpfs ∧
      s.external.fileSystem.metadata.get? file = some sm ∧ sm.kind = .regular ∧ sm.fileSystemType = some .tmpfs ∧
      j.external.fileSystem.contents.get? file = some (.known n lp) ∧
      s.external.fileSystem.contents.get? file = some (.known n rp) ∧
      FilePagesMatch rho n lp rp j.external.backing s.external.backing

private theorem checkpointRows {run loaded j s jt st e past}
    (safe : Llama2c.PrefixConfined engineElf)
    (site : ChildSyscallSiteSrc run loaded j s jt st e) (hist : AdmittedEdges loaded past s)
    (live : ∀ x ∈ past, Ladder.exitStatus? x.events = none) :
    ImageRows j s 7 := by
  obtain ⟨j₀,s₀,record,frame,alive⟩ := originFrame site.origin site.joint.found
  obtain ⟨h,w,i,q,joint,b,req,weights,_,inv,src,rec,current,launch,_⟩ := record
  obtain ⟨pre,exec,tail,splitAt,atJoint,executedAt⟩ := recordedExec rec
  let bytes := Llama2c.ckptBytes (weights.toList.drop Llama2c.hdrLen)
  have observed := launch.2.2
  rw [rec.started] at observed
  obtain ⟨projected,projectedAt,_,files,_⟩ := observed
  have view : projected.external.fileSystem = joint.external.fileSystem ∧ projected.external.backing = joint.external.backing := by
    unfold projectStart at projectedAt
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at projectedAt
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,rfl⟩ := projectedAt
    exact ⟨rfl,rfl⟩
  obtain ⟨lp,launchRow,dense,read⟩ := checkpoint_launch_pages files
  rw [view.1,← atJoint] at launchRow
  rw [view.2,← atJoint] at read
  have unchanged := liveCheckpointWriterFrame inv src current.2.1 alive splitAt executedAt
    (Option.isSome_of_eq_some launchRow)
  obtain ⟨row,kept⟩ := writerFile (CallSetup.last_segment (e := exec) (splitAt ▸ inv.reached)).2 unchanged launchRow
  have vm := src.machine.file7.vm _ _ row
  obtain ⟨jm,jmeta⟩ : ∃ m, j₀.external.fileSystem.metadata.get? 7 = some m := by
    cases known : j₀.external.fileSystem.metadata.get? 7 with
    | some md => exact ⟨md,rfl⟩
    | none =>
      have before := src.extra.modelCursor.refs.tree.contents 7
        (Std.TreeMap.mem_keys.mpr (Std.TreeMap.mem_iff_isSome_getElem?.mpr (Option.isSome_of_eq_some row)))
      rw [src.extra.modelCursor.absent known] at before
      exact (Nat.lt_irrefl _ before).elim
  have jinfo := src.machine.file7.metadata jm jmeta
  have jointBytes := readFrame frame row
  have jr := (congrArg (fun fs : FileSystem => fs.contents.get? 7) frame.tree).trans row
  obtain ⟨rp,soloRow,_,layout,zero,sdense,sread⟩ := solo_checkpoint_layout launch
  obtain ⟨sm,_,smeta,skind,stmp,_⟩ := launch.2.1.files.regular 7 bytes (.inl ⟨rfl,rfl⟩)
  have soloFiles := (ProvableZdr.Gate.LinuxLemmas.prefix_state (safe _ _ _ _ _ _ _ _ launch.2.1) (past.map Edge.decision)).files
  have cut := (extend_solo_prefix hist live []).1
  simp only [Ladder.trace,List.append_nil] at cut
  rw [cut] at soloFiles
  have soloFrame : Proof.Files.InodeFrame loaded.external s.external := ⟨soloFiles.1,soloFiles.2⟩
  have soloBytes := readFrame soloFrame soloRow
  refine ⟨bytes.length,lp,rp,PageRenaming.filePages bytes.length vm.layout.unique layout.unique,jm,sm,(congrArg (fun fs : FileSystem => fs.metadata.get? 7) frame.tree).trans jmeta,jinfo.regular,jinfo.tmpfs,
    (congrArg (fun fs : FileSystem => fs.metadata.get? 7) soloFiles.1).trans smeta,skind,stmp,jr,(congrArg (fun fs : FileSystem => fs.contents.get? 7) soloFiles.1).trans soloRow,?_⟩
  exact matching_file_pages vm.layout.unique layout.unique (fun pos eof => (jointBytes pos).trans (vm.canonical pos eof))
    (fun pos eof => (soloBytes pos).trans (zero pos eof)) dense sdense
    ((fileRead jointBytes).trans ((fileRead kept).symm.trans read)) ((fileRead soloBytes).trans sread)

private theorem tokenizerRows {run loaded j s jt st e past}
    (safe : Llama2c.PrefixConfined engineElf) (site : ChildSyscallSiteSrc run loaded j s jt st e)
    (hist : AdmittedEdges loaded past s) (live : ∀ x ∈ past, Ladder.exitStatus? x.events = none) :
    ImageRows j s 5 := by
  obtain ⟨j₀,s₀,record,frame,_⟩ := originFrame site.origin site.joint.found
  obtain ⟨_,_,_,_,_,_,_,_,_,inv,_,_,_,launch,_⟩ := record
  have files := fun x mem => (inv.edges x mem).files
  have left := (TokenizerPages.reached inv.reached files).kept frame
  have jm := (Proof.Files.exec_tokenizer inv.reached files).1
  have soloFiles := (ProvableZdr.Gate.LinuxLemmas.prefix_state (safe _ _ _ _ _ _ _ _ launch.2.1) (past.map Edge.decision)).files
  have cut := (extend_solo_prefix hist live []).1
  simp only [Ladder.trace,List.append_nil] at cut
  rw [cut] at soloFiles
  have right := (TokenizerPages.solo launch).kept ⟨soloFiles.1,soloFiles.2⟩
  obtain ⟨sm,_,smeta,skind,stmp,_⟩ := launch.2.1.files.regular 5 Llama2c.tokBytes.toList (.inr ⟨rfl,rfl⟩)
  exact ⟨_,_,_,_,_,_,(congrArg (fun fs : FileSystem => fs.metadata.get? 5) frame.tree).trans jm,rfl,rfl,
    (congrArg (fun fs : FileSystem => fs.metadata.get? 5) soloFiles.1).trans smeta,skind,stmp,
    left.1,right.1,left.matchPages right⟩

private theorem regularSite {k : KernelState} {tid t e f file n ps md}
    (p : StartupCall.Pending k tid t e) (space : k.external.currentSpace? = some (LinuxUserProofs.Memory.space k.external))
    (found : descriptorFile? k tid 3 = some f) (target : f.target = .file file) (usable : f.hasFlag Files.OpenFlags.O_PATH = false)
    (stat : k.external.fileSystem.metadata.get? file = some md) (kind : md.kind = .regular)
    (tmpfs : md.fileSystemType = some .tmpfs) (contents : k.external.fileSystem.contents.get? file = some (.known n ps)) :
    ∃ site : MmapRegularSite k.external checkpointArgs file, site.size = n ∧ site.pages = ps ∧
      site.source.waits = false := by
  simp only [descriptorFile?,p.found,Option.bind_eq_bind,Option.bind_some,Option.bind_eq_some_iff] at found
  obtain ⟨table,tableAt,entry,slot,opened⟩ := found
  have files : k.external.currentFileTable? = some table := by
    simp only [KernelData.currentFileTable?,pendingTask p,Option.bind_some,tableAt]
  exact ⟨⟨t,table,entry,f,md,n,ps,pendingTask p,space,files,slot,opened,target,usable,stat,kind,contents,
    checkpoint_not_hugetlbfs stat tmpfs⟩,rfl,rfl,ProvableZdr.Gate.LinuxLemmas.waits_of_tmpfs kind tmpfs⟩

/-- The recorded launch and writer frame determine the image of every page, including unmapped pages. -/
theorem checkpointFdImageOfSource {run loaded} (safe : Llama2c.PrefixConfined engineElf) : CheckpointFdImage run loaded := by
  intro j s jt st e past sf site nr raw hist live sfAt usable
  obtain ⟨_,_,record,_⟩ := originFrame site.origin site.joint.found
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,launch,_⟩ := record
  have opened := (ProvableZdr.Gate.LinuxLemmas.prefix_state (safe _ _ _ _ _ _ _ _ launch.2.1) (past.map Edge.decision)).opened
  have cut := (extend_solo_prefix hist live []).1
  simp only [Ladder.trace,List.append_nil] at cut
  rw [cut] at opened
  obtain ⟨file,sfTarget,which⟩ : ∃ file, sf.target = .file file ∧ (file = 7 ∨ file = 5) := by
    rcases opened 3 sf sfAt with ⟨h,_⟩ | ⟨h,_⟩ | ⟨h|h,_⟩
    · contradiction
    · rcases h with h|h <;> contradiction
    · exact ⟨7,h,.inl rfl⟩
    · exact ⟨5,h,.inr rfl⟩
  have targets := site.targets 3 (by decide)
  rw [sfAt,Option.map_some,sfTarget] at targets
  obtain ⟨jf,jfAt,jfTarget⟩ := Option.map_eq_some_iff.mp targets
  have status := fdStatus site.toChildSyscallSite jfAt sfAt
  have accessible : jf.hasFlag Files.OpenFlags.O_PATH = false := by simpa only [OpenFile.hasFlag,status] using usable
  have rows : ImageRows j s file := by
    rcases which with rfl | rfl
    · exact checkpointRows safe site hist live
    · exact tokenizerRows safe site hist live
  obtain ⟨n,lp,rp,rho,jm,sm,jstat,jkind,jtmp,sstat,skind,stmp,jrow,srow,matchPages⟩ := rows
  obtain ⟨_,ja,sb,_⟩ := vmRows site.toChildSyscallSite
  obtain ⟨js,jn,jpages,jw⟩ := regularSite site.joint ja jfAt jfTarget accessible jstat jkind jtmp jrow
  obtain ⟨ss,sn,spages,sw⟩ := regularSite site.solo sb sfAt sfTarget usable sstat skind stmp srow
  exact ⟨file,sfTarget,which,js,ss,rho,jn.trans sn.symm,by rw [jn,jpages,spages]; exact matchPages,jw.trans sw.symm,sw⟩

end ProvableZdr.Gate.Proof.Extra.EngineReplay.Src
