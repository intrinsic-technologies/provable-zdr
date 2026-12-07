import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.ReplyFilesSlots
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.ReachedHandlers
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.OpenReturns
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.GrowRead
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.CurrentInput

/-! # `ReplyFilesPairedSrc`: the descriptor relation across `read`, `open`, `close` and `readv` of 0

At a recorded site descriptor 0 of both machines names its input pipe (`stdinAtCurrent`, and the
standalone census). The paired calls then split as follows.

* `read` of descriptor 3 or 4 reads a regular file: each machine keeps its rows (`readRows`).
* `read` or `readv` of descriptor 0 either reads the input pipe on both machines, whose layout
  after the call H8 pairs (`stdinLayoutGrowing`) while each machine keeps its other rows, or stops
  at the checks on both machines and keeps every row.
* `close` of descriptor 3 or 4 removes the same slot (`FilePair.close`), or fails on both machines.
* `open` installs the same file at the same slot (`FilePair.install`), or fails on both machines;
  both machines return through the same stack growths (`openReturnsAtReached`, H8). -/

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay.Src
open Spec Spec.Gate ProvableZdr.Gate.FrameProofs LinuxUser LinuxUserPrelude LinuxUserProofs
open LinuxUser.Syscalls LinuxUser.Syscalls.Files LinuxUserProofs.EngineProjection LinuxUserProofs.VM

set_option autoImplicit false

local macro "failedFdget" : term =>
  `(privconst% ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.MissingReply
    ProvableZdr.Gate.Proof.Extra.EngineReplay.Src.failedFdget)

/-! ## Site facts -/

/-- Descriptor 0 of the standalone run names its input pipe when the joint one names the joint
input: the census allows only the input pipe or a model file there. -/
theorem soloStdin {run loaded j s jt st e past} (site : ChildSyscallSiteSrc run loaded j s jt st e)
    (safe : Llama2c.PrefixSafe loaded run.tid soloPorts) (history : AdmittedEdges loaded past s)
    (prior : ∀ edge ∈ past, Ladder.exitStatus? edge.events = none)
    (jin : ∃ f, descriptorFile? j run.tid 0 = some f ∧ f.target = .pipe run.source) :
    ∃ f, descriptorFile? s run.tid 0 = some f ∧ f.target = .pipe soloPorts.source := by
  obtain ⟨jf,jat,jpipe⟩ := jin
  have both := site.targets 0 (by decide)
  rw [jat,Option.map_some,jpipe] at both
  obtain ⟨sf,sat,starget⟩ := Option.map_eq_some_iff.mp both.symm
  refine ⟨sf,sat,?_⟩
  have cut := (extend_solo_prefix history prior []).1
  simp only [Ladder.trace,List.append_nil] at cut
  have opened := (ProvableZdr.Gate.LinuxLemmas.prefix_state safe (past.map Edge.decision)).opened
  rw [cut] at opened
  rcases opened 0 sf sat with ⟨_,pipe⟩ | ⟨one,_⟩ | ⟨file | file,_⟩
  · exact pipe
  · rcases one with h | h <;> cases h
  · rw [file] at starget; simp [jointTarget] at starget
  · rw [file] at starget; simp [jointTarget] at starget

/-- Paired descriptors have the same access mode. -/
theorem siteReadable {run loaded j s jt st e} (site : ChildSyscallSiteSrc run loaded j s jt st e) {n : Nat}
    {jf sf : OpenFile} (jat : descriptorFile? j run.tid n = some jf) (sat : descriptorFile? s run.tid n = some sf) :
    jf.Readable ↔ sf.Readable := by
  simp only [descriptorFile?,site.joint.found,site.solo.found,Option.bind_eq_bind,Option.bind_some,
    Option.bind_eq_some_iff] at jat sat
  obtain ⟨ja,atA,je,slotJ,fileJ⟩ := jat
  obtain ⟨sb,atB,se,slotS,fileS⟩ := sat
  have status := (site.files.agree site.joint.found site.solo.found atA atB slotJ slotS fileJ fileS).2
  simp only [OpenFile.Readable,OpenFile.hasFlag,status]

/-- `ReadKind` from the descriptor the call names. -/
theorem readKindOf {k : KernelState} {tid t e} {source : PipeId} {range : Prop} {n : Nat}
    (pending : StartupCall.Pending k tid t e)
    (kind : ∀ f, descriptorFile? k tid n = some f → f.Readable → range →
      (∃ i, f.target = .file i) ∨ ∃ p, f.target = .pipe p ∧ p ≠ source) :
    FileFrame.ReadKind source n range k.external := by
  intro table tableAt slot f slotAt fileAt readable r
  have tab : k.external.fileTable? t.fileTable = some table := by
    simpa only [KernelData.currentFileTable?,KernelData.currentTask?,pending.current,pending.found,
      Option.bind_some] using tableAt
  apply kind f _ readable r
  rw [descriptorFile_at pending.found tab,slotAt,Option.bind_some,fileAt]

/-- A regular-file descriptor at a site whose descriptor 1 names the stdout pipe. The retained
description is descriptor 1's: on lean-x86 the standalone stdout pipe's reader is
held outside the model, so a reader need not be a description (as `CloseHandler.closeSite`). -/
theorem closeFileSiteOf {k : KernelState} {tid t e} {raw : RawArguments} {file : OpenFile} {inode : FileId}
    {sink : PipeId} (pending : StartupCall.Pending k tid t e)
    (opened : descriptorFile? k tid (raw.arg1.setWidth 32).toNat = some file)
    (kind : file.target = .file inode)
    (stdout : (descriptorFile? k tid 1).map OpenFile.target = some (.pipe sink)) :
    ∃ site : CloseFileSite k.external raw sink, k.external.fileTable? t.fileTable = some site.table := by
  obtain ⟨out,lookup,outPipe⟩ := Option.map_eq_some_iff.mp stdout
  simp only [descriptorFile?,pending.found,Option.bind_eq_bind,Option.bind_some,Option.bind_eq_some_iff] at opened lookup
  obtain ⟨tab,files,entry,slot,present⟩ := opened
  obtain ⟨_,_,outEntry,_,outAt⟩ := lookup
  exact ⟨⟨tab,entry,file,inode,by simpa [KernelData.currentFileTable?,KernelData.currentTask?,
    pending.current,pending.found] using files,slot,present,kind,⟨outEntry.openFileId,out,outAt,outPipe⟩⟩,files⟩

theorem siteAliases {k : KernelState} {tid t e} {table : FileTable} (pending : StartupCall.Pending k tid t e)
    (rows : ChildFdRows tid k.external) (tab : k.external.fileTable? t.fileTable = some table) :
    EngineFdAliases table := by
  obtain ⟨t',tab',found,slot,aliases⟩ := rows
  cases Option.some.inj (pending.found.symm.trans found)
  cases Option.some.inj (slot.symm.trans tab)
  exact aliases

/-! ## The calls -/

/-- `read` of a model file. -/
theorem filePaired {run : ChildRun} {j s finish next : KernelState} {jt st e answers events}
    (pair : FilePair run j s) (jsite : FileCallSite j run.tid jt e run.source)
    (ssite : FileCallSite s run.tid st e soloPorts.source) (nr : Engine.syscallNumber e.context = 0)
    (fd : ((Engine.syscallArguments e.context).arg1.setWidth 32).toNat ∈ ([3,4] : List Nat))
    (actual : Engine.step P j (.reply answers) = .next finish events)
    (solo : Engine.step P s (.reply answers) = .next next events) : FilePair run finish next := by
  have J := readRows run.source jsite.pending jsite.plain (.inl nr)
    (readKindOf jsite.pending fun f hit _ _ => .inl (jsite.regular _ fd f hit)) actual
  have S := readRows soloPorts.source ssite.pending ssite.plain (.inl nr)
    (readKindOf ssite.pending fun f hit _ _ => .inl (ssite.regular _ fd f hit)) solo
  exact FilePair.solo (FilePair.joint pair J) S

/-- `read` or `readv` of descriptor 0, the input pipe on both machines. -/
theorem stdinPaired {b0 req weights} {run : ChildRun} {loaded j s jt st e past answers finish next events}
    (call : StdinCall) (launch : runqLaunch gateElf b0 req weights run loaded)
    (ready : Sub.GenModel.EngineUserReady)
    (safe : Llama2c.PrefixSafe loaded run.tid soloPorts) (hist : AdmittedEdges loaded past s)
    (prior : ∀ edge ∈ past, Ladder.exitStatus? edge.events = none)
    (site : ChildSyscallSiteSrc run loaded j s jt st e) (pair : FilePair run j s)
    (jsite : FileCallSite j run.tid jt e run.source) (ssite : FileCallSite s run.tid st e soloPorts.source)
    (jin : ∃ f, descriptorFile? j run.tid 0 = some f ∧ f.target = .pipe run.source)
    (sin : ∃ f, descriptorFile? s run.tid 0 = some f ∧ f.target = .pipe soloPorts.source)
    (separate : run.source ≠ run.sink)
    (number : e.context.get .rax &&& 0xffffffff = call.number)
    (fd : ((Engine.syscallArguments e.context).arg1.setWidth 32).toNat = 0)
    (small : call = .vector → ((Engine.syscallArguments e.context).arg3.setWidth 32).toNat ≤ fastIovCount)
    (actual : Engine.step P j (.reply answers) = .next finish events)
    (solo : Engine.step P s (.reply answers) = .next next events) : FilePair run finish next := by
  let raw := Engine.syscallArguments e.context
  have sn : Engine.syscallNumber e.context = call.number := (maskedSyscallNumber e).symm.trans number
  have nr : Engine.syscallNumber e.context = 0 ∨ Engine.syscallNumber e.context = 19 := by
    cases call
    · exact .inl sn
    · exact .inr sn
  obtain ⟨jf,jat,jpipe⟩ := jin
  obtain ⟨sf,sat,spipe⟩ := sin
  have jat' : descriptorFile? j run.tid (raw.arg1.setWidth 32).toNat = some jf := by rw [fd]; exact jat
  have sat' : descriptorFile? s run.tid (raw.arg1.setWidth 32).toNat = some sf := by rw [fd]; exact sat
  have readable := siteReadable site jat sat
  by_cases go : sf.Readable ∧ (Engine.syscallNumber e.context = 0 →
      AddressSpace.isUserRange raw.arg2.toNat raw.arg3.toNat = true)
  · obtain ⟨a,b,rho,atJ,atS,_⟩ := site.related.ext.pages
    obtain ⟨jl⟩ := readPipeFd (raw := raw) site.joint (Option.isSome_of_eq_some atJ) jat' jpipe (readable.mpr go.1)
    obtain ⟨sl⟩ := readPipeFd (raw := raw) site.solo (Option.isSome_of_eq_some atS) sat' spipe go.1
    have layout := stdinLayoutGrowing call launch ready safe hist prior site (reachedLiveExtra site) number jl sl
      separate (fun scalar => go.2 (by subst scalar; exact sn)) small actual solo
    have J := readRows run.sink jsite.pending jsite.plain nr
      (readKindOf jsite.pending fun f hit _ _ => by
        cases hit.symm.trans jat'
        exact .inr ⟨run.source,jpipe,separate⟩) actual
    have S := readRows soloPorts.sink ssite.pending ssite.plain nr
      (readKindOf ssite.pending fun f hit _ _ => by
        cases hit.symm.trans sat'
        exact .inr ⟨soloPorts.source,spipe,by decide⟩) solo
    exact FilePair.ofRows pair J S layout
  · have J := readRows run.source jsite.pending jsite.plain nr
      (readKindOf jsite.pending fun f hit r range => by
        cases hit.symm.trans jat'
        exact (go ⟨readable.mp r,range⟩).elim) actual
    have S := readRows soloPorts.source ssite.pending ssite.plain nr
      (readKindOf ssite.pending fun f hit r range => by
        cases hit.symm.trans sat'
        exact (go ⟨r,range⟩).elim) solo
    exact FilePair.solo (FilePair.joint pair J) S

/-- `close` of descriptor 3 or 4. -/
theorem closePaired {run : ChildRun} {loaded j s jt st e answers finish next events}
    (site : ChildSyscallSiteSrc run loaded j s jt st e) (pair : FilePair run j s)
    (jsite : FileCallSite j run.tid jt e run.source) (ssite : FileCallSite s run.tid st e soloPorts.source)
    (jin : ∃ f, descriptorFile? j run.tid 0 = some f ∧ f.target = .pipe run.source)
    (sin : ∃ f, descriptorFile? s run.tid 0 = some f ∧ f.target = .pipe soloPorts.source)
    (jout : (descriptorFile? j run.tid 1).map OpenFile.target = some (.pipe run.sink))
    (sout : (descriptorFile? s run.tid 1).map OpenFile.target = some (.pipe soloPorts.sink))
    (number : (Engine.syscallNumber e.context).toNat = Llama2c.SYS_close)
    (actual : Engine.step P j (.reply answers) = .next finish events)
    (solo : Engine.step P s (.reply answers) = .next next events) : FilePair run finish next := by
  let raw := Engine.syscallArguments e.context
  let fd := (raw.arg1.setWidth 32).toNat
  have mask : e.context.get .rax &&& 0xffffffff = Files.Close.number :=
    (maskedSyscallNumber e).trans (BitVec.eq_of_toNat_eq number)
  have args := site.call.args
  rw [number] at args
  change Llama2c.fdIn raw.arg1 [3,4] = true at args
  have fdCases : fd = 3 ∨ fd = 4 := by
    simp [Llama2c.fdIn] at args
    rcases args with a | a <;> simp [fd,a]
  have high : 2 < fd := by rcases fdCases with h | h <;> rw [h] <;> decide
  have used : fd ∈ [0,1,2,3,4] := by rcases fdCases with a | a <;> rw [a] <;> decide
  have mem : fd ∈ ([3,4] : List Nat) := by rcases fdCases with a | a <;> rw [a] <;> decide
  let je : PendingEntry j run.tid jt e := ⟨site.joint.current,site.joint.found,site.joint.phase,site.joint.filters⟩
  let se : PendingEntry s run.tid st e := ⟨site.solo.current,site.solo.found,site.solo.phase,site.solo.filters⟩
  cases slotted : descriptorFile? s run.tid fd with
  | none =>
    have jointMissing := site.targets _ used
    rw [slotted] at jointMissing
    have absent : descriptorFile? j run.tid fd = none := Option.map_eq_none_iff.mp jointMissing
    obtain ⟨a,b,_,ja,sb,_⟩ := site.related.ext.pages
    have left := failedFdget site.joint site.related.ext.extra.jointFds (Option.isSome_of_eq_some ja)
      .close raw absent answers profileCpu
    have right := failedFdget site.solo site.related.ext.extra.soloFds (Option.isSome_of_eq_some sb)
      .close raw slotted answers profileCpu
    obtain ⟨r,accepted,_⟩ := je.accepted actual
    by_cases empty : answers = []
    · rw [ite_eq_left empty] at left right
      have left' : Syscalls.execute j.external (e.context.get .rax &&& 0xffffffff) raw answers profileCpu =
          .ok ⟨.returns Errno.EBADF.result,j.external,[]⟩ := by rw [mask]; exact left
      have right' : Syscalls.execute s.external (e.context.get .rax &&& 0xffffffff) raw answers profileCpu =
          .ok ⟨.returns Errno.EBADF.result,s.external,[]⟩ := by rw [mask]; exact right
      exact FilePair.returning je se (unchangedReturning site.joint left') (unchangedReturning site.solo right')
        pair actual solo
    · rw [ite_eq_right empty] at left
      have bad : Syscalls.execute j.external (e.context.get .rax &&& 0xffffffff) raw answers profileCpu =
          .error (.input .extra) := by rw [mask]; exact left
      cases accepted.symm.trans bad
  | some sf =>
    obtain ⟨inode,kind⟩ : ∃ inode, sf.target = .file inode := ssite.regular fd mem sf slotted
    have targets := site.targets fd used
    rw [slotted,Option.map_some,kind] at targets
    obtain ⟨jf,jfound,jkind⟩ := Option.map_eq_some_iff.mp targets
    obtain ⟨jl,jtab⟩ := closeFileSiteOf site.joint jfound (show jf.target = .file inode from jkind) jout
    obtain ⟨sl,stab⟩ := closeFileSiteOf site.solo slotted kind sout
    obtain ⟨_,_,finishEq,paired,_⟩ := pair_regular_close site.joint site.solo mask jl sl site.related.ext.sink actual
    obtain ⟨rfl,_⟩ := Step.Result.next.inj (solo.symm.trans paired)
    rw [finishEq]
    have closed := FilePair.close pair jl sl site.joint.kvm site.solo.kvm site.joint.found site.solo.found jtab stab
      (siteAliases site.joint site.related.ext.extra.jointFds jtab)
      (siteAliases site.solo site.related.ext.extra.soloFds stab) high jsite.plain ssite.plain jin sin
    exact FilePair.solo (FilePair.joint closed (replyAfterRows run.source e 0
        (closeTask site.joint.kvm site.joint.found fd jl.entry.openFileId)))
      (replyAfterRows soloPorts.source e 0 (closeTask site.solo.kvm site.solo.found fd sl.entry.openFileId))

/-- `open`: both machines return with the same file installed at the same descriptor, or with
their tables unchanged, after the same stack growths (`openReturnsAtReached`, H8). -/
theorem openPaired {b0 req weights} {run : ChildRun} {loaded j s jt st e past answers finish next events}
    (replies : SoloSiteReplies) (launch : runqLaunch gateElf b0 req weights run loaded)
    (safe : Llama2c.PrefixConfined engineElf)
    (site : ChildSyscallSiteSrc run loaded j s jt st e) (pair : FilePair run j s)
    (nr : (Engine.syscallNumber e.context).toNat = Llama2c.SYS_open)
    (hist : AdmittedEdges loaded past s) (live : ∀ x ∈ past, Ladder.exitStatus? x.events = none)
    (actual : Engine.step P j (.reply answers) = .next finish events)
    (soloStep : Engine.step P s (.reply answers) = .next next events) : FilePair run finish next := by
  obtain ⟨v,kj,ks,jran,sran,jareas,sareas,mj,ms,⟨jsp,jbk,rfl⟩,⟨ssp,sbk,rfl⟩,shape⟩ :=
    openReturnsAtReached replies launch safe site nr hist live actual
  let je : PendingEntry j run.tid jt e := ⟨site.joint.current,site.joint.found,site.joint.phase,site.joint.filters⟩
  let se : PendingEntry s run.tid st e := ⟨site.solo.current,site.solo.found,site.solo.phase,site.solo.filters⟩
  have memory : FilePair run {j with external := {j.external with spaces := jsp,backing := jbk}}
      {s with external := {s.external with spaces := ssp,backing := sbk}} :=
    FilePair.solo (FilePair.joint pair (.ofTables rfl rfl rfl rfl)) (.ofTables rfl rfl rfl rfl)
  have ret {m : KernelState} {t : Task} {k : KernelData} (pending : StartupCall.Pending m run.tid t e)
      (body : Syscalls.execute m.external (e.context.get .rax &&& 0xffffffff) (Engine.syscallArguments e.context)
        answers (Engine.cpuInfo P) = .ok ⟨.returns v,k,[]⟩)
      (areas : Rseq.areasKept m.external k = true) (cur : k.current = m.external.current)
      (tasks : k.tasks = m.external.tasks) : ReturningReply m run.tid e answers k t e v [] :=
    ⟨body,cur.trans pending.current,by simpa only [KernelData.task?,tasks] using pending.found,pending.phase,
      pending.quiet,pending.refresh,areas⟩
  rcases shape with ⟨rfl,rfl⟩ | ⟨fd,file,rfl,rfl⟩
  · exact FilePair.returning je se (ret site.joint jran jareas rfl rfl) (ret site.solo sran sareas rfl rfl)
      memory actual soloStep
  · obtain ⟨_,a,jrow,ja,_⟩ := site.related.ext.extra.jointFds
    obtain ⟨_,b,srow,sb,_⟩ := site.related.ext.extra.soloFds
    cases Option.some.inj (jrow.symm.trans site.joint.found)
    cases Option.some.inj (srow.symm.trans site.solo.found)
    have installed := FilePair.install (fd := fd) (f := ⟨.file file,0,0x8000⟩) (g := ⟨.file file,0,0x8000⟩)
      memory site.joint.found site.solo.found ja sb rfl
    exact FilePair.returning je se (ret site.joint jran jareas rfl rfl) (ret site.solo sran sareas rfl rfl)
      installed actual soloStep

/-! ## The claim -/

/-- **`ReplyFilesPairedSrc`** from the recorded site (H0), engine readiness and the standalone
site (`SoloSiteReplies`, read by the open). -/
theorem replyFilesPairedOf (safe : Llama2c.PrefixConfined engineElf) (h0 : RecordedSiteSrc)
    (ready : Sub.GenModel.EngineUserReady) (replies : SoloSiteReplies) : ReplyFilesPairedSrc := by
  intro h j w answers finish events i q run joint b req weights loaded past s t saved next
    inv src rec cur launch pre source current found phase paired alive step solo t' row live'
  obtain ⟨st,site⟩ := h0 ⟨h,w,i,q,joint,b,req,weights,past,inv,src,rec,cur,launch,pre,source⟩ current found phase
  have live : t.exitWork = none := by simp [Task.exitWork,phase]
  have pair := source.files t found live
  obtain ⟨_,_,_,_,_,_,jr,sr⟩ := source.output t found live
  have prefixSafe := safe _ _ _ _ _ _ _ _ launch.2.1
  have prior := source.live t found live
  have hist := pre.history.admitted
  have jsite := jointFileSite inv src rec cur launch site prefixSafe hist prior jr
  have ssite := soloFileSite site prefixSafe hist prior sr
  have jin := stdinAtCurrent safe inv src rec cur found live
  have sin := soloStdin site prefixSafe hist prior jin
  have separate : run.source ≠ run.sink := sourceNeSink launch rec.started
  have ok := site.call.args
  rcases paired with rd | op | cl | ⟨rv,zero⟩
  · have nr0 : Engine.syscallNumber saved.context = 0 := BitVec.eq_of_toNat_eq rd
    rw [rd] at ok
    change Llama2c.fdIn (Engine.syscallArguments saved.context).arg1 [0,3,4] = true at ok
    simp [Llama2c.fdIn] at ok
    rcases ok with a | a | a
    · exact stdinPaired .scalar launch ready prefixSafe hist prior site pair jsite ssite jin sin separate
        ((maskedSyscallNumber saved).trans nr0) (by simp [a]) (fun h => nomatch h) step solo
    · exact filePaired pair jsite ssite nr0 (by simp [a]) step solo
    · exact filePaired pair jsite ssite nr0 (by simp [a]) step solo
  · exact openPaired replies launch safe site pair op hist prior step solo
  · have sout := soloStdout replies launch safe hist prior site.solo.found
      (by simp [Task.exitWork,site.solo.phase])
    have jout : (descriptorFile? j run.tid 1).map OpenFile.target = some (.pipe run.sink) := by
      have jsink := pair.targets 1 (by decide)
      obtain ⟨out,atOut,outKind⟩ := Option.map_eq_some_iff.mp sout
      rw [atOut,Option.map_some,outKind] at jsink
      simpa only [jointTarget,show soloPorts.sink ≠ soloPorts.source by decide,ite_false,ite_true] using jsink
    exact closePaired site pair jsite ssite jin sin jout sout cl step solo
  · have nr19 : Engine.syscallNumber saved.context = 19 := BitVec.eq_of_toNat_eq rv
    rw [rv] at ok
    change (Llama2c.fdIn (Engine.syscallArguments saved.context).arg1 [0,3,4] &&
      (Engine.syscallArguments saved.context).arg3 == 2) = true at ok
    have two : (Engine.syscallArguments saved.context).arg3 = 2 := by
      simpa using (Bool.and_eq_true_iff.mp ok).2
    exact stdinPaired .vector launch ready prefixSafe hist prior site pair jsite ssite jin sin separate
      ((maskedSyscallNumber saved).trans nr19) zero (fun _ => by rw [two]; decide +kernel) step solo

end ProvableZdr.Gate.Proof.Extra.EngineReplay.Src
