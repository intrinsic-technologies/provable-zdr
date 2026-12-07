import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.ReachedIoctl
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.FileLimit
import ProvableZdr.Gate.Contracts.Attempt.Private
import ProvableZdr.Gate.TraceProofs.RegularSeek

/-! # `lseek` at a reached site, with no site input

The engine rule admits `lseek(3, 0, SEEK_CUR | SEEK_END)` and `lseek(0, _, SEEK_CUR)`. The main proof
`lseek_handler` asks for a split of every open site into a pipe site or two regular-file sites,
and for a bound on the file offset. At a reached site the split is a theorem and the bound is
not needed.

* A missing descriptor returns `EBADF` on both machines (`missingReplyPairOfReturn`).
* A description opened with `O_PATH` returns `EBADF` on both machines (`seekPathExecute`). The
  open-file agreement equates the status flags, so both descriptions carry the flag or neither.
* Descriptor 0 of the standalone machine is a pipe (`SoloSite.stdio`), so the joint one is too
  (`ReplyFdTargets`), and both return `ESPIPE` (`queryReplyAt`).
* Descriptor 3 of the standalone machine names the model or the tokenizer (`Safe.opened`). Both
  machines hold the same bytes there (`modelFilesAgreeAt`) under the same size bound
  (`FileLimit`), and agree on the offset (`OpenAgree`), so they return the same value.

`seekReturnPair` pairs the reply from the two returns. The joint step shows that the value is
no restart code (`accepted_return_normal`), which replaces the offset bound of
`pair_regular_seek`. -/

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay.Src
open Spec Spec.Gate ProvableZdr.Gate.FrameProofs LinuxUser LinuxUserPrelude LinuxUser.Machine
open LinuxUser.Syscalls LinuxUser.Syscalls.Files LinuxUserProofs LinuxUserProofs.VM LinuxUserProofs.EngineProjection

/-- An `lseek` that returns the same value on both machines pairs the reply. -/
theorem seekReturnPair {b0 req weights} {run : ChildRun} {loaded past j s jt st e answers finish events value}
    {kj ks : KernelData}
    (launch : runqLaunch gateElf b0 req weights run loaded) (ready : Sub.GenModel.EngineUserReady)
    (hist : AdmittedEdges loaded past s) (live : ∀ edge ∈ past, Ladder.exitStatus? edge.events = none)
    (site : ChildSyscallSite run j s jt st e)
    (number : e.context.get .rax &&& 0xffffffff = Lseek.number)
    (le : Syscalls.execute j.external Lseek.number (Engine.syscallArguments e.context) answers profileCpu =
      if answers = [] then .ok ⟨.returns value,kj,[]⟩ else .error (.input .extra))
    (re : Syscalls.execute s.external Lseek.number (Engine.syscallArguments e.context) answers profileCpu =
      if answers = [] then .ok ⟨.returns value,ks,[]⟩ else .error (.input .extra))
    (jc : kj.current = some run.tid) (jfound : kj.task? run.tid = some jt)
    (sc : ks.current = some run.tid) (sfound : ks.task? run.tid = some st)
    (jpipes : kj.pipes = j.external.pipes) (spipes : ks.pipes = s.external.pipes)
    (areas : Rseq.areasKept s.external ks = true)
    (effect : ChildExternal run.tid run.sink soloPorts.sink (LiveFiles run.tid 7) kj ks)
    (files : OpenAgree run.tid kj ks)
    (actual : Engine.step P j (.reply answers) = .next finish events) :
    ReplyPair run j s finish answers events := by
  let je : PendingEntry j run.tid jt e := ⟨site.joint.current,site.joint.found,site.joint.phase,site.joint.filters⟩
  let se : PendingEntry s run.tid st e := ⟨site.solo.current,site.solo.found,site.solo.phase,site.solo.filters⟩
  obtain ⟨out,ran,guard⟩ := je.accepted actual
  rw [number,le] at ran
  split at ran
  next empty =>
    obtain rfl := Except.ok.inj ran
    have jrun : Syscalls.execute j.external (e.context.get .rax &&& 0xffffffff)
        (Engine.syscallArguments e.context) answers (Engine.cpuInfo P) = .ok ⟨.returns value,kj,[]⟩ := by
      simpa only [number,ite_eq_left empty] using le
    have srun : Syscalls.execute s.external (e.context.get .rax &&& 0xffffffff)
        (Engine.syscallArguments e.context) answers (Engine.cpuInfo P) = .ok ⟨.returns value,ks,[]⟩ := by
      simpa only [number,ite_eq_left empty] using re
    have normal := accepted_return_normal je jrun actual
    have retJ : ReturningReply j run.tid e answers kj jt e value [] :=
      ⟨jrun,jc,jfound,site.joint.phase,site.joint.quiet,site.joint.refresh,guard⟩
    have retS : ReturningReply s run.tid e answers ks st e value [] :=
      ⟨srun,sc,sfound,site.solo.phase,site.solo.quiet,site.solo.refresh,areas⟩
    have sink : Llama2c.pipeBytes {j with external := kj} run.sink =
        Llama2c.pipeBytes {s with external := ks} soloPorts.sink := by
      simpa only [Llama2c.pipeBytes,KernelData.pipe?,jpipes,spipes] using site.related.ext.sink
    obtain ⟨real,other,matched,_⟩ := pair_returning_reply je se retJ retS normal site.related.ext.sink sink
    obtain ⟨rfl,rfl⟩ := Step.Result.next.inj (real.symm.trans actual)
    exact ⟨_,other,matched,returned_live site.related effect jfound sfound
      (eventOfReturn launch ready site hist live sc other) files⟩
  next => contradiction

/-- Copy of the private `seekPathPacket` (`EngineProjection.SeekStops`), over a descriptor
context: `lseek` on a description opened with `O_PATH` returns `EBADF` and changes nothing. -/
private theorem seekPathExecute {k : KernelData} {table} (d : DescriptorContext k table) {raw : RawArguments}
    (files : k.currentFileTable? = some table) (fd : (raw.arg1.setWidth 32).toNat = d.descriptor)
    (path : d.openFile.hasFlag OpenFlags.O_PATH = true) (no : NoKvm k)
    (current : k.currentTask?.isSome = true) (answers : List Answer) :
    Syscalls.execute k Lseek.number raw answers profileCpu =
      if answers = [] then .ok ⟨.returns Errno.EBADF.result,k,[]⟩ else .error (.input .extra) := by
  let ctx : Context := ⟨k,answers,[],none,profileCpu⟩
  let body := Outcome.returns <$> Lseek.execute (Lseek.Arguments.decode raw)
  have tableAt : getFileTable.run ctx = pure (table,ctx) := by
    simp [ctx,getFileTable,StateT.run_bind,files]
  have found : (descriptorContext? ctx.kernel table d.descriptor).run ctx = pure (some d,ctx) := by
    cases d with
    | mk n e f entry known => exact descriptorContext_run _ _ _ _ _ _ entry known
  have ran : body.run ctx = .ok (.returns Errno.EBADF.result,ctx) := by
    simp only [body,Lseek.execute,Lseek.Arguments.decode,StateT.run_map,StateT.run_bind,StateT.run_get,
      pure_bind,tableAt,fd,found,path,ite_true]
    rfl
  exact runOutcome_release_rest k k answers answers _ _ ran no.allKvmReferenced current

/-- The open descriptions agree after both machines set the offset of the same descriptor.
`offsetAgreeDesc` (`Src.GrowReadv`) for a fixed new offset. -/
theorem offsetSetAgree {tid : Tid} {j s : KernelData} {jt st : Task} {jtab stab : FileTable}
    (files : OpenAgree tid j s) (jfound : j.task? tid = some jt) (sfound : s.task? tid = some st)
    (jtabAt : j.fileTable? jt.fileTable = some jtab) (stabAt : s.fileTable? st.fileTable = some stab)
    (jalias : EngineFdAliases jtab) (salias : EngineFdAliases stab)
    (jd : DescriptorContext j jtab) (sd : DescriptorContext s stab) (same : jd.descriptor = sd.descriptor)
    (free : jd.descriptor ≠ 1 ∧ jd.descriptor ≠ 2) (n : Nat) :
    OpenAgree tid (j.setOpenFileOffset jd.entry.openFileId jd.openFile n)
      (s.setOpenFileOffset sd.entry.openFileId sd.openFile n) := by
  have leftSlot : jtab.descriptors[jd.descriptor]? = some jd.entry := jd.descriptorPresent
  have rightSlot : stab.descriptors[jd.descriptor]? = some sd.entry := by
    rw [same]; exact sd.descriptorPresent
  have off := files.agree jfound sfound jtabAt stabAt leftSlot rightSlot jd.openFilePresent sd.openFilePresent
  constructor
  intro x y ta tb idx ent file rowA rowB tabA tabB slot opened
  cases Option.some.inj (jfound.symm.trans rowA)
  cases Option.some.inj (sfound.symm.trans rowB)
  cases Option.some.inj (jtabAt.symm.trans tabA)
  cases Option.some.inj (stabAt.symm.trans tabB)
  by_cases equal : jd.descriptor = idx
  · subst idx
    cases Option.some.inj (rightSlot.symm.trans slot)
    simp only [KernelData.setOpenFileOffset,OpenFileTable.insert,Std.TreeMap.get?_eq_getElem?,
      Std.TreeMap.getElem?_insert_self,Option.some.injEq] at opened
    subst file
    exact ⟨_,{jd.openFile with offset := n},leftSlot,
      by simp [KernelData.setOpenFileOffset,OpenFileTable.insert],rfl,off.2⟩
  · have disjoint {tab : FileTable} {x y : DescriptorEntry} (aliases : EngineFdAliases tab)
        (xslot : tab.descriptors[jd.descriptor]? = some x) (yslot : tab.descriptors[idx]? = some y) :
        x.openFileId ≠ y.openFileId := by
      intro eq
      rcases aliases xslot yslot eq with h | ⟨h,_⟩ | ⟨h,_⟩
      · exact equal h
      · exact free.1 h
      · exact free.2 h
    have ds := disjoint salias rightSlot slot
    have old : s.openFiles.openFiles.get? ent.openFileId = some file := by
      simpa [KernelData.setOpenFileOffset,OpenFileTable.insert,Std.TreeMap.getElem?_insert,ds] using opened
    obtain ⟨je,jf,atJ,openedJ,fields⟩ := files.fromSolo jfound sfound jtabAt stabAt slot old
    have dj := disjoint jalias leftSlot atJ
    exact ⟨je,jf,atJ,by simpa [KernelData.setOpenFileOffset,OpenFileTable.insert,Std.TreeMap.getElem?_insert,dj] using openedJ,fields⟩

/-- The table of the selected task, from the current file table. -/
private theorem tableOfCurrent {k : KernelData} {tid : Tid} {t : Task} {table : FileTable}
    (cur : k.current = some tid) (found : k.task? tid = some t) (files : k.currentFileTable? = some table) :
    k.fileTable? t.fileTable = some table := by
  simpa only [KernelData.currentFileTable?,KernelData.currentTask?,cur,found,Option.bind_some] using files

/-- The descriptor table of the pending task has the engine's alias shape. -/
private theorem aliasesOf {k : KernelData} {tid : Tid} {t : Task} {table : FileTable} (rows : ChildFdRows tid k)
    (found : k.task? tid = some t) (tab : k.fileTable? t.fileTable = some table) : EngineFdAliases table := by
  obtain ⟨other,tab',found',atTab,aliases⟩ := rows
  cases Option.some.inj (found.symm.trans found')
  cases Option.some.inj (atTab.symm.trans tab)
  exact aliases

/-- `lseek(fd, 0, SEEK_CUR | SEEK_END)` on a regular file whose two sites agree on the size and
the bound. `lseek_file_pair` without its offset and bound hypotheses and without the agreement
after `SEEK_END`: the descriptor is neither 1 nor 2, so no other descriptor shares its
description. -/
theorem seekFileReply {b0 req weights} {run : ChildRun} {loaded past j s jt st e answers finish events}
    {size maximum : Nat}
    (launch : runqLaunch gateElf b0 req weights run loaded) (ready : Sub.GenModel.EngineUserReady)
    (hist : AdmittedEdges loaded past s) (live : ∀ edge ∈ past, Ladder.exitStatus? edge.events = none)
    (site : ChildSyscallSite run j s jt st e)
    (number : e.context.get .rax &&& 0xffffffff = Lseek.number)
    (jl : SeekFile j.external (Engine.syscallArguments e.context) size maximum)
    (sl : SeekFile s.external (Engine.syscallArguments e.context) size maximum) (origin : SeekOrigin)
    (zero : (Engine.syscallArguments e.context).arg2 = 0)
    (mode : (Engine.syscallArguments e.context).arg3.setWidth 32 = origin.whence)
    (free : ((Engine.syscallArguments e.context).arg1.setWidth 32).toNat ≠ 1 ∧
      ((Engine.syscallArguments e.context).arg1.setWidth 32).toNat ≠ 2)
    (actual : Engine.step P j (.reply answers) = .next finish events) :
    ReplyPair run j s finish answers events := by
  have offset := site.files.seek site.joint.current site.solo.current jl sl
  have value : origin.value jl.file.openFile.offset size maximum =
      origin.value sl.file.openFile.offset size maximum := by
    cases origin with
    | current => exact congrArg (BitVec.ofNat 64) offset
    | fileEnd => rfl
  have le := seek_execute site.joint jl origin zero mode answers
  rw [value] at le
  have re := seek_execute site.solo sl origin zero mode answers
  obtain ⟨jc,jfound,jpipes,_,_⟩ :=
    (privconst% ProvableZdr.Gate.TraceProofs.RegularSeek ProvableZdr.Gate.FrameProofs.seek_kernel) site.joint jl origin
  obtain ⟨sc,sfound,spipes,sareas,_⟩ :=
    (privconst% ProvableZdr.Gate.TraceProofs.RegularSeek ProvableZdr.Gate.FrameProofs.seek_kernel) site.solo sl origin
  have effect : ChildExternal run.tid run.sink soloPorts.sink (LiveFiles run.tid 7)
      (origin.kernel jl.file size maximum) (origin.kernel sl.file size maximum) :=
    (privconst% ProvableZdr.Gate.TraceProofs.ChildReplyHandlers ProvableZdr.Gate.FrameProofs.seek_effect)
      site.related.ext jl.file sl.file origin
  have files : OpenAgree run.tid (origin.kernel jl.file size maximum) (origin.kernel sl.file size maximum) := by
    cases origin with
    | current => exact site.files
    | fileEnd =>
      simp only [SeekOrigin.kernel]
      split
      · have jtab := tableOfCurrent site.joint.current site.joint.found jl.files
        have stab := tableOfCurrent site.solo.current site.solo.found sl.files
        exact offsetSetAgree site.files site.joint.found site.solo.found jtab stab
          (aliasesOf site.related.ext.extra.jointFds site.joint.found jtab)
          (aliasesOf site.related.ext.extra.soloFds site.solo.found stab)
          jl.file.toDescriptorContext sl.file.toDescriptorContext (jl.descriptor.symm.trans sl.descriptor)
          (by
            have at_ : jl.file.toDescriptorContext.descriptor =
                ((Engine.syscallArguments e.context).arg1.setWidth 32).toNat := jl.descriptor.symm
            rw [at_]; exact free) size
      · exact site.files
  exact seekReturnPair launch ready hist live site number le re jc jfound sc sfound jpipes spipes sareas
    effect files actual

/-- **`lseek` at a reached site**, with no site input. -/
theorem lseekReplyAtReached {b req weights run loaded j s jt st e past answers finish events}
    (replies : SoloSiteReplies) (launch : runqLaunch gateElf b req weights run loaded)
    (safe : Llama2c.PrefixConfined engineElf) (ready : Sub.GenModel.EngineUserReady)
    (site : ChildSyscallSiteSrc run loaded j s jt st e)
    (nr : (Engine.syscallNumber e.context).toNat = Llama2c.SYS_lseek)
    (hist : AdmittedEdges loaded past s) (live : ∀ x ∈ past, Ladder.exitStatus? x.events = none)
    (actual : Engine.step P j (.reply answers) = .next finish events) :
    ReplyPair run j s finish answers events := by
  have mask : e.context.get .rax &&& 0xffffffff = Lseek.number :=
    (maskedSyscallNumber e).trans (BitVec.eq_of_toNat_eq nr)
  have args := site.call.args
  rw [nr] at args
  change ((Engine.syscallArguments e.context).arg1 == 3 && (Engine.syscallArguments e.context).arg2 == 0 &&
      ((Engine.syscallArguments e.context).arg3 == Llama2c.SEEK_CUR ||
        (Engine.syscallArguments e.context).arg3 == Llama2c.SEEK_END) ||
    (Engine.syscallArguments e.context).arg1 == 0 &&
      (Engine.syscallArguments e.context).arg3 == Llama2c.SEEK_CUR) = true at args
  have used : ((Engine.syscallArguments e.context).arg1.setWidth 32).toNat ∈ ([0,1,2,3,4] : List Nat) := by
    rcases Bool.or_eq_true_iff.mp args with file | stdin
    · rw [beq_iff_eq.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp file).1).1]; decide
    · rw [beq_iff_eq.mp (Bool.and_eq_true_iff.mp stdin).1]; decide
  cases sl : descriptorFile? s run.tid ((Engine.syscallArguments e.context).arg1.setWidth 32).toNat with
  | none =>
    exact missingReplyPairOfReturn site
      (eventOfReturn launch ready site.toChildSyscallSite hist live site.solo.current) .seek mask used sl actual
  | some sf =>
    have target := site.targets _ used
    rw [sl,Option.map_some] at target
    obtain ⟨jf,jl,eq⟩ := Option.map_eq_some_iff.mp target
    have status : jf.status = sf.status := by
      have jrow := jl
      have srow := sl
      simp only [descriptorFile?,site.joint.found,site.solo.found,Option.bind_eq_bind,Option.bind_some,
        Option.bind_eq_some_iff] at jrow srow
      obtain ⟨ja,jtbl,je,jslot,jfile⟩ := jrow
      obtain ⟨sb,stbl,se,sslot,sfile⟩ := srow
      exact (site.files.agree site.joint.found site.solo.found jtbl stbl jslot sslot jfile sfile).2
    obtain ⟨stab,sfiles,sd,sfd,sfile⟩ := descriptorContextOf site.solo sl
    obtain ⟨jtab,jfiles,jd,jfd,jfile⟩ := descriptorContextOf site.joint jl
    have flags : jd.openFile.hasFlag OpenFlags.O_PATH = sd.openFile.hasFlag OpenFlags.O_PATH := by
      rw [jfile,sfile]
      simp only [OpenFile.hasFlag,status]
    cases path : sd.openFile.hasFlag OpenFlags.O_PATH with
    | true =>
      exact seekReturnPair launch ready hist live site.toChildSyscallSite mask
        (seekPathExecute jd jfiles jfd.symm (flags.trans path) site.joint.kvm
          (by simp [KernelData.currentTask?,site.joint.current,site.joint.found]) answers)
        (seekPathExecute sd sfiles sfd.symm path site.solo.kvm
          (by simp [KernelData.currentTask?,site.solo.current,site.solo.found]) answers)
        site.joint.current site.joint.found site.solo.current site.solo.found rfl rfl
        (areasKept_of_memory rfl rfl) site.related.ext site.files actual
    | false =>
      have jopen : jd.openFile.hasFlag OpenFlags.O_PATH = false := flags.trans path
      rcases Bool.or_eq_true_iff.mp args with file | stdin
      · have three : (Engine.syscallArguments e.context).arg1 = 3 :=
          beq_iff_eq.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp file).1).1
        have zero : (Engine.syscallArguments e.context).arg2 = 0 :=
          beq_iff_eq.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp file).1).2
        have whence := Bool.or_eq_true_iff.mp (Bool.and_eq_true_iff.mp file).2
        have fdThree : ((Engine.syscallArguments e.context).arg1.setWidth 32).toNat = 3 := by rw [three]; rfl
        have psafe : Llama2c.PrefixSafe loaded run.tid soloPorts := safe _ _ _ _ _ _ _ _ launch.2.1
        have cut := (extend_solo_prefix hist live []).1
        simp only [Ladder.trace,List.append_nil] at cut
        have opened := (ProvableZdr.Gate.LinuxLemmas.prefix_state psafe (past.map Edge.decision)).opened
        rw [cut] at opened
        obtain ⟨id,which,starget⟩ : ∃ id : FileId, (id = soloPorts.model ∨ id = soloPorts.tokenizer) ∧
            sf.target = .file id := by
          rcases opened 3 sf (fdThree ▸ sl) with ⟨bad,_⟩ | ⟨bad,_⟩ | ⟨kind,_⟩
          · cases bad
          · rcases bad with bad | bad <;> cases bad
          · rcases kind with kind | kind
            · exact ⟨_,.inl rfl,kind⟩
            · exact ⟨_,.inr rfl,kind⟩
        obtain ⟨jf',jl',jtarget⟩ := jointFileTarget site used sl starget
        obtain rfl := Option.some.inj (jl'.symm.trans jl)
        obtain ⟨bytes,jh,sh⟩ := modelFilesAgreeAt launch safe site hist live id which
        obtain ⟨jmd,jpages,jrow,jreg,jtmp,jcontents,_⟩ := jh
        obtain ⟨smd,spages,srow,sreg,stmp,scontents,_⟩ := sh
        have jsite : SeekFile j.external (Engine.syscallArguments e.context) bytes.length Llama2c.maxLfsFileSize :=
          ⟨jtab,⟨jd,id,jmd,by rw [jfile]; exact jtarget,jrow⟩,jfiles,jfd.symm,jopen,jreg,jtmp,
            jointFileLimit site id which jmd jrow,by
              show (j.external.fileSystem.contents.get? id).bind FileContents.size? = some bytes.length
              rw [jcontents]; rfl⟩
        have ssite : SeekFile s.external (Engine.syscallArguments e.context) bytes.length Llama2c.maxLfsFileSize :=
          ⟨stab,⟨sd,id,smd,by rw [sfile]; exact starget,srow⟩,sfiles,sfd.symm,path,sreg,stmp,
            soloFileLimit launch safe hist live which smd srow,by
              show (s.external.fileSystem.contents.get? id).bind FileContents.size? = some bytes.length
              rw [scontents]; rfl⟩
        obtain ⟨origin,mode⟩ : ∃ origin : SeekOrigin,
            (Engine.syscallArguments e.context).arg3.setWidth 32 = origin.whence := by
          rcases whence with h | h
          · exact ⟨.current,by rw [beq_iff_eq.mp h]; rfl⟩
          · exact ⟨.fileEnd,by rw [beq_iff_eq.mp h]; rfl⟩
        exact seekFileReply launch ready hist live site.toChildSyscallSite mask jsite ssite origin zero mode
          (by rw [fdThree]; decide) actual
      · have zeroFd : (Engine.syscallArguments e.context).arg1 = 0 :=
          beq_iff_eq.mp (Bool.and_eq_true_iff.mp stdin).1
        have current : (Engine.syscallArguments e.context).arg3 = Llama2c.SEEK_CUR :=
          beq_iff_eq.mp (Bool.and_eq_true_iff.mp stdin).2
        have fdZero : ((Engine.syscallArguments e.context).arg1.setWidth 32).toNat = 0 := by rw [zeroFd]; rfl
        have alive : st.exitWork = none := by simp [Task.exitWork,site.solo.phase]
        obtain ⟨table,entry,file,p,tab,slot,got,pipe⟩ :=
          (soloSiteAtPrefix replies launch safe hist live).stdio st site.solo.found alive 0 (by decide)
        have desc : descriptorFile? s run.tid 0 = some file := by
          simp only [descriptorFile?,site.solo.found,tab,slot,got,Option.bind_eq_bind,Option.bind_some]
        obtain rfl := Option.some.inj (desc.symm.trans (fdZero ▸ sl))
        have jpipe : jf.target =
            .pipe (if p = soloPorts.source then run.source else if p = soloPorts.sink then run.sink else p) := by
          simpa only [pipe,jointTarget] using eq
        exact queryReplyAt launch ready site.toChildSyscallSite (.seek (by rw [current]; rfl)) mask
          ⟨jtab,jfiles,jd,jfd.symm,_,jfile ▸ jpipe,jopen⟩ ⟨stab,sfiles,sd,sfd.symm,p,sfile ▸ pipe,path⟩
          hist live actual

end ProvableZdr.Gate.Proof.Extra.EngineReplay.Src
