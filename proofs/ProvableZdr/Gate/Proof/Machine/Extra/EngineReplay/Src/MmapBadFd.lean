import ProvableZdr.Gate.LinuxLemmas.Mmap
import ProvableZdr.Gate.Proof.EngineProjection.CheckpointOutcome
import ProvableZdr.Gate.Proof.EngineProjection.CheckpointDecode
import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.VmReply

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay.Src
open Spec Spec.Gate ProvableZdr.Gate.FrameProofs LinuxUserPrelude EngineProjectionCases
open LinuxUser LinuxUserProofs LinuxUserProofs.EngineProjection LinuxUserProofs.VM
open LinuxUser.Syscalls LinuxUser.Syscalls.Files LinuxUser.Syscalls.Memory

/-- A missing description and an O_PATH regular description both select EBADF
after the placement parser has consumed its answer. -/
private theorem badBody {k : KernelData} {task table}
    (current : k.currentTask? = some task) (space : k.currentSpace? = some (LinuxUserProofs.Memory.space k))
    (files : k.currentFileTable? = some table)
    (descriptor : Option (DescriptorContext k table))
    (lookup : ∀ c : Context, (descriptorContext? k table 3).run c = pure (descriptor,c))
    (refused : ∀ d, descriptor = some d → d.openFile.hasFlag OpenFlags.O_PATH = true ∧ ∃ f, d.openFile.target = .file f)
    (answers : List Answer) (cpu : CpuInfo) :
    let c : Context := {kernel := k,answers,cpu}
    (Mmap.execute checkpointArgs).run c =
      ((Mmap.Choice.read (LinuxUserProofs.Memory.space k) k.placementFloor checkpointArgs
        (Mmap.Form.ofFile checkpointArgs true true)).run c >>= fun out => .ok (Errno.EBADF.result,out.2)) := by
  let c : Context := {kernel := k,answers,cpu}
  have getFd := lookup c
  have dispatch : (Mmap.execute checkpointArgs).run c = (Mmap.executeFile checkpointArgs).run c := by
    have fixed : checkpointArgs.replaces = false := rfl
    have anon : checkpointArgs.hasFlag Mmap.Arguments.MAP_ANONYMOUS = false := rfl
    have ordinary : Mmap.supported checkpointArgs = false := rfl
    have grows : Mmap.growsDownSupported checkpointArgs = false := rfl
    have fd : checkpointArgs.descriptor.toNat % 2^32 = 3 := rfl
    simp only [Mmap.execute,getCurrentTask,getFileTable,StateT.run_bind,StateT.run_get,StateT.run_pure,
      show c.kernel = k from rfl,current,files,fixed,Bool.false_and,Bool.false_eq_true,anon,Bool.not_false,
      ↓reduceIte,pure_bind,fd]
    rw [getFd]
    cases d : descriptor with
    | none => simp only [pure_bind,ordinary,grows,Bool.not_false,↓reduceIte]
    | some x =>
      obtain ⟨_,f,target⟩ := refused x d
      simp only [pure_bind,FileOperations.mmapRoute,target,ordinary,grows,Bool.not_false,↓reduceIte]
  have source : (Mmap.Source.resolve k table checkpointArgs).run c = .ok (.badDescriptor,c) := by
    unfold Mmap.Source.resolve
    rw [StateT.run_bind,show checkpointArgs.descriptor.toNat % 2^32 = 3 from rfl,getFd]
    cases d : descriptor with
    | none => rfl
    | some x => simp only [pure_bind,(refused x d).1,ite_true]; rfl
  change (Mmap.execute checkpointArgs).run c = _
  rw [dispatch]
  have supported : Mmap.fileSupported checkpointArgs = true := rfl
  have aligned : checkpointArgs.offset.toNat % BackingStore.pageSize = 0 := rfl
  simp only [Mmap.executeFile,supported,Bool.not_true,Bool.false_eq_true,↓reduceIte,getCurrentTask,getAddressSpace,
    getFileTable,StateT.run_bind,StateT.run_get,StateT.run_pure,show c.kernel = k from rfl,current,space,files,
    aligned,bne_self_eq_false,pure_bind]
  change ((Mmap.Source.resolve k table checkpointArgs).run c >>= _) = _
  rw [source]
  change ((Mmap.Choice.read (LinuxUserProofs.Memory.space k) k.placementFloor checkpointArgs
    (Mmap.Form.ofFile checkpointArgs true true)).run c >>= _) = _
  rcases decodeNonreplacing k checkpointArgs (Mmap.Form.ofFile checkpointArgs true true) rfl answers cpu with
    ⟨err,failed⟩ | ⟨ch,rest,packet⟩
  · rw [failed]; rfl
  · subst answers
    dsimp only [c]
    rw [ProvableZdr.Gate.Proof.EngineProjectionCases.mmapReadAnswers]
    rfl

private abbrev badFd (k : KernelState) (tid : Tid) :=
  ∀ f, descriptorFile? k tid 3 = some f → f.hasFlag OpenFlags.O_PATH = true ∧ ∃ inode, f.target = .file inode

private theorem badDecode {k : KernelState} {tid t e} (p : StartupCall.Pending k tid t e)
    (vm : k.external.currentSpace? = some (LinuxUserProofs.Memory.space k.external)) (rows : ChildFdRows tid k.external)
    (bad : badFd k tid) (answers : List Answer) (cpu : CpuInfo) :
    let c : Context := {kernel := k.external,answers,cpu}
    (Mmap.execute checkpointArgs).run c =
      ((Mmap.Choice.read (LinuxUserProofs.Memory.space k.external) k.external.placementFloor checkpointArgs
        (Mmap.Form.ofFile checkpointArgs true true)).run c >>= fun out => .ok (Errno.EBADF.result,out.2)) := by
  obtain ⟨_,tab,task,table,_⟩ := rows
  cases Option.some.inj (task.symm.trans p.found)
  have files : k.external.currentFileTable? = some tab := by simp [KernelData.currentFileTable?,pendingTask p,table]
  cases slot : tab.descriptors.get? 3 with
  | none =>
      exact badBody (pendingTask p) vm files none (fun c => descriptorContext_run_none _ _ _ c slot)
        (by simp) answers cpu
  | some ent =>
    cases opened : k.external.openFiles.openFiles.get? ent.openFileId with
    | none =>
        exact badBody (pendingTask p) vm files none (fun c => descriptorContext_run_dangling _ _ _ _ c slot opened)
          (by simp) answers cpu
    | some f =>
      apply badBody (pendingTask p) vm files (some ⟨3,ent,f,slot,opened⟩)
        (fun c => descriptorContext_run _ _ _ _ _ c slot opened) _ answers cpu
      intro d hd
      cases Option.some.inj hd
      exact bad f (by simpa only [descriptorFile?,p.found,table,Option.bind_eq_bind,Option.bind_some,slot] using opened)

/-- Pair EBADF after parsing the checkpoint placement on the two selected spaces. -/
theorem badMmapReply {b req weights run loaded j s jt st e answers finish events past}
    (launch : runqLaunch gateElf b req weights run loaded) (safe : Llama2c.PrefixSafe loaded run.tid soloPorts)
    (ready : Sub.GenModel.EngineUserReady) (site : ChildSyscallSite run j s jt st e)
    (nr : e.context.get .rax &&& 0xffffffff = Mmap.number) (raw : Engine.syscallArguments e.context = checkpointRaw)
    (left : badFd j run.tid) (right : badFd s run.tid) (hist : AdmittedEdges loaded past s)
    (live : ∀ x ∈ past, Ladder.exitStatus? x.events = none)
    (actual : Engine.step P j (.reply answers) = .next finish events) : ReplyPair run j s finish answers events := by
  let je : PendingEntry j run.tid jt e := ⟨site.joint.current,site.joint.found,site.joint.phase,site.joint.filters⟩
  obtain ⟨result,accepted,_⟩ := je.accepted actual
  rw [nr,raw] at accepted
  obtain ⟨rho,ja,sb,pages⟩ := vmRows site
  let body := Outcome.returns <$> Mmap.execute checkpointArgs
  have leftBody := badDecode site.joint ja site.related.ext.extra.jointFds left answers profileCpu
  rcases decodeNonreplacing j.external checkpointArgs (Mmap.Form.ofFile checkpointArgs true true) rfl answers profileCpu with
    ⟨err,failed⟩ | ⟨choice,rest,packet⟩
  · have stop : Syscalls.execute j.external Mmap.number checkpointRaw answers profileCpu = .error (.input err) :=
      runOutcome_release_error _ _ body _ (by rw [StateT.run_map,leftBody,failed]; rfl)
    rw [stop] at accepted; contradiction
  · have withChoice {k : KernelState} {t : Task} (p : StartupCall.Pending k run.tid t e)
        (vm : k.external.currentSpace? = some (LinuxUserProofs.Memory.space k.external))
        (rows : ChildFdRows run.tid k.external) (bad : badFd k run.tid)
        (ch : Mmap.Choice (LinuxUserProofs.Memory.space k.external) k.external.placementFloor checkpointArgs
          (Mmap.Form.ofFile checkpointArgs true true)) (found : answers = ch.toAnswers ++ rest) :
        Syscalls.execute k.external Mmap.number checkpointRaw answers profileCpu =
        if rest = [] then .ok ⟨.returns Errno.EBADF.result,k.external,[]⟩ else .error (.input .extra) := by
      refine runOutcome_release_rest (cpu' := profileCpu) (growths := none) _ _ answers rest body _ ?_ p.kvm.allKvmReferenced (Option.isSome_of_eq_some (pendingTask p))
      dsimp only [body]
      rw [StateT.run_map,badDecode p vm rows bad,found,ProvableZdr.Gate.Proof.EngineProjectionCases.mmapReadAnswers]
      rfl
    have low := ProvableZdr.Gate.LinuxLemmas.placementFloor_congr site.related.ext.extra.repair.minimum
    have jr := withChoice site.joint ja site.related.ext.extra.jointFds left choice packet
    have sr := withChoice site.solo sb site.related.ext.extra.soloFds right (pages.mmapChoice low choice)
      (by simpa only [pages.mmap_answers low choice] using packet)
    by_cases empty : rest = []
    · simp only [empty,ite_true] at jr sr
      exact vmReply launch safe ready site hist live (by simpa only [raw,nr] using jr)
        (by simpa only [raw,nr] using sr) (vmIdentity site) site.related.ext.extra.inode actual
    · simp only [jr,empty,ite_false] at accepted; contradiction

end ProvableZdr.Gate.Proof.Extra.EngineReplay.Src
