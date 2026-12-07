import ProvableZdr.Gate.Proof.EngineProjection.FileBacked.MmapEffect
import ProvableZdr.Gate.Proof.EngineProjection.FileBacked.Pending

namespace ProvableZdr.Gate.Proof.EngineProjectionCases.FileBacked
open Spec Spec.Gate ProvableZdr.Gate.FrameProofs LinuxUser LinuxUserProofs Extra.EngineReplay
open LinuxUser.Syscalls LinuxUser.Syscalls.Memory

private theorem regionTask {k u tid id} (eq : regionView tid id k = regionView tid id u) :
    (k.task? tid).map Task.space = (u.task? tid).map Task.space := congrArg Prod.fst eq

private theorem regionRows {k u tid id} (eq : regionView tid id k = regionView tid id u) :
    (k.space? id).map AddressSpace.regions = (u.space? id).map AddressSpace.regions := congrArg Prod.snd eq

private theorem fileEntry {c last : Context} {v tid t} {a : Mmap.Arguments} (current : c.kernel.currentTask? = some t)
    (sel : c.kernel.current = some tid) (files : SoloFileRows tid c.kernel)
    (file : a.hasFlag Mmap.Arguments.MAP_ANONYMOUS = false)
    (ran : (Mmap.execute a).run c = .ok (v,last)) : (Mmap.executeFile a).run c = .ok (v,last) := by
  unfold Mmap.execute at ran
  simp only [getCurrentTask,StateT.run_bind,StateT.run_get,StateT.run_pure,current,pure_bind] at ran
  split at ran <;> try contradiction
  simp only [file,Bool.not_false,ite_true,Mmap.supported,Mmap.growsDownSupported,Bool.false_and] at ran
  cases table : c.kernel.currentFileTable? with
  | none =>
    simp only [getFileTable,StateT.run_bind,StateT.run_get,table,pure_bind] at ran
    contradiction
  | some ft =>
    let n := a.descriptor.toNat % 2^32
    have lookup : ∃ d, (LinuxUser.Syscalls.Files.descriptorContext? c.kernel ft n).run c = .ok (d,c) := by
      unfold LinuxUser.Syscalls.Files.descriptorContext?
      split <;> first | exact ⟨_,rfl⟩ | split <;> exact ⟨_,rfl⟩
    obtain ⟨d,found⟩ := lookup
    simp only [getFileTable,StateT.run_bind,StateT.run_get,StateT.run_pure,table,pure_bind,
      show a.descriptor.toNat % 2^32 = n from rfl,found] at ran
    cases d with
    | none => exact ran
    | some desc =>
      have targets := (privconst% ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.SoloRead
        ProvableZdr.Gate.Proof.Extra.EngineReplay.SoloIO.transferRows) (ctx := c) sel files table desc
      rcases targets with ⟨p,target⟩ | ⟨f,target⟩ <;>
        simpa only [bind,Except.bind,LinuxUser.Syscalls.Files.FileOperations.mmapRoute,target] using ran

private theorem body {c last : Context} {v tid t} (raw : RawArguments)
    (current : c.kernel.currentTask? = some t) (sel : c.kernel.current = some tid)
    (files : SoloFileRows tid c.kernel) (layout : KernelLayout c.kernel)
    (ok : Llama2c.mmapOk raw = true)
    (ran : (Mmap.execute (.decode raw)).run c = .ok (v,last)) :
    KernelLayout last.kernel ∨
      raw.arg2 = BitVec.ofNat 64 Llama2c.ckptLen ∧ raw.arg6 = 0 ∧
      ∃ sp f addr write, c.kernel.space? t.space = some sp ∧
        last.kernel = Mmap.mapFilePages c.kernel t.space (.decode raw) f addr write ⟨0,Nat.zero_le _⟩ := by
  rcases Bool.or_eq_true_iff.mp ok with model | anonymous
  · simp only [Bool.and_eq_true,beq_iff_eq] at model
    obtain ⟨⟨⟨⟨⟨_,len⟩,prot⟩,flags⟩,_⟩,off⟩ := model
    have file : (Mmap.Arguments.decode raw).hasFlag Mmap.Arguments.MAP_ANONYMOUS = false := by
      change (raw.arg4 &&& _ != 0) = false
      rw [flags]; decide
    have supp : Mmap.fileSupported (.decode raw) = true := by
      simp only [Mmap.fileSupported,Mmap.Arguments.hasFlag,Mmap.Arguments.mappingType,Mmap.Arguments.decode,flags]
      decide
    have zero : Mmap.populatesCopies (.decode raw) = false := by
      simp only [Mmap.populatesCopies,Mmap.populates,Mmap.Arguments.hasFlag,Mmap.Arguments.decode,flags]
      rfl
    have noExec : (Mmap.Arguments.decode raw).permissions.execute = false := by
      change (protectionPermissions raw.arg3).execute = false
      rw [prot]; decide
    rcases mappedFile layout current supp off zero noExec (fileEntry current sel files file ran) with h | installed
    · exact .inl h
    · exact .inr ⟨len,off,installed⟩
  · simp only [Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at anonymous
    have flags := anonymous.1.1.2
    have anon : (Mmap.Arguments.decode raw).hasFlag Mmap.Arguments.MAP_ANONYMOUS = true := by
      change (raw.arg4 &&& _ != 0) = true
      rcases flags with eq | eq <;> rw [eq] <;> decide
    exact .inl ((privconst% ProvableZdr.Gate.Proof.CrossTask ProvableZdr.Gate.Proof.anonMmapResultWith)
      (P := KernelLayout) anon (.inl (runq_anonymous_mmap_supported raw flags))
      (fun slot sp choice => anonEffect layout slot sp _ choice) ran)

theorem mmapLayout {gate b req weights run loaded}
    (launch : runqLaunch gate b req weights run loaded)
    (safe : Llama2c.PrefixSafe loaded run.tid soloPorts)
    (ordinary : run.tid.toProcessId ≠ .namespaceInit) : MmapLayout loaded run.tid := by
  intro s ans u es pre call r hist prior _ ok layout after returned ran done_ step live
  obtain ⟨v,outcome⟩ := returned
  have completed := completeMeta ordinary after outcome live done_
  let raw := Engine.syscallArguments call.entry.context
  obtain ⟨value,last,slot,post,execute,_,release,atResult⟩ := Files.dispatch_return
    (body := fun raw => Mmap.execute (.decode raw)) (nr := 9) rfl ran
  have current : s.external.currentTask? = some call.task := by
    simp only [KernelData.currentTask?,call.selected,Option.bind_some,TaskAt.lookup call.toTaskAt]
    rfl
  have files : SoloFileRows run.tid s.external := SoloFileRows.atPrefix safe hist prior
  rcases body (c := ⟨s.external,ans,[],none,Engine.cpuInfo P⟩) raw current call.selected files layout ok execute with preserved | ⟨len,off,sp,file,address,write,row,installed⟩
  · exact (completed.1 (atResult ▸ preserved.release release)).live
  let mapped := Mmap.mapFilePages s.external call.task.space (.decode raw) file address write ⟨0,Nat.zero_le _⟩
  change last.kernel = mapped at installed
  have empty : last.kernel.drivers.kvm.vms = {} := by
    rw [installed]
    simp only [mapped,Mmap.mapFilePages,Nat.zero_mul,KernelData.copyFilePages,ite_true]
    rw [(BssStep.syncFile_meta ..).2.2.2.2.1]; exact layout.1
  have tasks : mapped.tasks = s.external.tasks := by
    simp only [mapped,Mmap.mapFilePages,Nat.zero_mul,KernelData.copyFilePages,ite_true]
    rw [(BssStep.syncFile_meta ..).1]; rfl
  have sweep := sweepSame empty release
  have same : regionView run.tid call.task.space u.external = regionView run.tid call.task.space mapped := by
    rw [completed.2,atResult]
    have table : post.kernel.spaces = mapped.spaces := (congrArg (fun p => p.1.1) sweep).trans (congrArg KernelData.spaces installed)
    have ts : post.kernel.tasks = mapped.tasks := (congrArg (fun p => p.2.1) sweep).trans (congrArg KernelData.tasks installed)
    simp only [regionView,KernelData.task?,KernelData.space?,table,ts]
  have nonempty : Range.pageCount (Mmap.Arguments.decode raw).length ≠ 0 := by
    change Range.pageCount raw.arg2 ≠ 0
    rw [len]; decide +kernel
  obtain ⟨sp',reg,installedRow,first,kind⟩ := installed_file_region row (.decode raw) file address write nonempty
  have taskAt : mapped.task? run.tid = some call.task := by
    change mapped.tasks.get? run.tid = some call.task
    rw [tasks]
    exact TaskAt.lookup call.toTaskAt
  have finalTask := regionTask same
  have finalRegion := regionRows same
  rw [taskAt,Option.map_some] at finalTask
  rw [show mapped.space? call.task.space = some sp' from installedRow,Option.map_some] at finalRegion
  obtain ⟨t,atT,id⟩ := Option.map_eq_some_iff.mp finalTask
  obtain ⟨now,atSpace,regs⟩ := Option.map_eq_some_iff.mp finalRegion
  have witness := ((safe_after_decision safe hist prior step).mapped t now atT (id ▸ atSpace)).1
  have inode : file = soloPorts.model := (witness _ reg _ (regs ▸ first) kind).2.1
  subst file
  obtain ⟨pages,content,dense⟩ := checkpointExtent launch safe hist prior
  have before : KernelLayout last.kernel := installed ▸ kernelInstall layout _ content dense len off address write
  exact (completed.1 (atResult ▸ before.release release)).live

end ProvableZdr.Gate.Proof.EngineProjectionCases.FileBacked
