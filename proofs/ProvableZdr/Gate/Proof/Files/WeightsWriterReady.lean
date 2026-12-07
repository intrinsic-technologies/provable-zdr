import ProvableZdr.Gate.Proof.Files.WeightsBufferAccess

namespace ProvableZdr.Gate.Proof.Files
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls LinuxUser.Syscalls.Files

/-- Values selected by the VFS before the soft-limit test. The two arms use
the same descriptor, effective position, task, limit, and source memory. -/
structure WriterFileChecks (k : KernelData) (raw : RawArguments) {table : FileTable}
    (file : Write.FileTarget.Context k table) (known : WriteKnownContext k file.toTransfer) : Prop where
  tableFound : k.currentFileTable? = some table
  selected : k.currentSpace? = some file.space
  descriptor : file.descriptor = (raw.arg1.setWidth 32).toNat
  buffer : file.buffer = raw.arg2.toNat
  count : file.request = raw.arg3.toNat
  range : AddressSpace.isUserRange file.buffer file.request = true
  modeled : reachesDevtmpfsFile file.metadata = false
  directIo : (file.openFile.hasFlag OpenFlags.O_DIRECT &&
    !(implementationOf file.metadata).any (·.buffersDirectIo)) = false
  immutableAllowed : file.metadata.immutable = false ∨
    ∃ implementation, implementationOf file.metadata = some implementation ∧
      implementation.refusesImmutable = false
  task : ∃ t, k.currentTask? = some t ∧ t.credentials = file.credentials
  limit : ∃ p, k.currentProcess? = some p ∧ p.limits.get? RLIMIT_FSIZE = some file.limit
  ceiling : 0 < file.request → known.effectivePosition < writeMaximum file.openFile file.metadata.maxBytes.toOption
  seals : sealRefuses file.metadata.seals known.size known.effectivePosition
    (truncatedCount file.openFile file.metadata.maxBytes.toOption file.limit known.effectivePosition file.request) = false
  identities : k.hostFacts.fileIdentitiesMapped = .known true
  access : ∀ n ≤ file.request, VM.AccessOk k .read file.buffer n
  frame : VM.FileWriteInvariant k file.file known.size known.pages

/-- Construct the scalar write checks from the saved PID-1 arguments, the
open file's source facts and its VM invariant. The selected address space and
read access for each BSS prefix come from the measured image. -/
theorem writer_checks_of_file_source {h s w u es answers c} {j n ps lim}
    (inv : Invariant installed h s w)
    (call : (Edge.mk s (.reply answers) u es).call = some c) (parent : c.tid = pid1)
    {opened : OpenFile} (fd : (Edge.mk s (.reply answers) u es).callFile c = some opened)
    (target : opened.target = .file 7)
    (remaining : c.args.arg3.toNat ≤ chunkSize j)
    (pointer : c.args.arg2 = 0x4510c0 + BitVec.ofNat 64 (chunkSize j - c.args.arg3.toNat))
    (status : opened.status = 0x8001) (offset : opened.offset ≤ weightsBytes)
    {md : FileMetadata} (metadata : s.external.fileSystem.metadata.get? 7 = some md)
    (regular : md.kind = .regular) (tmpfs : md.fileSystemType = some .tmpfs)
    (maxBytes : md.maxBytes = .known (.exact (2^63-1))) (seals : md.seals = .unknown)
    (inherited : ∀ p, s.external.process? .namespaceInit = some p → p.limits.get? RLIMIT_FSIZE = some lim)
    (identities : s.external.hostFacts.fileIdentitiesMapped = .known true)
    (storage : VM.FileWriteInvariant s.external 7 n ps) :
    ∃ (table : FileTable) (file : Write.FileTarget.Context s.external table)
      (known : WriteKnownContext s.external file.toTransfer),
      file.file = 7 ∧ file.limit = lim ∧ known.effectivePosition = opened.offset ∧
      WriterFileChecks s.external c.args file known := by
  have active : s.external.current = some pid1 := (actor_of_call call).trans (congrArg some parent)
  have ⟨lo,hi⟩ := weights_writer_buffer_bounds remaining pointer
  obtain ⟨sp,space,_⟩ := weights_bss_readable inv active _ _ lo hi 0 (Nat.zero_le _)
  change descriptorFile? s c.tid _ = some opened at fd
  rw [parent] at fd
  simp only [descriptorFile?,Option.bind_eq_bind,Option.bind_eq_some_iff] at fd
  obtain ⟨t,found,table,tab,entry,number,description⟩ := fd
  obtain ⟨init,initFound,group,_⟩ := inv.endpoint.pid1Process.task
  cases Option.some.inj (found.symm.trans initFound)
  obtain ⟨p,present,_⟩ := inv.endpoint.pid1Process.group
  have current : s.external.currentTask? = some t := by simp [KernelData.currentTask?,active,found]
  have process : s.external.currentProcess? = some p := by simp [KernelData.currentProcess?,current,group,present]
  have noAppend : opened.hasFlag OpenFlags.O_APPEND = false := by rw [OpenFile.hasFlag,status]; decide
  have large : opened.hasFlag OpenFlags.O_LARGEFILE = true := by rw [OpenFile.hasFlag,status]; decide
  have writable : opened.Writable := by unfold OpenFile.Writable OpenFile.hasFlag; rw [status]; decide
  have endPos : opened.offset + c.args.arg3.toNat ≤ 2^63-1 := by change opened.offset ≤ 7160348928 at offset; omega
  let file : Write.FileTarget.Context s.external table := {
    descriptor := (c.args.arg1.setWidth 32).toNat, entry := entry, openFile := opened
    descriptorPresent := number, openFilePresent := description, file := 7, metadata := md
    targetIsFile := target, metadataPresent := metadata, space := sp, limit := lim
    credentials := t.credentials, buffer := c.args.arg2.toNat, request := c.args.arg3.toNat
    writable := writable, rangeValid := endPos }
  let known : WriteKnownContext s.external file.toTransfer := ⟨n,ps,regular,storage.contents⟩
  have pos : known.effectivePosition = opened.offset := by
    change (if opened.hasFlag OpenFlags.O_APPEND then n else opened.offset) = _
    rw [noAppend]; rfl
  refine ⟨table,file,known,rfl,rfl,pos,?_,space,rfl,rfl,rfl,?_,?_,?_,?_,⟨t,current,rfl⟩,
    ⟨p,process,inherited p present⟩,?_,?_,identities,?_,storage⟩
  · simp [KernelData.currentFileTable?,current,tab]
  · change AddressSpace.isUserRange c.args.arg2.toNat c.args.arg3.toNat = true
    simp only [AddressSpace.isUserRange,Bool.and_eq_true,decide_eq_true_eq]
    change _ ≤ 140737488351232 ∧ _ ≤ 140737488351232 - _
    omega
  · change reachesDevtmpfsFile md = false
    rw [reachesDevtmpfsFile,tmpfs]; rfl
  · have direct : opened.hasFlag OpenFlags.O_DIRECT = false := by rw [OpenFile.hasFlag,status]; decide
    change (opened.hasFlag OpenFlags.O_DIRECT && _) = false
    rw [direct]; rfl
  · refine .inr ⟨.shmem,?_,rfl⟩
    change md.fileSystemType.bind (·.properties.implementation) = _
    rw [tmpfs]; rfl
  · intro _
    change known.effectivePosition < writeMaximum opened md.maxBytes.toOption
    rw [pos,writeMaximum,large,maxBytes]
    change opened.offset < 2^63-1
    change opened.offset ≤ 7160348928 at offset
    omega
  · change sealRefuses md.seals _ _ _ = false
    rw [seals]
    generalize truncatedCount _ _ _ _ _ = count
    cases count <;> rfl
  · exact weights_bss_access_ok inv active _ _ lo hi

/-- Construct the regular-transfer witness on precisely the passing arm of
the soft-limit test, including a short transfer below a finite limit. -/
theorem WriterFileChecks.ready {h s w table raw} (inv : Invariant installed h s w)
    {file : Write.FileTarget.Context s.external table} {known : WriteKnownContext s.external file.toTransfer}
    (checks : WriterFileChecks s.external raw file known)
    (passed : ¬ FileSizeExceeded file.limit known.effectivePosition file.request) :
    ∃ r : WriteRegularContext s.external file.toTransfer, VM.RegularWriteReady s.external raw file r := by
  let r : WriteRegularContext s.external file.toTransfer := { known with
    limitPassed := passed
    readablePrefix := _, readablePrefix_eq := rfl
    bound := _, bound_eq := rfl }
  exact ⟨r, checks.tableFound, checks.selected, checks.descriptor, checks.buffer, checks.count,
    checks.range, checks.modeled, checks.directIo, checks.immutableAllowed, checks.task, checks.limit, checks.ceiling, checks.seals, checks.identities,
    checks.access, checks.frame, inv.endpoint.noKvm⟩

end ProvableZdr.Gate.Proof.Files
