import ProvableZdr.Gate.Proof.Machine.Extra.EngineReplay.Src.OpenChoice
import ProvableZdr.Gate.Proof.Machine.ChildPipe
import ProvableZdr.Gate.TraceProofs.ChildReplyHandlers

namespace ProvableZdr.Gate.Proof.Extra.EngineReplay.Src
open Spec Spec.Gate ProvableZdr.Gate.FrameProofs LinuxUser LinuxUser.Syscalls LinuxUser.Syscalls.Files
open LinuxUser.FileTable LinuxUserProofs LinuxUserProofs.VM

abbrev openRequest (p mode : BitVec 64) : Open.Request := Open.Request.build At.AT_FDCWD p Llama2c.openFlagsRO mode

theorem openRequest_flags (p mode : BitVec 64) : (openRequest p mode).flags = 0x8000 := by
  change (openRequest 0 0).flags = 0x8000
  decide +kernel

structure OpenReads (k : KernelData) (r : Open.Resources) : Prop where
  intro ::
  read : ∃ task proc, k.currentTask? = some task ∧ k.currentProcess? = some proc ∧
    (Open.nofileLimit proc).toOption = some r.descriptorLimit ∧ k.currentSpace? = some r.space ∧
    k.currentFileTable? = some r.fileTable ∧ k.currentFsContext? = some r.fsContext ∧
    r = ⟨r.space, r.fileTable, r.fsContext, task.credentials, task.fileTable, r.descriptorLimit, k.descriptorCeilingNat⟩

private abbrev releaseFile (file : FileId) : OpenFile := ⟨.file file,0,0x8000⟩

/-- Pure observations used by a read-only open of an existing file on one side. -/
structure OpenLookupAt (k : KernelData) (r : Open.Resources) (q : Open.Request) (file : FileId) where
  path : List UInt8
  inode : FileMetadata
  prepared : Open.prepare k r q = .ready path
  lookup : Open.lookup k r q path = .existing file inode
  opened : Open.openTarget k q file inode = .ok (.file file,k)
  ordinary : q.flags = 0x8000
  noTruncate : ∀ device, q.truncates device = false

theorem openEffect {k r q file} (f : OpenLookupAt k r q file) (c : Open.Choice k r q) :
    match openOutcome c with
    | .failed error => Open.effect k r q c = .returning error.result k
    | .opened d => Open.effect k r q c = .returning (BitVec.ofNat 64 d)
        (k.installOpenFile r.fileTableId d (releaseFile file) false) := by
  cases c with
  | openedExisting res path cp id md found _ target kernel opened =>
    cases f.prepared.symm.trans cp
    cases f.lookup.symm.trans found
    cases f.opened.symm.trans opened
    change Effect.returning (BitVec.ofNat 64 res.descriptor)
      ((if q.truncates (k.fileSystem.isDeviceNode file) && f.inode.kind == .regular then
        k.truncateFile file 0 r.credentials else k).installOpenFile r.fileTableId res.descriptor
          ⟨.file file,0,Open.openStatus q.flags⟩ (q.flags &&& OpenFlags.O_CLOEXEC != 0)) = _
    rw [f.noTruncate, f.ordinary]
    rfl
  | created res path cp parent name md found ino fresh =>
    cases f.prepared.symm.trans cp
    rw [f.lookup] at found; contradiction
  | failed err failure =>
    cases failure with
    | createdAfterLookup _ path cp _ _ _ found _ _ _ _ =>
      cases f.prepared.symm.trans cp
      rw [f.lookup] at found; contradiction
    | truncation _ _ _ id md _ requested _ _ _ =>
      rw [f.noTruncate] at requested; contradiction
    | _ => rfl


end ProvableZdr.Gate.Proof.Extra.EngineReplay.Src
