import ProvableZdr.Llama2c.Musl.Stdio.OpenReady
import LinuxUserProofs.Musl.Open.Proof

namespace ProvableZdr.Llama2c.Musl.Stdio.OpenLookup
open X86 LinuxUser LinuxUser.Syscalls LinuxUser.Syscalls.Files LinuxUserProofs LinuxUserProofs.VM Spec Spec.Llama2c

abbrev releaseFile (id : FileId) : OpenFile := ⟨.file id,0,0x8000⟩

/-- A failed release open returns an ordinary errno and preserves the kernel. -/
def Failed (k : KernelData) (v : BitVec 64) (dst : KernelData) : Prop :=
  ∃ err : { e : Errno // Errno.restartCode? e.result = none }, v = err.val.result ∧ dst = k

/-- On a successful read-only open the table gains the lowest available fd
and a fresh regular-file description at offset zero. On failure no state changes. -/
def Result (k : KernelData) (r : Open.Resources) (file : FileId) (v : BitVec 64) (dst : KernelData) : Prop :=
  Failed k v dst ∨
  ∃ fd : Nat, FileTable.LowestFree r.fileTable r.descriptorLimit 0 fd ∧ v=BitVec.ofNat 64 fd ∧
    dst=k.installOpenFile r.fileTableId fd (releaseFile file) false

structure Facts (k : KernelData) (r : Open.Resources) (q : Open.Request) (file : FileId) where
  path : List UInt8
  inode : FileMetadata
  prepared : Open.prepare k r q=.ready path
  lookup : Open.lookup k r q path=.existing file inode
  opened : Open.openTarget k q file inode=.ok (.file file,k)
  ordinary : q.flags=0x8000
  noTruncate : ∀ device, q.truncates device=false

theorem facts {s : KernelState} {tid body ckpt tok} (files : FilesAre s tid body ckpt tok)
    (k : KernelData) (fs : k.fileSystem=s.external.fileSystem) (mapped : k.hostFacts.fileIdentitiesMapped=.known true)
    (r : Open.Resources) (ptr createMode : BitVec 64) (token : Bool) (bytes : PathWord r.space k.backing ptr token) :
    Nonempty (Facts k r (readOnlyRequest ptr createMode) (if token then tok else ckpt)) := by
  obtain ⟨md,found,look⟩ := existing files k fs mapped r ptr token createMode
  have fi : FileIs s (if token then tok else ckpt) (if token then tokBytes.toList else ckptBytes body) := by
    cases token <;> first | exact files.ckptFile | exact files.tokFile
  obtain ⟨_,_,known,kind,_⟩ := fi
  rw [fs] at found
  have reg : md.kind=.regular := (Option.some.inj (found.symm.trans known)) ▸ kind
  refine ⟨⟨_,md,prepared bytes createMode,look,?_,rfl,?_⟩⟩
  · simp only [Open.openTarget,reg]; split <;> rfl
  · intro d; change (readOnlyRequest 0).truncates d=false; cases d <;> decide +kernel

theorem effect {k r q file} (f : Facts k r q file) (ch : Open.Choice k r q) :
    Result k r file (Open.effect k r q ch).value (Open.effect k r q ch).kernel := by
  cases ch with
  | openedExisting res path cp id md found _ target kernel opened =>
    cases f.prepared.symm.trans cp
    cases f.lookup.symm.trans found
    cases f.opened.symm.trans opened
    refine .inr ⟨res.descriptor,res.lowest,rfl,?_⟩
    change (if q.truncates (k.fileSystem.isDeviceNode file) && f.inode.kind == .regular then
      k.truncateFile file 0 r.credentials else k).installOpenFile r.fileTableId res.descriptor
        ⟨.file file,0,Open.openStatus q.flags⟩ (q.flags &&& OpenFlags.O_CLOEXEC != 0)=_
    rw [f.noTruncate,f.ordinary]
    rfl
  | created res path cp parent name md found ino fresh =>
    cases f.prepared.symm.trans cp
    rw [f.lookup] at found; contradiction
  | failed err failure =>
    refine .inl ⟨⟨err, Musl.open_failure_restart failure⟩,rfl,?_⟩
    cases failure with
    | createdAfterLookup _ path cp _ _ _ found _ _ _ _ =>
      cases f.prepared.symm.trans cp
      rw [f.lookup] at found; contradiction
    | truncation _ _ _ id md _ requested _ _ _ =>
      rw [f.noTruncate] at requested; contradiction
    | _ => rfl

end ProvableZdr.Llama2c.Musl.Stdio.OpenLookup
