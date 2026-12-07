import ProvableZdr.Gate.Proof.Sub.CatalogFrames.TtyLeaves

/-! # Subroutines of the `struct stat` rows in the tty walk

`stat`, `fstat`, `lstat` and `newfstatat` (`Files.StatResult`) read their kernel at the start and
end by copying a 144-byte struct out of that snapshot (`StatResult.copyOut`, private). The copy-out
keeps the ttys of its snapshot for every struct (`from_statCopyOut`), so the walk never unfolds the
struct's encoding. The readers (`Choice.read`, `UntrackedFields.readWithSize`,
`LookupResult.reply`, `descriptorFile`, the user-access checks)
change no kernel. All are registered as `hwalk_lemma`. -/

namespace ProvableZdr.Gate.Proof.Sub.CatalogFrames
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls
open ProvableZdr.Gate.Proof.Quiet ProvableZdr.Gate.Proof.Quiet.Handlers ProvableZdr.Gate.Proof.Quiet.Handlers.Walk

set_option maxRecDepth 8000

section Readers
variable {R : KernelData → KernelData → Prop} [Pre R]

/-- One step of a walk over a reader: `hwalk`, and context updates that keep the kernel. -/
macro "rwalk" : tactic => `(tactic| first
  | (with_reducible refine From.modifyCtx _ (fun _ h => h))
  | (with_reducible refine From.modifyGetCtx _ (fun _ h => h))
  | hwalk)

set_option maxHeartbeats 2000000 in
theorem from_checkUserAccessFor {k : KernelData} (task : Task) (access : AddressSpace.Access)
    (address length : Nat) : From R k (checkUserAccessFor task access address length) := by
  unfold checkUserAccessFor
  repeat' rwalk

macro_rules
  | `(tactic| hwalk_lemma) => `(tactic| with_reducible exact from_checkUserAccessFor _ _ _ _)

set_option maxHeartbeats 1000000 in
theorem from_checkUserAccess {k : KernelData} (access : AddressSpace.Access) (address length : Nat) :
    From R k (checkUserAccess access address length) := by
  unfold checkUserAccess
  repeat' rwalk

macro_rules
  | `(tactic| hwalk_lemma) => `(tactic| with_reducible exact from_checkUserAccess _ _ _)

set_option maxHeartbeats 2000000 in
theorem from_checkUserString {k : KernelData} (address length : Nat) :
    From R k (checkUserString address length) := by
  unfold checkUserString
  repeat' rwalk

macro_rules
  | `(tactic| hwalk_lemma) => `(tactic| with_reducible exact from_checkUserString _ _)

set_option maxHeartbeats 1000000 in
theorem from_checkShortCopyFault {k : KernelData} (count reachable : Nat) :
    From R k (checkShortCopyFault count reachable) := by
  unfold checkShortCopyFault
  repeat' rwalk

macro_rules
  | `(tactic| hwalk_lemma) => `(tactic| with_reducible exact from_checkShortCopyFault _ _)

set_option maxHeartbeats 1000000 in
theorem from_copyPathAllocationRead {k : KernelData} :
    From R k Files.CopyPathAllocation.read := by
  unfold Files.CopyPathAllocation.read
  repeat' rwalk

macro_rules
  | `(tactic| hwalk_lemma) => `(tactic| with_reducible exact from_copyPathAllocationRead)

set_option maxHeartbeats 1000000 in
theorem from_statReadWord {k : KernelData} :
    From R k (privconst% LinuxUser.Syscalls.Files.StatResult LinuxUser.Syscalls.Files.StatResult.readWord) := by
  repeat' rwalk

macro_rules
  | `(tactic| hwalk_lemma) => `(tactic| with_reducible exact from_statReadWord)

set_option maxHeartbeats 2000000 in
theorem from_readWithSize {k : KernelData} (size : BitVec 64) :
    From R k (Files.StatResult.UntrackedFields.readWithSize size) := by
  unfold Files.StatResult.UntrackedFields.readWithSize
  repeat' rwalk

macro_rules
  | `(tactic| hwalk_lemma) => `(tactic| with_reducible exact from_readWithSize _)

/-- `hwalk` without zeta-reduction: a `do` join point becomes an opaque local proved once
(`peel_jp`), instead of a copy in every branch. -/
macro "jwalk" : tactic => `(tactic| (try dsimp -zeta only) <;> first
  | peel_jp
  | use_jp
  | (with_reducible refine ProvableZdr.Gate.Proof.Quiet.Handlers.Walk.From.modifyCtx _ (fun _ h => h))
  | (with_reducible refine ProvableZdr.Gate.Proof.Quiet.Handlers.Walk.From.modifyGetCtx _ (fun _ h => h))
  | hwalk_lemma
  | with_reducible exact ProvableZdr.Gate.Proof.Quiet.Handlers.Walk.From.get
  | with_reducible exact ProvableZdr.Gate.Proof.Quiet.Handlers.Walk.From.answer
  | with_reducible apply ProvableZdr.Gate.Proof.Quiet.Handlers.Walk.From.ret
  | with_reducible apply ProvableZdr.Gate.Proof.Quiet.Handlers.Walk.From.stop
  | with_reducible apply ProvableZdr.Gate.Proof.Quiet.Handlers.Walk.From.liftM
  | with_reducible refine ProvableZdr.Gate.Proof.Quiet.Handlers.Walk.From.liftM_bind _ _ (fun _ _ => ?_)
  | with_reducible refine ProvableZdr.Gate.Proof.Quiet.Handlers.Walk.From.getContext _ (fun _ _ => ?_)
  | with_reducible refine ProvableZdr.Gate.Proof.Quiet.Handlers.Walk.From.seq ?_ (fun _ => ?_)
  | with_reducible apply ProvableZdr.Gate.Proof.Quiet.Handlers.Walk.From.branch
  | with_reducible refine ProvableZdr.Gate.Proof.Quiet.Handlers.Walk.From.dbranch _ _ _ (fun _ => ?_) (fun _ => ?_)
  | with_reducible refine ProvableZdr.Gate.Proof.Quiet.Handlers.Walk.From.map _ ?_
  | with_reducible refine ProvableZdr.Gate.Proof.Quiet.Handlers.Walk.From.mapConst _ ?_
  | with_reducible refine ProvableZdr.Gate.Proof.Quiet.Handlers.Walk.From.seqRight ?_ ?_
  | with_reducible refine ProvableZdr.Gate.Proof.Quiet.Handlers.Walk.From.seqLeft ?_ ?_
  | with_reducible refine ProvableZdr.Gate.Proof.Quiet.Handlers.Walk.From.growing' ?_ (fun _ _ _ _ _ _ => ?_)
  | with_reducible refine ProvableZdr.Gate.Proof.Quiet.Handlers.Walk.From.forIn _ _ _ (fun _ _ => ?_)
  | with_reducible refine ProvableZdr.Gate.Proof.Quiet.Handlers.Walk.From.foldlM _ _ _ (fun _ _ => ?_)
  | with_reducible refine ProvableZdr.Gate.Proof.Quiet.Handlers.Walk.From.mapM _ _ (fun _ => ?_)
  | with_reducible refine ProvableZdr.Gate.Proof.Quiet.Handlers.Walk.From.forM _ _ (fun _ => ?_)
  | ((with_reducible refine ProvableZdr.Gate.Proof.Quiet.Handlers.Walk.From.modifyKernel _ (fun _ => ?_)); hwalk_leaf; done)
  | ((with_reducible refine ProvableZdr.Gate.Proof.Quiet.Handlers.Walk.From.setKernel ?_); hwalk_trans)
  | ((with_reducible refine ProvableZdr.Gate.Proof.Quiet.Handlers.Walk.From.set _ ?_); hwalk_trans)
  | ((with_reducible refine ProvableZdr.Gate.Proof.Quiet.Handlers.Walk.From.modifyCtx _ (fun _ _ => ?_)); hwalk_trans)
  | ((with_reducible refine ProvableZdr.Gate.Proof.Quiet.Handlers.Walk.From.modifyGetCtx _ (fun _ _ => ?_)); hwalk_trans)
  | split
  | hwalk_leaf
  | hunfold)

set_option maxHeartbeats 4000000 in
theorem from_choiceRead {k : KernelData} (kernel : KernelData) (found : Files.StatResult.FoundFile)
    (buffer : Nat) : From R k (Files.StatResult.Choice.read kernel found buffer) := by
  unfold Files.StatResult.Choice.read
  repeat' jwalk

macro_rules
  | `(tactic| hwalk_lemma) => `(tactic| with_reducible exact from_choiceRead _ _ _)

set_option maxHeartbeats 1000000 in
theorem from_readLookupStorageError {k : KernelData} :
    From R k Files.StatResult.readLookupStorageError? := by
  unfold Files.StatResult.readLookupStorageError?
  repeat' rwalk

macro_rules
  | `(tactic| hwalk_lemma) => `(tactic| with_reducible exact from_readLookupStorageError)

set_option maxHeartbeats 1000000 in
theorem from_lookupReply {k : KernelData} (r : Files.StatResult.LookupResult) :
    From R k r.reply := by
  cases r <;> unfold Files.StatResult.LookupResult.reply <;> repeat' rwalk

macro_rules
  | `(tactic| hwalk_lemma) => `(tactic| with_reducible exact from_lookupReply _)

set_option maxHeartbeats 1000000 in
theorem from_descriptorFile {k : KernelData} (kernel : KernelData) (table : FileTable) (descriptor : Nat) :
    From R k (Files.FileInode.descriptorFile kernel table descriptor) := by
  unfold Files.FileInode.descriptorFile
  repeat' rwalk

macro_rules
  | `(tactic| hwalk_lemma) => `(tactic| with_reducible exact from_descriptorFile _ _ _)

end Readers

/-! ## Copy-outs from a snapshot -/

set_option maxHeartbeats 2000000 in
/-- The copy-out from snapshot `kernel` ends in a kernel with `kernel`'s ttys, whatever the struct. -/
theorem from_statCopyOut {k kernel : KernelData} (hk : TtyKept k kernel) (buffer : Nat)
    (struct : List UInt8) (copied : Nat) :
    From TtyKept k ((privconst% LinuxUser.Syscalls.Files.StatResult
      LinuxUser.Syscalls.Files.StatResult.copyOut) kernel buffer struct copied) := by
  repeat' hwalk

macro_rules
  | `(tactic| hwalk_lemma) => `(tactic| with_reducible exact from_statCopyOut (by assumption) _ _ _)

theorem from_statEffect {k kernel : KernelData} (hk : TtyKept k kernel)
    {found : Files.StatResult.FoundFile} {buffer : Nat}
    (choice : Files.StatResult.Choice kernel found buffer) :
    From TtyKept k (Files.StatResult.effect kernel choice) :=
  from_statCopyOut hk _ _ _

macro_rules
  | `(tactic| hwalk_lemma) => `(tactic| with_reducible exact from_statEffect (by assumption) _)

set_option maxHeartbeats 2000000 in
theorem from_reportTracked {k kernel : KernelData} (hk : TtyKept k kernel)
    (tracked : Files.StatResult.TrackedFields) (buffer : Nat) :
    From TtyKept k (Files.StatResult.reportTracked kernel tracked buffer) := by
  unfold Files.StatResult.reportTracked
  repeat' hwalk

macro_rules
  | `(tactic| hwalk_lemma) => `(tactic| with_reducible exact from_reportTracked (by assumption) _ _)

set_option maxHeartbeats 4000000 in
/-- `fstat`'s report of a descriptor, from snapshot `kernel`. -/
theorem from_reportDescriptor {k kernel : KernelData} (hk : TtyKept k kernel) (table : FileTable)
    (descriptor buffer : Nat) :
    From TtyKept k (Files.FileInode.reportDescriptor kernel table descriptor buffer) := by
  unfold Files.FileInode.reportDescriptor
  repeat' jwalk

macro_rules
  | `(tactic| hwalk_lemma) =>
    `(tactic| with_reducible exact from_reportDescriptor (by assumption) _ _ _)

end ProvableZdr.Gate.Proof.Sub.CatalogFrames
