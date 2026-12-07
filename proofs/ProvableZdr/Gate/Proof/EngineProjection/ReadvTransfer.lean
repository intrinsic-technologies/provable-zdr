import ProvableZdr.Gate.Proof.EngineProjection.ReadRegularEffect
import ProvableZdr.Gate.Proof.EngineProjection.VectorDestination

namespace ProvableZdr.Gate.Proof.EngineProjectionCases.ReadFile
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUserProofs.EngineProjection
open LinuxUser.Syscalls LinuxUser.Syscalls.Files VM Extra.KernelStop

private theorem readvChoice {k : KernelData} {table} (c : Readv.Context k table)
    (reg : ReadIovecRegularContext k c.toTransfer) : ReadStep k (Readv.Choice.read k c (some reg)) := by
  unfold Readv.Choice.read
  repeat' first
    | with_reducible exact ReadStep.of_pure _ _
    | with_reducible exact ReadStep.of_invalid _
    | with_reducible exact (privconst% ProvableZdr.Gate.Proof.Machine.Extra.WriteCopy
        ProvableZdr.Gate.Proof.Extra.KernelStop.WriteStep.answer) _
    | with_reducible refine ReadStep.of_bind ?_ (fun _ => ?_)
    | (try dsimp +zetaHave only); split

private theorem checkBuffers {k : KernelData} {t sp} (row : k.currentTask? = some t)
    (space : k.space? t.space = some sp) (regions : ReadDestination.FileRegions sp)
    (bs : List Iovec) (n : Nat) : ReadStep k (checkIovecsAccess .write bs n) := by
  induction bs generalizing n with
  | nil => exact ReadStep.of_pure _ _
  | cons b rest ih =>
    cases n with
    | zero => exact ReadStep.of_pure _ _
    | succ n =>
      refine ReadStep.of_bind (ReadStep.access _ _ _ ?_) (fun _ => ih _)
      intro t' atT
      cases Option.some.inj (row.symm.trans atT)
      exact ReadDestination.write_pastEnd space regions _ _

/-- All outcomes following a successful regular-file iovec import. The transfer can
write its selected prefix and never changes the caller or dispatches a restart code. -/
theorem readvTransfer {k : KernelData} {table tid t e} (c : Readv.Context k table)
    (reg : ReadIovecRegularContext k c.toTransfer)
    (ranges : ∀ b ∈ c.iovecs.buffers, AddressSpace.isUserRange b.address b.length = true)
    (cur : k.current = some tid) (row : k.currentTask? = some t) (vm : k.space? t.space = some c.space)
    (regions : ReadDestination.FileRegions c.space) (allocated : MappedPagesAllocated c.space k.backing)
    (no : NoKvm k) :
    Attempt k (ReadResult tid t e) (do
      reg.checkDestination
      let choice ← Readv.Choice.read k c (some reg)
      Outcome.returns <$> Readv.effect k c choice) := by
  apply afterRead (checkBuffers row vm regions _ _)
  intro _
  apply afterRead (readvChoice c reg)
  intro choice ctx initial _
  have write {r : ReadIovecRegularContext k c.toTransfer} {n : Nat} (hn : n ≤ r.bound) :=
    ReadDestination.scatterWritablePrefix regions c.iovecs.buffers ranges row vm allocated (readIovecTransferBytes k r n)
      (readIovecTransferBytes_length_le k r hn)
  have normal {r : ReadIovecRegularContext k c.toTransfer} {n : Nat} (hn : n ≤ r.bound) :
      Errno.restartCode? (BitVec.ofNat 64 n) = none := by
    apply restartCode?_ofNat
    have size := r.bound_eq
    unfold transferBound at size
    omega
  have setNo (b : BackingStore) (v : Nat) :
      NoKvm (({k with backing := b} : KernelData).setOpenFileOffset c.entry.openFileId c.openFile v) :=
    VM.noKvm_setOpenFileOffset (k := {k with backing := b}) ⟨no.files,no.vms⟩ _ _ _ (by intro obj; rw [c.targetIsFile]; exact nofun)
  cases choice with
  | failedBeforeTransfer err =>
    change ReadResult tid t e (.returns err.toErrno.result) ctx.kernel
    rw [initial]
    exact ⟨cur,no,row,by cases err <;> rfl⟩
  | transferred success =>
    obtain ⟨backing,copied⟩ := write success.count.bounded
    unfold Readv.effect
    dsimp +zetaHave only
    rw [copied]
    exact ⟨cur,setNo backing _,row,normal success.count.bounded⟩
  | stoppedDuringTransfer stopped =>
    obtain ⟨backing,copied⟩ := write stopped.copied.property
    unfold Readv.effect
    dsimp +zetaHave only
    rw [copied]
    by_cases zero : stopped.copied.val = 0
    · simp only [zero,↓reduceIte]
      exact ⟨cur,⟨no.files,no.vms⟩,row,rfl⟩
    · simp only [zero,↓reduceIte]
      exact ⟨cur,setNo backing _,row,normal stopped.copied.property⟩

end ProvableZdr.Gate.Proof.EngineProjectionCases.ReadFile
