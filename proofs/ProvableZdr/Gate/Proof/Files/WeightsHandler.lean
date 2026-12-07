import ProvableZdr.Gate.Proof.Files.WeightsEffect
import ProvableZdr.Gate.Proof.Files.WriteActionHandler

namespace ProvableZdr.Gate.Proof.Files
open Spec Spec.Gate LinuxUser LinuxUser.Syscalls LinuxUser.Syscalls.Files

/-- The loop's bound at the accepted return. For a regular file the model
computes the effective position from O_APPEND and the saved description. -/
def WeightsResultBound (k : KernelData) (f : OpenFile) (value : BitVec 64) : Prop :=
  ∀ position, writePosition? k 7 f f.offset = some position → ∀ n, 0 < n → n ≤ maxRwCount →
    value = BitVec.ofNat 64 n → position + n ≤ weightsBytes

def weightsProperty (first : Nat) (source : KernelData) : WriteActions.FileProperty :=
  fun fs store =>
    let u := {source with fileSystem := fs, backing := store}
    WeightsStorage first u ∧ WeightsFileFrame first source u

theorem weightsProperty_of_frame {first k u} (storage : WeightsStorage first u)
    (frame : WeightsFileFrame first k u) : WriteActions.holdsAt (weightsProperty first k) u :=
  ⟨⟨storage.cursor,storage.contents⟩,⟨frame.dirs,frame.next,frame.metadata,frame.others,frame.bytes⟩⟩

theorem frame_of_weightsProperty {first k u} (ok : WriteActions.holdsAt (weightsProperty first k) u) :
    WeightsStorage first u ∧ WeightsFileFrame first k u :=
  ⟨⟨ok.1.cursor,ok.1.contents⟩,⟨ok.2.dirs,ok.2.next,ok.2.metadata,ok.2.others,ok.2.bytes⟩⟩

theorem context_description {k table} {d : DescriptorContext k table} {file}
    (found : fileContext? k d = some file) : file.toDescriptorContext = d := by
  unfold fileContext? at found
  split at found <;> try contradiction
  split at found <;> cases found; rfl

/-- Accepted regular-file writes use only the bound for the selected return.
The descriptor, file ID, request and file position all come from LinuxUser. -/
theorem weights_file_result {first k table} (old : WeightsStorage first k) (ro : modelReadOnly k)
    (d : DescriptorContext k table) (target : d.openFile.target = .file 7)
    (space : AddressSpace) (buffer count : BitVec 64) :
    WriteActions.Returns (weightsProperty first k)
      (fun v fs store => WeightsResultBound k d.openFile v → weightsProperty first k fs store)
      (Write.executeFile d space buffer count) := by
  apply WriteActions.file_result d space buffer count (fun _ _ prior _ => prior)
  · intro file found cred
    have same := context_description found
    have model : file.file = 7 := OpenTarget.file.inj
      (file.targetIsFile.symm.trans (same ▸ target))
    rw [model]
    obtain ⟨storage,frame⟩ := weights_strip_frame old ro cred
    exact weightsProperty_of_frame storage frame
  · intro ctx found _ choice
    dsimp only
    intro fits
    have same := context_description found
    have desc : ctx.openFile = d.openFile := congrArg DescriptorContext.openFile same
    have model : ctx.file = 7 := OpenTarget.file.inj (ctx.targetIsFile.symm.trans (desc ▸ target))
    have checked := weights_write_effect old ro ctx model choice (fun r n positive admits value => by
      have nMax : n ≤ maxRwCount := by
        apply Nat.le_trans admits
        rw [r.bound_eq]
        exact Nat.le_trans (Nat.min_le_right ..) (Nat.min_le_left ..)
      apply fits r.effectivePosition _ n positive nMax value
      unfold WriteKnownContext.effectivePosition writePosition?
      have present := r.contentsPresent
      change k.fileSystem.contents.get? ctx.file = some (.known r.size r.pages) at present
      rw [model] at present
      change (if d.openFile.hasFlag OpenFlags.O_APPEND then _ else _) =
        some (if ctx.openFile.hasFlag OpenFlags.O_APPEND then r.size else ctx.openFile.offset)
      rw [desc]
      split
      · change (k.fileSystem.contents.get? 7).bind FileContents.size? = some r.size
        rw [present]; rfl
      · rfl)
    exact weightsProperty_of_frame checked.1 checked.2

end ProvableZdr.Gate.Proof.Files
