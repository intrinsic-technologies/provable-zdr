import ProvableZdr.Gate.Proof.Machine.ProcessMmap
import ProvableZdr.Gate.Proof.Machine.PrefixSyscallsA
import ProvableZdr.Gate.Proof.Machine.KernelFrame.DispatchReturn

namespace ProvableZdr.Gate.Proof.Extra.KernelStop.MmapReply
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls

/-- File mappings can populate holes in the filesystem and synchronize PTEs in peer spaces. -/
def Tables (k u : KernelData) : Prop :=
  u = {k with spaces := u.spaces, backing := u.backing, fileSystem := u.fileSystem, time := u.time}

private theorem Tables.trans {k m u : KernelData} (a : Tables k m) (b : Tables m u) : Tables k u := by
  unfold Tables at *
  exact b.trans (congrArg (fun v : KernelData =>
    {v with spaces := u.spaces, backing := u.backing, fileSystem := u.fileSystem, time := u.time}) a)

private theorem fill (k : KernelData) (file : FileId) (indices : List Nat) : Tables k (k.fillHoles file indices) := by
  unfold KernelData.fillHoles
  apply List.foldlRecOn (motive := fun u => Tables k u) _ _ (show Tables k k from rfl)
  intro u old i _
  dsimp only
  repeat' first | exact old | exact old.trans (by rfl) | split

private theorem sync (k : KernelData) (file : FileId) : Tables k (k.syncFile file) := by
  unfold KernelData.syncFile
  dsimp only
  split
  · rfl
  · split <;> first | exact fill _ _ _ | exact (fill _ _ _).trans (by rfl)

theorem tables {k raw answers cpu r} (clean : VM.NoKvm k)
    (ran : Syscalls.execute k 9 raw answers cpu = .ok r) : Tables k r.kernel := by
  apply Walk.returning_noKvm (R := Tables k) (f := fun raw => Memory.Mmap.execute (.decode raw)) (show Tables k k from rfl)
    (fun {u} same => by rw [show u = _ from same]; exact ⟨clean.files, clean.vms⟩) rfl _ ran
  apply Procs.MmapCall.body_preserves
  · intro m u prior update
    cases update
    exact prior.trans (by rfl)
  · intro m old file
    exact old.trans (sync m file)

end ProvableZdr.Gate.Proof.Extra.KernelStop.MmapReply

