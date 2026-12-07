import ProvableZdr.Gate.TraceProofs.ReplyDispatch
import LinuxUserProofs.Process.RegularSeek
import LinuxUserProofs.VM.ReadFile

/-! Complete a regular-file seek in both the joint and solo task. -/
namespace ProvableZdr.Gate.FrameProofs
open ProvableZdr.Spec ProvableZdr.Spec.Gate

open LinuxUser LinuxUser.Machine LinuxUser.Syscalls LinuxUser.Syscalls.Files
open LinuxUserProofs LinuxUserProofs.VM LinuxUserProofs.EngineProjection

private theorem seek_kernel {s tid t e size maximum raw} (site : StartupCall.Pending s tid t e)
    (f : SeekFile s.external raw size maximum) (origin : SeekOrigin) :
    let k := origin.kernel f.file size maximum
    k.current = some tid ∧ k.task? tid = some t ∧ k.pipes = s.external.pipes ∧
      Rseq.areasKept s.external k = true ∧ NoKvm k := by
  cases origin with
  | current => exact ⟨site.current,site.found,rfl,areasKept_of_memory rfl rfl,site.kvm⟩
  | fileEnd =>
    simp only [SeekOrigin.kernel]
    split
    · exact ⟨site.current,site.found,rfl,areasKept_of_memory rfl rfl,
        noKvm_setOpenFileOffset site.kvm _ _ _ (fun o => by simp [f.file.targetIsFile])⟩
    · exact ⟨site.current,site.found,rfl,areasKept_of_memory rfl rfl,site.kvm⟩

theorem seek_execute {s tid t e size maximum raw} (site : StartupCall.Pending s tid t e)
    (f : SeekFile s.external raw size maximum) (origin : SeekOrigin) (zero : raw.arg2 = 0)
    (mode : raw.arg3.setWidth 32 = origin.whence) (answers : List Answer) :
    Syscalls.execute s.external Lseek.number raw answers profileCpu =
      if answers = [] then .ok ⟨.returns (origin.value f.file.openFile.offset size maximum),
        origin.kernel f.file size maximum, []⟩ else .error (.input .extra) := by
  let ctx : Context := ⟨s.external,answers,[],none,profileCpu⟩
  have h := SeekFile.run (ctx := ctx) f (fileContext_selected f.file) origin zero mode
  obtain ⟨selected,task,_,_,kvm⟩ := seek_kernel site f origin
  exact runOutcome_release_rest _ _ answers answers _ _ h kvm.allKvmReferenced
    (by simp [KernelData.currentTask?,selected,task])

/-- Both seek modes are ordinary returns for offsets and limits representable by
Linux's signed 64-bit file position. An oversized file for SEEK_END gives EINVAL. -/
theorem seek_normal (origin : SeekOrigin) {off size maximum : Nat}
    (position : origin = .current → off < 2^63) (limit : origin = .fileEnd → maximum < 2^63) :
    Errno.restartCode? (origin.value off size maximum) = none := by
  have ordinary (n : Nat) (small : n < 2^63) : Errno.restartCode? (BitVec.ofNat 64 n) = none :=
    restartCode?_eq_none_of_lt (by rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]; omega)
  cases origin with
  | current => exact ordinary off (position rfl)
  | fileEnd =>
    simp only [SeekOrigin.value]
    split
    next bounded =>
      have small := limit rfl
      exact ordinary size (by omega)
    · decide

end ProvableZdr.Gate.FrameProofs
