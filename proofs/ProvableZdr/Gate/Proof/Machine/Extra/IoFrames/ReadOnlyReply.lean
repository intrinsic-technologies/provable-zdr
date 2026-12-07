import ProvableZdr.Gate.Proof.Machine.Extra.IoFrames.WriteReadOnly
import ProvableZdr.Gate.Proof.Machine.Extra.IoFrames.TransferFrame
import ProvableZdr.Gate.Proof.Files.WriteBufferChecks

namespace ProvableZdr.Gate.Proof.Extra.KernelStop.IoFrames
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls
open LinuxUser.Syscalls.Files

private theorem refused_no_growth {k : KernelData} {f : OpenFile} (a : Write.Arguments) (ro : ¬ f.Writable)
    (bound : Files.WriteDescription k a.descriptor.toNat f) : Files.WriteBufferChecks.NoRetry k (Write.execute a) := by
  rintro ctx rfl sid start count rest grew
  unfold Write.execute getFileTable getAddressSpace at grew
  simp only [StateT.run_bind,StateT.run_get,pure_bind] at grew
  cases tab : ctx.kernel.currentFileTable? with
  | none => rw [tab] at grew; cases grew
  | some table =>
    rw [tab] at grew
    simp only [StateT.run_pure,pure_bind] at grew
    cases sp : ctx.kernel.currentSpace? with
    | none => rw [sp] at grew; cases grew
    | some space =>
      rw [sp] at grew
      simp only [StateT.run_pure,pure_bind] at grew
      unfold descriptorContext? at grew
      split at grew
      · simp only [StateT.run_pure,pure_bind] at grew; contradiction
      · rename_i entry present
        split at grew
        · simp only [StateT.run_pure,pure_bind] at grew; contradiction
        · rename_i opened looked
          let d : DescriptorContext ctx.kernel table := ⟨_,entry,opened,present,looked⟩
          have actual := bound table tab d rfl
          simp only [StateT.run_pure,pure_bind] at grew
          obtain ⟨ck,c',_,tail⟩ := (privconst% ProvableZdr.Gate.Proof.Machine.PrefixTransfers
            ProvableZdr.Gate.Proof.PrefixTransfers.check_no_grew) (Transfers.checkedWrite _ _ _ _)
            ((privconst% ProvableZdr.Gate.Proof.Machine.PrefixTransfers
              ProvableZdr.Gate.Proof.PrefixTransfers.checkWrite_no_grew) _ _ _ _) grew
          cases ck with
          | error => cases tail
          | ok access => exact ro (actual ▸ access.writable)

/-- A write rejected by its description leaves the whole kernel intact. -/
theorem readonly_write_kernel {k raw answers cpu r} {f : OpenFile} (ro : ¬ f.Writable)
    (bound : Files.WriteDescription k (raw.arg1.setWidth 32).toNat f)
    (free : VM.NoKvm k) (run : Syscalls.execute k 1 raw answers cpu = .ok r) : r.kernel = k := by
  obtain ⟨_,last,sp,_,_,same,_,sweep,result⟩ := Files.write_dispatch_return
    (property := fun _ u => u = k) run (fun {out last} ran => by
      obtain ⟨after,body,eq⟩ := Files.body_at_first_attempt _ (refused_no_growth (.decode raw) ro bound _ rfl) ran
      obtain ⟨v,tag,unchanged⟩ := (privconst% ProvableZdr.Gate.Proof.Machine.Extra.IoFrames.WriteReadOnly
        ProvableZdr.Gate.Proof.Extra.KernelStop.IoFrames.refused) (.decode raw) ro bound body
      exact ⟨v,tag,eq.symm.trans unchanged⟩)
  have idle : (Driver.releaseUnheld sp).run last = .ok ((),last) :=
    VM.releaseUnheld_run_of_allKvmReferenced sp last (same ▸ free.allKvmReferenced)
  rw [idle] at sweep
  cases sweep
  exact result.trans same

end ProvableZdr.Gate.Proof.Extra.KernelStop.IoFrames
