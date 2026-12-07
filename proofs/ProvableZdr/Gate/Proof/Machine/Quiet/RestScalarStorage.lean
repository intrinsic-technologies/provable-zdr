import ProvableZdr.Gate.Proof.Machine.Quiet.RestOutputStorage
import ProvableZdr.Gate.LinuxLemmas.UserMemory

namespace ProvableZdr.Gate.Proof.QuietRest
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUser.Syscalls
open Proof.Files.WriteActions

/-- A failed scalar write can repair preceding copy-on-write file pages.
Every region in PID 1's space is file-free. -/
theorem OutputStorage.failedStore {base k} (old : OutputStorage base k) (addr count) :
    k.failedStore addr count = k := by
  obtain ⟨sp,_,_,row,_⟩ := old.valid.bssMapping 0x408000 (by decide)
  unfold KernelData.failedStore
  cases hit : k.currentTask? with
  | none => rfl
  | some task =>
    have found : k.task? pid1 = some task := by
      simpa only [KernelData.currentTask?,old.cur,Option.bind_some] using hit
    dsimp only
    rw [old.valid.pid1Space _ found]
    split <;> try rfl
    split <;> try rfl
    apply List.foldlRecOn (motive := fun u => u = k) _ _ rfl
    rintro _ rfl page _
    simp only [private_page old.valid row,Option.getD_none]

/-- Successful scalar writes use the same permission check and private
backing pages as other user copies. -/
theorem OutputStorage.scalar {base : KernelData} (count addr val) :
    KernelKeeps (OutputStorage base) ((privconst% LinuxUser.Syscalls.UserMemory LinuxUser.Syscalls.writeUserScalar) count addr val) := by
  intro ctx last value old ran
  unfold_writeUserScalar at ran
  obtain ⟨_,mid,checked,body⟩ := Proof.Files.sysm_bind_ok ran
  have start := KernelKeeps.access (base := OutputStorage base) _ _ _ old checked
  rw [StateT.run_bind,StateT.run_get] at body
  simp only [pure_bind] at body
  cases user : AddressSpace.isUserRange addr.toNat count
  · simp only [user,Bool.false_eq_true,ite_false] at body
    cases body
    exact (show OutputStorage base (mid.kernel.failedStore addr.toNat count) by rwa [start.failedStore])
  · simp only [user,ite_true] at body
    cases copy : mid.kernel.copyToUser addr.toNat (littleEndianBytes val.toNat count) with
    | none =>
      rw [copy] at body
      cases body
      exact (show OutputStorage base (mid.kernel.failedStore addr.toNat count) by rwa [start.failedStore])
    | some k =>
      rw [copy] at body
      obtain ⟨works,after,read,finish⟩ := Proof.Files.sysm_bind_ok body
      cases works
      · cases finish
        have held := KernelKeeps.succeeds (base := OutputStorage base) _ start read
        exact (show OutputStorage base (after.kernel.failedStore addr.toNat count) by rwa [held.failedStore])
      · cases finish
        exact start.copy copy

end ProvableZdr.Gate.Proof.QuietRest
