import ProvableZdr.Gate.Proof.Machine.KernelFrame.BackedRelease
import ProvableZdr.Gate.Proof.Machine.KernelFrame.DescriptorClose

namespace ProvableZdr.Gate.Proof.KernelFrame.AllEntriesBacked
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUser.Syscalls

private theorem releaseChecked {k u : KernelData} {f es} (old : AllEntriesBacked k)
    (free : VM.NoKvm k) (net : OnlyVsockSockets k) (ran : k.releaseOpenFileCheckedE f = .ok (u,es)) :
    AllEntriesBacked u ∧ VM.NoKvm u := by
  rw [KernelData.releaseOpenFileCheckedE_eq] at ran
  split at ran <;> first | contradiction | exact ⟨old.releaseFile free net ran,(release_file_devices free net ran).1⟩

theorem replacement {k raw answers cpu r nr} (h : AllEntriesBacked k) (free : VM.NoKvm k)
    (net : OnlyVsockSockets k) (number : nr = 3 ∨ nr = 33)
    (ran : Syscalls.execute k nr raw answers cpu = .ok r) : AllEntriesBacked r.kernel := by
  have returning {handler} (which : catalog.lookup nr = some (Handler.returning handler))
      (keep : ∀ {v last}, ((handler raw).run ⟨k,answers,[],none,cpu⟩) = .ok (v,last) →
        AllEntriesBacked last.kernel ∧ VM.NoKvm last.kernel) : AllEntriesBacked r.kernel := by
    obtain ⟨_, last, space, post, body, _, sweep, eq⟩ := Files.dispatch_return which ran
    obtain ⟨backed, safe⟩ := keep body
    change Kvm.releaseUnheld space last = .ok ((), post) at sweep
    rw [VM.releaseUnheld_run_of_allKvmReferenced _ _ safe.allKvmReferenced] at sweep
    obtain ⟨_,rfl⟩ := Prod.mk.inj (Except.ok.inj sweep)
    exact eq ▸ backed
  rcases number with rfl | rfl
  · apply returning (handler := fun a => Syscalls.Files.Close.execute (.decode a)) rfl
    intro v last body
    rcases Files.close_run_selected (.decode raw) body with same | ⟨owner, f, es, _, released⟩
    · rw [same]; exact ⟨h,free⟩
    · exact releaseChecked (h.erase owner.fileTable _) ⟨free.files,free.vms⟩ net released
  · apply returning (handler := fun a => Syscalls.Files.Dup2.execute (.decode a)) rfl
    intro v last body
    rcases Installs.dup2_run _ body with same | ⟨table,caller,d,_,_,_, placed | ⟨f,es,released⟩⟩
    · rw [same]; exact ⟨h,free⟩
    · rw [placed]
      exact ⟨h.insert _ _ _ (Option.isSome_of_eq_some d.openFilePresent), ⟨free.files,free.vms⟩⟩
    · let changed := k.modifyFileTable caller.fileTable
        (·.insert (raw.arg2.setWidth 32).toNat ⟨d.entry.openFileId,false⟩)
      have inserted : AllEntriesBacked changed := h.insert _ _ _ (Option.isSome_of_eq_some d.openFilePresent)
      exact releaseChecked (k := changed) inserted ⟨free.files,free.vms⟩ net released

end ProvableZdr.Gate.Proof.KernelFrame.AllEntriesBacked
