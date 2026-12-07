import ProvableZdr.Gate.Proof.Machine.KernelFrame.DescriptorBacked
import ProvableZdr.Gate.Proof.Machine.KernelFrame.Teardown

namespace ProvableZdr.Gate.Proof.KernelFrame.AllEntriesBacked
open Spec Spec.Gate LinuxUser LinuxUserProofs Released

theorem releaseFile {k u : KernelData} {fd es} (h : AllEntriesBacked k) (free : VM.NoKvm k)
    (sockets : OnlyVsockSockets k) (ran : k.releaseOpenFileE fd = .ok (u,es)) : AllEntriesBacked u :=
  h.of_rows (.of_eq (Quiet.releaseOpenFile sockets ran).tables) (.releaseOpenFile free sockets ran)

theorem releaseDeparted {k u : KernelData} {task es} (h : AllEntriesBacked k) (free : VM.NoKvm k)
    (sockets : OnlyVsockSockets k) (ran : k.releaseDepartedE [task] = .ok (u,es)) : AllEntriesBacked u := by
  let A (v : KernelData) := AllEntriesBacked v ∧ VM.NoKvm v ∧ OnlyVsockSockets v
  have release {v w : KernelData} {fd events} (old : A v) (one : v.releaseOpenFileE fd = .ok (w,events)) : A w :=
    ⟨old.1.releaseFile old.2.1 old.2.2 one, release_file_devices old.2.1 old.2.2 one⟩
  have post : ReleaseAfter A := by
    refine ⟨?_, ?_, ?_⟩
    · rintro v fd old ⟨w,events⟩ one
      rw [KernelData.releaseOpenFileCheckedE_eq] at one
      split at one <;> first | contradiction | exact release old one
    · rintro v fd old ⟨w,events⟩ one; exact release old one
    · intro v old time w which
      rcases which with rfl | rfl <;> exact ⟨old.1.same, ⟨old.2.1.files, old.2.1.vms⟩, old.2.2⟩
  have pre : ReleaseTableOps task A :=
    ⟨fun old fd => ⟨old.1.erase _ fd, ⟨old.2.1.files, old.2.1.vms⟩, old.2.2⟩,
      fun old found => ⟨old.1.abandon found, ⟨old.2.1.files, old.2.1.vms⟩, old.2.2⟩, post.checked⟩
  apply (release_table_ops_fold pre post (show A k from ⟨h,free,sockets⟩) _ ran).1
  intro g old sp ft fs _ tables _ _
  exact ⟨old.1.eraseTable _ _ _ _ (tables.imp_right And.left), ⟨old.2.1.files, old.2.1.vms⟩, old.2.2⟩

end ProvableZdr.Gate.Proof.KernelFrame.AllEntriesBacked
