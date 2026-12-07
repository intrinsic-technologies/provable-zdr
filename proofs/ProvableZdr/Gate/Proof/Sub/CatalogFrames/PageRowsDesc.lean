import ProvableZdr.Gate.Proof.Sub.CatalogFrames.PageRowsTask
import ProvableZdr.Gate.Proof.Machine.KernelFrame.Teardown

/-! # Page rows: the descriptor rows 3 and 33

A close or a dup2 edits the descriptor table and may release the previous open description;
the release keeps the filesystem, the tasks, the spaces and the backing store
(`KernelFrame.release_checked_storage`). No new walk: `Files.close_run_selected` and
`Installs.dup2_run` state the handler results. Why not a catalog frame: no catalog frame states
the spaces, the backing store or the task spaces (`PageRows.lean`). Adapted from
`Machine/KernelFrame/HandlerBytes.lean:83-111`. -/

namespace ProvableZdr.Gate.Proof.Sub.CatalogFrames.PageRows
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls KernelFrame
open Sub.ExecIsolation.IsolationProof

/-- A step that keeps the tasks, the spaces, the filesystem and the backing store. -/
theorem IsoFree.tables {k u : KernelData} (h : IsoFree k) (tasks : u.tasks = k.tasks)
    (spaces : u.spaces = k.spaces) (fs : u.fileSystem = k.fileSystem)
    (backing : u.backing = k.backing) (free : VM.NoKvm u) : IsoFree u :=
  ⟨(Keeps.same (.of_frame (.of_tables spaces fs
      (fun _ t hit => ⟨t, by simpa only [KernelData.task?, tasks] using hit, rfl⟩)
      (Nat.le_of_eq (congrArg BackingStore.nextPage backing).symm)))
      (by change u.spaces.get? ⟨0⟩ = k.spaces.get? ⟨0⟩; rw [spaces])).apply h.1, free⟩

/-- **Rows 3, 33.** -/
theorem descriptorRows : RowIso [3, 33] := by
  intro h s w answers tid r call inv mi pk child pending member ran start
  have old : IsoFree s.external := ⟨start, mi.pid1.noKvm⟩
  suffices frame : IsoFree r.kernel from frame.1
  have release {k u : KernelData} {f es} (release : k.releaseOpenFileCheckedE f = .ok (u, es))
      (source : IsoFree k) (sockets : OnlyVsockSockets k) : IsoFree u := by
    have v := release_checked_storage source.2 sockets release
    exact source.tables v.tasks v.spaces v.fs v.backing v.free
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with n | n
  · rw [show Engine.syscallNumber call.entry.context = 3 from BitVec.eq_of_toNat_eq n] at ran
    apply Walk.dispatch_noKvm (fun v : IsoFree _ => v.2)
      (handler := Handler.returning fun raw => Syscalls.Files.Close.execute (.decode raw)) rfl _ ran
    intro last out body
    obtain ⟨_, inner, _⟩ := Walk.returning_run body
    rcases Files.close_run_selected _ inner with eq | ⟨caller, f, es, _, closed⟩
    · exact eq ▸ old
    · exact release closed (old.tables rfl rfl rfl rfl ⟨old.2.files, old.2.vms⟩) mi.sockets
  · rw [show Engine.syscallNumber call.entry.context = 33 from BitVec.eq_of_toNat_eq n] at ran
    apply Walk.dispatch_noKvm (fun v : IsoFree _ => v.2)
      (handler := Handler.returning fun raw => Syscalls.Files.Dup2.execute (.decode raw)) rfl _ ran
    intro last out body
    obtain ⟨_, inner, _⟩ := Walk.returning_run body
    rcases Installs.dup2_run _ inner with eq | ⟨_, caller, d, _, _, _, placed | ⟨f, es, closed⟩⟩
    · exact eq ▸ old
    · rw [placed]
      exact old.tables rfl rfl rfl rfl ⟨old.2.files, old.2.vms⟩
    · exact release closed (old.tables rfl rfl rfl rfl ⟨old.2.files, old.2.vms⟩) mi.sockets

end ProvableZdr.Gate.Proof.Sub.CatalogFrames.PageRows
