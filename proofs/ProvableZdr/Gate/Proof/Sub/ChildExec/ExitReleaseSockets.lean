import ProvableZdr.Gate.Proof.Sub.ChildFit.Release
import ProvableZdr.Gate.Proof.Machine.Extra.ChildExecOffsets

namespace ProvableZdr.Gate.Proof.Sub.ChildExec
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs KernelFrame Released Sub.ChildFit

private structure SocketRelease (base : KernelData) (T : FileTableId) (k : KernelData) : Prop where
  pinned : Pinned T k
  free : VM.NoKvm k
  sockets : k.sockets = base.sockets

private theorem SocketRelease.step {base k u T} (h : SocketRelease base T k) (kept : Keeps T k u)
    (same : u.sockets = k.sockets) : SocketRelease base T u :=
  ⟨kept.pinned h.pinned,kept.noKvm h.free,same.trans h.sockets⟩

private theorem plainSockets (k : KernelData) (free : VM.NoKvm k) (id : OpenFileId) :
    (VM.releasedFileResources k id).sockets = k.sockets := by
  simp only [VM.releasedFileResources,VM.releaseDriver_noKvm free id]
  repeat' first | rfl | split

private theorem SocketRelease.onePure {base k T} (h : SocketRelease base T k) (fd : OpenFileId) :
    SocketRelease base T (k.releaseOpenFile fd) := by
  have plain := h.step (Keeps.released h.free fd).1 (plainSockets k h.free fd)
  rw [KernelData.releaseOpenFile_eq]
  by_cases held : k.openFileHeld fd = true
  · simp only [held,↓reduceIte]
    exact h
  · simp only [held,↓reduceIte,Bool.false_eq_true]
    cases atFd : k.openFiles.openFiles.get? fd with
    | none =>
      simp only [atFd,Option.map_none]
      exact plain
    | some file =>
      simp only [atFd,Option.map_some]
      cases target : file.target with
      | socket id => exact (held (h.pinned.held atFd target)).elim
      | _ =>
        simp only [OpenTarget.testSocket]
        exact plain

/-- The departing task owns another table. A socket's description remains
pinned by the parent, so release never reaches the last-socket branch. -/
theorem release_pinnedSockets {k u : KernelData} {task events T} (pins : Pinned T k)
    (free : VM.NoKvm k) (_only : OnlyVsockSockets k) (apart : task.fileTable ≠ T)
    (ran : k.releaseDepartedE [task] = .ok (u,events)) : Pinned T u ∧ u.sockets = k.sockets := by
  have finish : SocketRelease k T u := KernelData.releaseDeparted_one_rec (SocketRelease k T)
    ⟨pins,free,rfl⟩
    (fun g sp ft fs h _ tables _ => by
      rcases tables with rfl | rfl
      · exact ⟨h.pinned,⟨h.free.files,h.free.vms⟩,h.sockets⟩
      · exact ⟨(Keeps.eraseTable g task.fileTable apart).pinned h.pinned,⟨h.free.files,h.free.vms⟩,
          h.sockets⟩)
    (fun g file h => h.onePure file)
    (fun g t h => ⟨h.pinned,⟨h.free.files,h.free.vms⟩,h.sockets⟩)
    (fun g pages h => ⟨h.pinned,⟨h.free.files,h.free.vms⟩,h.sockets⟩)
    (KernelData.releaseDepartedE_ok ran).1
  exact ⟨finish.pinned,finish.sockets⟩

end ProvableZdr.Gate.Proof.Sub.ChildExec
