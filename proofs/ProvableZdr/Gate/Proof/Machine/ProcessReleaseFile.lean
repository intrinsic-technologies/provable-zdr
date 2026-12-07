import ProvableZdr.Gate.Proof.Machine.ProcessOpenFiles
import ProvableZdr.Gate.Proof.Files.SocketRelease
import LinuxUserProofs.VM.Close

namespace ProvableZdr.Gate.Proof.Procs
open Spec Spec.Gate LinuxUser LinuxUserProofs

theorem HandlerState.withIO {k : KernelData} {child} (h : HandlerState child k)
    (pipes := k.pipes) (sockets := k.sockets) (time := k.time) (backing := k.backing) :
    HandlerState child {k with pipes, sockets, time, backing} := by
  have f := h.facts
  exact ⟨⟨f.domain.of_domains (fun _ m => m) (fun _ m => m), f.tasks, f.groups, f.fork.of_tables rfl rfl rfl,
    f.parents.of_processes rfl, f.leaders.of_tables rfl, f.noNotification, f.initParent.of_processes rfl,
    f.waits.of_tasks rfl⟩, ⟨h.noKvm.files, h.noKvm.vms⟩, ⟨h.ready.root, h.ready.init, h.ready.actions⟩, h.empty⟩

private theorem pipeMap (files : OpenFileTable) (edit : Epoll.State → Epoll.State) (id : OpenFileId) :
    ((files.mapEpolls edit).openFiles.get? id).any (fun f => f.target.testPipe matches .is _) =
    (files.openFiles.get? id).any (fun f => f.target.testPipe matches .is _) :=
  (privconst% ProvableZdr.Gate.Proof.MachineProcsNetwork ProvableZdr.Gate.Proof.Procs.lookup_epolls)
    files edit id _ (fun _ _ _ => rfl)

theorem HandlerState.mapEpolls {k : KernelData} {child} (h : HandlerState child k)
    (edit : Epoll.State → Epoll.State) : HandlerState child {k with openFiles := k.openFiles.mapEpolls edit} := by
  refine ⟨h.facts.openFiles _ (fun id _ was => (pipeMap _ _ id).trans was), VM.noKvm_mapEpolls h.noKvm _,
    ⟨h.ready.root, h.ready.init, h.ready.actions⟩, h.empty⟩

private theorem erase {k : KernelData} {child} (h : HandlerState child k) (fd : OpenFileId)
    (unused : k.openFileHeld fd ≠ true) : HandlerState child {k with openFiles := k.openFiles.erase fd} := by
  refine ⟨h.facts.openFiles _ ?_, VM.noKvm_eraseOpenFile h.noKvm _,
    ⟨h.ready.root, h.ready.init, h.ready.actions⟩, h.empty⟩
  intro id held was
  unfold OpenFileTable.erase
  apply (pipeMap _ _ id).trans
  simp only [Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_erase]
  split
  · rename_i eq
    obtain rfl : fd = id := Std.LawfulEqCmp.eq_of_compare eq
    exact (unused held).elim
  · exact was

private theorem resources {k : KernelData} {child} (h : HandlerState child k) (fd : OpenFileId)
    (unused : k.openFileHeld fd ≠ true) : HandlerState child (VM.releasedFileResources k fd) := by
  unfold VM.releasedFileResources
  rw [VM.releaseDriver_noKvm h.noKvm]
  have drop (g : KernelData) (h : HandlerState child g) : HandlerState child g.dropUnopenedPipes :=
    h.withIO (pipes := _)
  apply drop
  have erased := erase h fd unused
  repeat' split
  all_goals first | exact erased | exact (erased.mapEpolls _).mapEpolls _

/-- A released description cannot be held by a blocked pipe call. Waking a pipe can
update epoll interests, and a final VSOCK release can remove the socket. -/
theorem HandlerState.releasePure {k : KernelData} {child} (h : HandlerState child k)
    (fd : OpenFileId) : HandlerState child (k.releaseOpenFile fd) := by
  rw [KernelData.releaseOpenFile_eq]
  split
  · exact h
  · rename_i unused
    have held := resources h fd unused
    split
    · exact held.withIO (sockets := _)
    all_goals exact held

theorem HandlerState.releaseFile {k u : KernelData} {child fd es} (h : HandlerState child k)
    (_sockets : OnlyVsockSockets k) (ran : k.releaseOpenFileE fd = .ok (u, es)) : HandlerState child u := by
  obtain ⟨rfl, -⟩ := KernelData.releaseOpenFileE_ok ran
  exact h.releasePure fd

theorem HandlerState.releaseChecked {k u : KernelData} {child fd es} (h : HandlerState child k)
    (_sockets : OnlyVsockSockets k) (ran : k.releaseOpenFileCheckedE fd = .ok (u, es)) : HandlerState child u := by
  obtain ⟨-, rfl, -⟩ := KernelData.releaseOpenFileCheckedE_ok ran
  exact h.releasePure fd

end ProvableZdr.Gate.Proof.Procs
