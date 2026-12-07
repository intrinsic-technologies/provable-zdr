import ProvableZdr.Gate.Proof.Machine.ChildIoctl
import ProvableZdr.Gate.Proof.Files.SocketClose
import LinuxUserProofs.VM.OpenFresh

/-! # Descriptor leaves of the child reply cases

`close` (3) removes one descriptor of the caller and may release its description; no table gains
a descriptor, so it leaves `Handled`. -/

namespace ProvableZdr.Gate.Proof
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls

/-! ## Releasing an open description -/

namespace Quiet

theorem releaseDriverFile (k : KernelData) (file : OpenFileId) :
    Quiet k (k.releaseDriverFile file) := by
  unfold KernelData.releaseDriverFile
  repeat' first | exact Quiet.refl _ | exact Quiet.irq _ _ | split

theorem releaseDriverReferences (k : KernelData) (file : OpenFileId) :
    Quiet k (k.releaseDriverReferences file) := by
  have irq (s : KernelData) : Quiet s (s.releaseEventfdIrqfd file) := by
    unfold KernelData.releaseEventfdIrqfd
    apply List.foldlRecOn (motive := fun u => Quiet s u) _ _ (.refl _)
    rintro u prev ⟨id, vm⟩ _
    exact prev.trans (Quiet.modifyKvmVm _ _ _)
  have io (s : KernelData) : Quiet s (s.releaseEventfdIoeventfds file) := by
    unfold KernelData.releaseEventfdIoeventfds
    apply List.foldlRecOn (motive := fun u => Quiet s u) _ _ (.refl _)
    rintro u prev ⟨id, vm⟩ _
    exact prev.trans (Quiet.modifyKvmVm _ _ _)
  unfold KernelData.releaseDriverReferences
  repeat' first | exact Quiet.refl _ | exact (irq _).trans (io _) | split

theorem dropUnopenedPipes (k : KernelData) : Quiet k k.dropUnopenedPipes := Quiet.same

/-- The final release of a description: its driver state, the description, the wake-ups of a pipe
it was an end of, and the pipes no description names any more. -/
theorem releaseResources (k : KernelData) (file : OpenFileId) : Quiet k
    (LinuxUserProofs.VM.releasedFileResources k file) := by
  unfold LinuxUserProofs.VM.releasedFileResources
  dsimp only
  refine Quiet.trans ?_ (dropUnopenedPipes _)
  have base := ((releaseDriverFile k file).trans (releaseDriverReferences _ file)).trans
    (eraseFile _ file)
  repeat' first
    | exact base
    | exact base.trans ((notifyPipeReaders _ _ _).trans (notifyPipeWriters _ _ _))
    | split

/-- The release of a description, held or not. A released socket leaves the socket table only. -/
theorem releaseOpenFile_quiet (k : KernelData) (file : OpenFileId) :
    Quiet k (k.releaseOpenFile file) := by
  rw [KernelData.releaseOpenFile_eq]
  split
  · exact .refl _
  · split <;> exact (releaseResources k file).trans Quiet.same

theorem releaseOpenFile {k u : KernelData} {file : OpenFileId} {es : List Event}
    (_old : OnlyVsockSockets k) (run : k.releaseOpenFileE file = .ok (u, es)) : Quiet k u := by
  obtain ⟨rfl, -⟩ := KernelData.releaseOpenFileE_ok run
  exact releaseOpenFile_quiet k file

theorem releaseChecked {k u : KernelData} {file : OpenFileId} {es : List Event}
    (_old : OnlyVsockSockets k) (run : k.releaseOpenFileCheckedE file = .ok (u, es)) : Quiet k u := by
  obtain ⟨-, rfl, -⟩ := KernelData.releaseOpenFileCheckedE_ok run
  exact releaseOpenFile_quiet k file

end Quiet

open scoped LinuxUserProofs.VM.FileTableOrder in
/-- A table loses one descriptor. -/
theorem Handled.eraseDescriptor (k : KernelData) (table : FileTableId) (fd : DescriptorNumber) :
    Handled k (k.modifyFileTable table (·.erase fd)) := by
  have tables : TablesKept k (k.modifyFileTable table (·.erase fd)) := by
    intro id after found
    simp only [KernelData.fileTable?, KernelData.modifyFileTable, Std.TreeMap.get?_eq_getElem?,
      Std.TreeMap.getElem?_modify] at found
    split at found
    · rename_i eq
      obtain rfl : table = id := Std.LawfulEqCmp.eq_of_compare eq
      obtain ⟨before, was, rfl⟩ := Option.map_eq_some_iff.mp found
      refine ⟨before, by simpa only [KernelData.fileTable?, Std.TreeMap.get?_eq_getElem?] using was,
        fun other entry slot => ?_⟩
      simp only [FileTable.erase, Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_erase] at slot
      split at slot
      · contradiction
      · simpa only [Std.TreeMap.get?_eq_getElem?] using slot
    · exact ⟨after, by simpa only [KernelData.fileTable?, Std.TreeMap.get?_eq_getElem?] using found,
        fun _ _ slot => slot⟩
  have kept : ChildKept k (k.modifyFileTable table (·.erase fd)) :=
    ⟨fun _ => rfl, tables, .refl _, fun _ t found => ⟨t, found, .refl t⟩,
      fun _ _ _ _ _ selected => selected⟩
  exact ⟨kept.replied, ReadyKept.same, fun _ => Coverage.Kept.same rfl rfl, .same rfl⟩

namespace Walk

/-- A value-returning handler, as the catalog wraps it, on a run in hand. -/
theorem returning_run {body : RawArguments → SysM (BitVec 64)} {raw : RawArguments}
    {ctx last : Context} {out : Outcome}
    (ran : (Handler.returning body raw).run ctx = .ok (out, last)) :
    ∃ v, (body raw).run ctx = .ok (v, last) ∧ NoRestore out := by
  unfold Handler.returning at ran
  rw [StateT.run_map] at ran
  cases inner : (body raw).run ctx with
  | error stop => rw [inner] at ran; cases ran
  | ok pair =>
    obtain ⟨v, mid⟩ := pair
    rw [inner] at ran
    cases ran
    exact ⟨v, rfl, ⟨fun _ _ => nofun, fun _ _ => nofun⟩⟩

end Walk

namespace Handlers
open Walk

/-- `close` (3): the caller drops one descriptor and the kernel runs its checked release. -/
theorem close {k raw answers cpu r} (sockets : OnlyVsockSockets k)
    (ran : Syscalls.execute k 3 raw answers cpu = .ok r) :
    Handled k r.kernel ∧ NoRestore r.outcome := by
  refine Yields.dispatch_at (handler := Handler.returning fun raw =>
    LinuxUser.Syscalls.Files.Close.execute (LinuxUser.Syscalls.Files.Close.Arguments.decode raw))
    rfl (fun body => ?_) ran
  obtain ⟨v, inner, good⟩ := returning_run body
  refine ⟨?_, good⟩
  rcases Files.close_run_release _ inner with same | ⟨table, fd, file, events, released⟩
  · rw [same]; exact .refl _
  · exact (Handled.eraseDescriptor k table fd).trans
      (.of_quiet (Quiet.releaseChecked (fun id s found => sockets id s found) released))

end Handlers

end ProvableZdr.Gate.Proof
