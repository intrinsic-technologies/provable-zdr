import ProvableZdr.Gate.Proof.Sub.ChildSetup.ResourceDelivery
import ProvableZdr.Gate.Proof.Sub.SealSite.ChildMarkerRetry
import ProvableZdr.Gate.Proof.Machine.Extra.ChildMarkerWait

namespace ProvableZdr.Gate.Proof.Sub.ChildSetup.MarkerRetry
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls Extra Extra.ChildTrack
open KernelStop KernelStop.IoFrames KernelFrame

/-- The retry either stages an exit or retains the reporter's three pipe
descriptions, address space and original one-byte wait on a reblock. -/
def Post (k u : KernelData) (tid : Tid) (t : Task) (e : SyscallEntry) (wait : Wait) : Prop :=
  (∀ b, u.task? tid = some b → ∃ w, b.phase = .exiting w) ∨
  MarkerResources k u ∧ u.spaces = k.spaces ∧ u.backing = k.backing ∧
    ∃ b, u.task? tid = some b ∧ b.space = t.space ∧
      ((∃ v, b.phase = .parked (e.complete v)) ∨ b.phase = .blocked e wait ∨ ∃ code, b.phase = .interrupted e code)

def Slotted (k : KernelData) (file : OpenFileId) : Prop :=
  ∃ tab table fd entry, k.fileTable? tab = some table ∧ table.descriptors.get? fd = some entry ∧ entry.openFileId = file

theorem Slotted.of_descriptor {s : KernelState} {tid fd file} (held : descriptorId s tid fd = some file) :
    Slotted s.external file := by
  simp only [descriptorId,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at held
  obtain ⟨t,_,tab,table,e,slot,rfl⟩ := held
  exact ⟨t.fileTable,tab,fd,e,table,slot,rfl⟩

/-- The scalar wait holds one OFD. Its descriptor remains installed throughout
the retry, so restoring the old selection releases an empty list. -/
theorem release_eq {k u : KernelData} {file es} {wait : Wait} (held : Slotted k file)
    (order : wait.releaseOrder k.openFileHeld = [file].filter (fun id => !k.openFileHeld id))
    (released : k.releaseOpenFilesChecked (wait.releaseOrder k.openFileHeld) = .ok (u,es)) : u = k := by
  obtain ⟨_,_,_,_,tab,slot,rfl⟩ := held
  have used := TwoProcessFrame.held_of_descriptor k tab slot
  rw [order] at released
  simp [used] at released
  cases released
  rfl

theorem Slotted.transfer {k u : KernelData} {file} (slot : Slotted k file) (tables : u.fileTables = k.fileTables) :
    Slotted u file := by
  obtain ⟨id,tab,fd,e,was,found,eq⟩ := slot
  exact ⟨id,tab,fd,e,by simpa only [KernelData.fileTable?,tables] using was,found,eq⟩

theorem current (k : KernelData) (pick : Option Tid) : MarkerResources k {k with current := pick} :=
  ⟨rfl,rfl,fun _ => rfl,fun _ _ _ hit _ => hit⟩

theorem start {k : KernelData} {tid t} (found : k.task? tid = some t) (entry : SyscallEntry) :
    MarkerResources k (pipeRetryCaller k tid t entry) :=
  (current k (some tid)).trans (MarkerResources.setTask (k := {k with current := some tid}) found _ rfl)

theorem body {c last : Context} {out file buffers count done opened id}
    (lookup : c.kernel.openFiles.openFiles.get? file = some opened) (kind : opened.target = .pipe id)
    (ran : (Pipe.resumeWrite file buffers count done).run c = .ok (out,last)) (alive : out ≠ .exits) :
    MarkerResources c.kernel last.kernel := by
  unfold Pipe.resumeWrite at ran
  obtain ⟨⟨f,p⟩,mid,got,pass⟩ := Contracts.Attempt.run_bind_ok ran
  cases (held_pipe_run lookup kind).symm.trans got
  exact (privconst% ProvableZdr.Gate.Proof.Sub.ChildSetup.MarkerResources
    ProvableZdr.Gate.Proof.Sub.ChildSetup.pipeResources) (PipeEdit.writePass _ _ _ _ _ _ _ pass alive)

end ProvableZdr.Gate.Proof.Sub.ChildSetup.MarkerRetry
