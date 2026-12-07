import ProvableZdr.Gate.Proof.Sub.ParkedPid1.ParkedSocketRelease

namespace ProvableZdr.Gate.Proof.Sub.ParkedPid1.ParkedSocket
open Spec Spec.Gate LinuxUser LinuxUserProofs LinuxUser.Syscalls Contracts.Wire Extra.KernelStop

/-- Across a retry, every open description naming the watched socket has the original ID. -/
def SessionOwner (ch : SessionFd) (k : KernelData) : Prop :=
  ∀ n f, k.openFiles.openFiles.get? n = some f → f.target = .socket ch.socket → n = ch.ofd

theorem SessionOwner.backwards {ch k u} (owner : SessionOwner ch k) (files : FilesKept k u) :
    SessionOwner ch u := by
  intro n f row target
  obtain ⟨old,was,tag⟩ := Pid1SocketFiles.socketBack_of_files files n f _ row target
  exact owner n old was tag

theorem live_owner {h s} {ch : SessionFd} (src : SourceFacts h s) (live : ch.live installed s) :
    SessionOwner ch s.external ∧ DescriptorRetains s.external ch.ofd := by
  obtain ⟨_,sock,_,found,_⟩ := live_peer live
  obtain ⟨desc,oldFile,oldRow,tag,_⟩ := live
  refine ⟨fun n f row target => src.extra.stop.ownership.1 _ sock _ _ _ _ found row oldRow target (target_of_live tag),?_⟩
  simp only [descriptorId,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at desc
  obtain ⟨t,_,table,tabled,entry,slot,id⟩ := desc
  exact ⟨t.fileTable,table,ch.fd,entry,tabled,slot,id⟩

/-- The last-reference release of another open file cannot erase the watched socket.
A release of its own open file encounters the parent's live descriptor. -/
private theorem onePure {ch k file} (owner : SessionOwner ch k) (ref : DescriptorRetains k ch.ofd)
    (present : (k.socket? ch.socket).isSome = true) :
    ((k.releaseOpenFile file).socket? ch.socket).isSome = true := by
  have same : (VM.releasedFileResources k file).sockets = k.sockets := Files.release_resource_sockets k file
  rw [KernelData.releaseOpenFile_eq]
  split
  · exact present
  · rename_i unused
    split
    · rename_i sid target
      obtain ⟨f,row,tag⟩ := Option.map_eq_some_iff.mp target
      have tagS : f.target = .socket sid := by
        revert tag; cases f.target <;> intro h <;> first | (cases h; done) | (cases h; rfl)
      have apart : sid ≠ ch.socket := by
        rintro rfl
        have id := owner file f row tagS
        exact unused (id ▸ ref.held)
      let m := VM.releasedFileResources k file
      change ((m.sockets.sockets.erase sid)[ch.socket]?).isSome = true
      have cmp : compare sid ch.socket ≠ .eq := fun eq => apart (Std.LawfulEqCmp.eq_of_compare eq)
      simpa only [Std.TreeMap.getElem?_erase,cmp,ite_false] using
        (show (m.sockets.sockets[ch.socket]?).isSome = true from same ▸ present)
    all_goals simpa only [KernelData.socket?,same] using present

theorem waitRelease {ch k u files es} (owner : SessionOwner ch k) (keep : DescriptorRetains u ch.ofd)
    (present : (k.socket? ch.socket).isSome = true) (net : OnlyVsockSockets k)
    (released : k.releaseOpenFilesChecked files = .ok (u,es)) : (u.socket? ch.socket).isSome = true := by
  have initial := keep.of_tables (Resume.releaseMany (.inl net) released).tables.symm
  let Inv (g : KernelData) := SessionOwner ch g ∧ DescriptorRetains g ch.ofd ∧ (g.socket? ch.socket).isSome = true ∧ OnlyVsockSockets g
  obtain ⟨fold, -⟩ := KernelData.releaseOpenFilesChecked_ok released
  have after : Inv u := KernelData.releaseFold_rec Inv ⟨owner,initial,present,net⟩ (fun g file v prior _ e => by
    subst e
    have frame := Quiet.releaseOpenFile_quiet g file
    exact ⟨prior.1.backwards frame.files,prior.2.1.of_tables frame.tables,onePure prior.1 prior.2.1 prior.2.2.1,
      (Files.release_file_survivors g file).protocols prior.2.2.2⟩) fold
  exact after.2.2.1

end ProvableZdr.Gate.Proof.Sub.ParkedPid1.ParkedSocket
