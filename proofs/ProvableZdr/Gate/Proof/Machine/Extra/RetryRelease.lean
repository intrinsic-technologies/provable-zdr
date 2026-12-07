import ProvableZdr.Gate.Proof.Machine.Extra.KernelStop
import ProvableZdr.Gate.Proof.MachineWaits

namespace ProvableZdr.Gate.Proof.Extra.KernelStop
open Spec Spec.Gate LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUser.Syscalls

/-- A measured wait has at most one release candidate. When the retry blocks on
the same first reference, the blocked task still holds that file and the sweep is empty. -/
theorem releaseOrder_of_reblocked {k : KernelData} {tid t e old wait}
    (gate : GateWait old) (row : k.task? tid = some t) (phase : t.phase = .blocked e wait)
    (ref : old.references.head? = wait.references.head?) : old.releaseOrder k.openFileHeld = [] := by
  have held : t.heldWait = some wait := by simp [Task.heldWait,phase]
  have kept {file : OpenFileId} (head : some file = wait.references.head?) : k.openFileHeld file = true :=
    held_by_wait row held (List.mem_of_mem_head? head.symm)
  have shape : old.references = [] ∨ ∃ f, old.references = [f] := by
    cases old <;> first | exact (False.elim gate) | exact .inl rfl | exact .inr ⟨_,rfl⟩ | skip
    case socket w =>
      cases w <;> try exact False.elim gate
      rename_i v
      cases v <;> exact .inr ⟨_,rfl⟩
  have order : old.releaseOrder k.openFileHeld = old.references.filter (!k.openFileHeld ·) := by
    cases old <;> first | rfl | exact False.elim gate
  rw [order]
  rcases shape with empty | ⟨f,single⟩
  · simp [empty]
  · have head : some f = wait.references.head? := by simpa only [single,List.head?_cons] using ref
    simp [single,kept head]

/-- Reblocking a measured wait leaves the pre-release kernel and its open-file table intact. -/
theorem release_of_reblocked {k m : KernelData} {tid t e old wait events}
    (gate : GateWait old) (row : k.task? tid = some t) (phase : t.phase = .blocked e wait)
    (ref : old.references.head? = wait.references.head?)
    (release : k.releaseOpenFilesChecked (old.releaseOrder k.openFileHeld) = .ok (m,events)) :
    m = k ∧ events = [] := by
  rw [releaseOrder_of_reblocked gate row phase ref] at release
  cases release
  -- lean-x86 (`LinuxLemmas.Close`): the checked fold's outputs are `releaseOutputs k k`.
  exact ⟨rfl,KernelData.releaseOutputs_self k⟩

end ProvableZdr.Gate.Proof.Extra.KernelStop
