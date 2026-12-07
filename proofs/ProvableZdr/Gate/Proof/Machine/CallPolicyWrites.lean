import ProvableZdr.Gate.Proof.Machine.CallPolicyFiles

namespace ProvableZdr.Gate.Proof.CallPolicy
open Spec Spec.Gate LinuxUser LinuxUserPrelude

/-- The target restrictions in the write and writev clause of the call policy. -/
def WriteTarget (tid : Tid) (target : OpenTarget) : Prop :=
  (∀ tty, target ≠ .tty tty) ∧ (∀ id, target = .file id → id = 7 ∧ tid = pid1)

private theorem slotTarget {s : KernelState} {fd : DescriptorNumber} {kind : OpenTarget → Prop} {f}
    (slot : Pid1OptionalDescriptor s fd kind) (found : descriptorFile? s pid1 fd = some f) :
    kind f.target := by
  rcases slot with empty | ⟨_, other, valid⟩
  · simp [found] at empty
  · cases Option.some.inj (other.symm.trans found)
    exact valid

private theorem parentWrite {s : KernelState} {fd : DescriptorNumber} {f} (fds : Pid1FdsSlots s)
    (found : descriptorFile? s pid1 fd = some f) (marker : fd = 0 → f.target ≠ .file 6) :
    WriteTarget pid1 f.target := by
  obtain ⟨nsm, socket, model, p3, p4, p5, p6, p7, high⟩ := fds
  by_cases bound : 8 ≤ fd
  · rw [high fd bound] at found
    contradiction
  have pipe {n file} (slot : Pid1PipeSlot s n) (hit : descriptorFile? s pid1 n = some file) :
      WriteTarget pid1 file.target := by
    obtain ⟨_, kind⟩ := slotTarget slot hit
    simp [WriteTarget, kind]
  have cases := (by decide : ∀ n : Nat, n < 8 → n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨
    n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7) fd (Nat.lt_of_not_ge bound)
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rcases slotTarget nsm found with file | driver
    · exact (marker rfl file).elim
    · simp [WriteTarget, driver]
  · obtain ⟨_, kind⟩ := slotTarget socket found
    simp [WriteTarget, kind]
  · rcases slotTarget model found with kind | ⟨_, kind⟩ <;> simp [WriteTarget, kind]
  · exact pipe p3 found
  · exact pipe p4 found
  · exact pipe p5 found
  · exact pipe p6 found
  · exact pipe p7 found

private theorem childWrite {s : KernelState} {tid fd f} (fds : ChildFds s)
    (child : tid ≠ pid1) (gate : childExecutable s tid ≠ some 4)
    (found : descriptorFile? s tid fd = some f) (marker : fd = 0 → f.target ≠ .file 6) :
    WriteTarget tid f.target := by
  simp only [descriptorFile?, Option.bind_eq_bind, Option.bind_eq_some_iff] at found
  obtain ⟨task, row, table, tabled, entry, slot, opened⟩ := found
  obtain ⟨kept, copied⟩ := fds.gate tid task table fd entry f child row gate tabled slot opened
  cases flag : entry.closeOnExec
  · obtain ⟨_, kind⟩ := (kept flag).pipe
    simp [WriteTarget, kind]
  · rcases copied flag with ⟨zero, file | ⟨_, driver⟩⟩ | ⟨_, _, sock⟩ |
        ⟨_, _, _, pipe⟩ | ⟨_, _, ⟨_, pipe⟩, _⟩
    · exact (marker zero file).elim
    all_goals simp_all [WriteTarget]

/-- On a table lookup, the only potential forbidden write among gate descriptors is the
boot marker in slot zero. Engine writes designate one of the two output pipe ends. -/
theorem writeDescriptor {s : KernelState} {c f} (mi : MachineInv s) (src : Source s c)
    (write : c.nr = 1 ∨ c.nr = 20)
    (found : descriptorFile? s c.tid (c.args.arg1.setWidth 32).toNat = some f)
    (marker : (c.args.arg1.setWidth 32).toNat = 0 → f.target ≠ .file 6) :
    WriteTarget c.tid f.target := by
  cases src with
  | parent parent _ =>
    rw [parent] at found ⊢
    exact parentWrite mi.fds.1 found marker
  | child child gate _ => exact childWrite mi.childFds child gate found marker
  | engine child image _ args =>
    obtain ⟨_, pipe⟩ := engineWriteTarget args write (mi.childFds.engine _ _ _ child image found)
    simp [WriteTarget, pipe]

end ProvableZdr.Gate.Proof.CallPolicy
