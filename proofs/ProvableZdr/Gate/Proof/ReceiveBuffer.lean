import ProvableZdr.Gate.Proof.ReceiveArgs
import ProvableZdr.Gate.Proof.ScrubProgress

namespace ProvableZdr.Gate.Proof.Receive
open Spec Spec.Gate LinuxUser LinuxUserProofs

private theorem prefix_eq {left right : AddressSpace} {l r : BackingStore} (addr len : Nat)
    (kept : ∀ j < len, AddressSpace.isUserAddress (addr+j) = true →
      left.readByte? l .read (addr+j) = right.readByte? r .read (addr+j)) :
    (left.readPrefix l .read addr len).bytes = (right.readPrefix r .read addr len).bytes := by
  induction len generalizing addr with
  | zero => rfl
  | succ n ih =>
    cases user : AddressSpace.isUserAddress addr
    · simp [AddressSpace.readPrefix,user]
    have head := kept 0 (Nat.succ_pos _) (by simpa using user)
    simp only [Nat.add_zero] at head
    have tail := ih (addr+1) (fun j hj valid => by
      simpa only [Nat.add_assoc,Nat.add_comm 1 j] using
        kept (j+1) (by omega) (by simpa only [Nat.add_assoc,Nat.add_comm 1 j] using valid))
    cases byte : right.readByte? r .read addr <;> simp [AddressSpace.readPrefix,user,head,byte,tail]

/-- Pointwise preservation suffices even when PID 1 has been descheduled or
the address-space records at the two endpoints differ. The destination image
witness supplies the mapped space also for an empty chunk. -/
theorem bytesAt_of_gateByte {h s t addr b} (machine : Control.MachineControl h t)
    {next : Task} (present : t.external.task? pid1 = some next)
    (old : bytesAt s addr b)
    (kept : ∀ j < b.size, Control.gateByte t (addr+j) = Control.gateByte s (addr+j)) :
    bytesAt t addr b := by
  obtain ⟨_,_,_,space,_,vm,_⟩ := machine.images.source
  unfold bytesAt memory at old ⊢
  cases task : s.external.task? pid1 with
  | none => simp [task] at old
  | some parent =>
    cases mapped : s.external.space? parent.space with
    | none => simp [task,mapped] at old
    | some original =>
      have spaceId := machine.images.taskSpace _ present
      have mapped' : t.external.space? next.space = some space := by rw [spaceId]; exact vm
      have same := prefix_eq (left := space) (right := original)
        (l := t.external.backing) (r := s.external.backing) addr b.size (by
          intro j hj user
          simpa [Control.gateByte,task,mapped,present,mapped',user] using kept j hj)
      simpa only [present,mapped',task,mapped,bind,Option.bind,same] using old

/-- A bytewise frame for each edge of a reached suffix transports an entire
buffer from the state just after the distinguished edge to its endpoint. -/
theorem bytesAt_after_suffix {pre post reply t addr b} (reach : Reached installed (pre ++ reply :: post) t)
    (old : bytesAt reply.after addr b)
    (m : Control.MachineControl (pre ++ reply :: post) t)
    {task : Task} (present : t.external.task? pid1 = some task)
    (kept : ∀ e ∈ post, ∀ j < b.size,
      Control.gateByte e.after (addr+j) = Control.gateByte e.before (addr+j)) :
    bytesAt t addr b := by
  apply bytesAt_of_gateByte m present old
  intro j hj
  clear m present
  obtain ⟨rev,rfl⟩ : ∃ rev, post = rev.reverse := ⟨post.reverse, by simp⟩
  induction rev generalizing t with
  | nil =>
    simp only [List.reverse_nil] at reach
    generalize eq : pre ++ [reply] = history at reach
    cases reach with
    | boot => simp at eq
    | snoc _ _ =>
      obtain ⟨_,last⟩ := List.append_singleton_inj.mp eq
      cases last
      rfl
  | cons edge tail ih =>
    simp only [List.reverse_cons] at reach kept
    rw [← List.cons_append, ← List.append_assoc] at reach
    generalize eq : (pre ++ reply :: tail.reverse) ++ [edge] = history at reach
    cases reach with
    | boot => simp at eq
    | snoc past _ =>
      obtain ⟨rfl,last⟩ := List.append_singleton_inj.mp eq
      cases last
      exact (kept _ (List.mem_append_right _ (List.mem_singleton_self _)) j hj).trans (ih past (fun e he => kept e (List.mem_append_left _ he)))

/-- Transport an observation of the read reply across an actual suffix of
the reached history, including scheduler and kernel edges. -/
theorem returned_chunk_at {pre post reply t c addr b} (reach : Reached installed (pre ++ reply :: post) t)
    (parent : c.tid = pid1) (read : returnedBytes reply c addr = some b)
    (m : Control.MachineControl (pre ++ reply :: post) t)
    {task : Task} (present : t.external.task? pid1 = some task)
    (kept : ∀ e ∈ post, ∀ j < b.size,
      Control.gateByte e.after (addr.toNat+j) = Control.gateByte e.before (addr.toNat+j)) :
    bytesAt t addr.toNat b :=
  bytesAt_after_suffix reach (returned_body_bytes parent read) m present kept

end ProvableZdr.Gate.Proof.Receive
