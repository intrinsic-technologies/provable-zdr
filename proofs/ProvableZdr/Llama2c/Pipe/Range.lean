import ProvableZdr.Llama2c.Pipe.Mapped
import LinuxUserProofs.Memory.AddressSpace

namespace ProvableZdr.Llama2c.Pipe

open LinuxUser

/-- The page supplied by the model for one byte of a kernel user copy. -/
def CopyPage (sp : AddressSpace) (bk : BackingStore) (access : AddressSpace.Access)
    (addr : Nat) : Prop :=
  ∃ m, sp.mappingAt? addr = some m ∧ m.kernelAllows access = true ∧ m.backing.any bk.allocated = true

/-- A complete prefix witnesses page permissions and backing throughout the range. -/
theorem copyPage_of_full {sp bk access a n} (full : AddressSpace.accessiblePrefix sp bk access a n = n)
    {p : Nat} (lo : a ≤ p) (hi : p < a+n) : CopyPage sp bk access p := by
  have pos : n ≠ 0 := by omega
  simp only [AddressSpace.accessiblePrefix, pos, ↓reduceIte] at full
  have loop (fuel start : Nat) (here : start ≤ p)
      (reach : a+n ≤ AddressSpace.accessiblePrefix.go sp bk access a n start fuel) :
      CopyPage sp bk access p := by
    induction fuel generalizing start with
    | zero => change a+n ≤ start at reach; omega
    | succ fuel ih =>
      simp only [AddressSpace.accessiblePrefix.go] at reach
      split at reach
      next m mapped =>
        split at reach
        next good =>
          by_cases inside : p < (start / BackingStore.pageSize + 1) * BackingStore.pageSize
          · have same : p / BackingStore.pageSize = start / BackingStore.pageSize := by
              simp only [BackingStore.pageSize] at *; omega
            exact ⟨m, by simpa only [AddressSpace.mappingAt?, same] using mapped,
              Bool.and_eq_true_iff.mp good⟩
          · apply ih _ (by omega) reach
        next => omega
      next => omega
  apply loop (BackingStore.pagesSpanned a n) a lo
  omega

/-- Conversely a covered interval passes the model's complete prefix check. -/
theorem full_of_copyPages {sp bk access a n}
    (each : ∀ p, a ≤ p → p < a+n → CopyPage sp bk access p) :
    AddressSpace.accessiblePrefix sp bk access a n = n := by
  by_cases z : n = 0
  · simp [z, AddressSpace.accessiblePrefix]
  have loop (fuel start : Nat) (lo : a ≤ start) (hi : start ≤ a+n)
      (enough : (a+n-1) / BackingStore.pageSize < start / BackingStore.pageSize + fuel) :
      AddressSpace.accessiblePrefix.go sp bk access a n start fuel = a+n := by
    induction fuel generalizing start with
    | zero =>
      simp only [BackingStore.pageSize] at enough
      change start = a+n; omega
    | succ fuel ih =>
      by_cases endAt : start = a+n
      · subst start
        exact LinuxUserProofs.Memory.accessiblePrefix_go_end ..
      obtain ⟨m, mapped, allowed, allocated⟩ := each start lo (by omega)
      change sp.mapping? (start / BackingStore.pageSize) = some m at mapped
      simp only [AddressSpace.accessiblePrefix.go, mapped, allowed, allocated, Bool.true_and, ↓reduceIte]
      by_cases last : min (a+n) ((start / BackingStore.pageSize + 1)*BackingStore.pageSize) = a+n
      · rw [last]; exact LinuxUserProofs.Memory.accessiblePrefix_go_end ..
      apply ih <;> simp only [BackingStore.pageSize] at * <;> omega
  have done := loop (BackingStore.pagesSpanned a n) a (by omega) (by omega)
    (by simp only [BackingStore.pagesSpanned, BackingStore.pageSize]; omega)
  simp [AddressSpace.accessiblePrefix, z, done]

/-- Reads of chunks and truncated scatter destinations check subranges of the original buffer. -/
theorem full_slice {sp bk access a n start count}
    (full : AddressSpace.accessiblePrefix sp bk access a n = n)
    (_lo : a ≤ start) (hi : start+count ≤ a+n) :
    AddressSpace.accessiblePrefix sp bk access start count = count :=
  full_of_copyPages fun _ left right => copyPage_of_full full (by omega) (by omega)

/-- User-space range checks are likewise inherited by every slice. -/
theorem range_slice {a n start count : Nat} (r : AddressSpace.isUserRange a n = true)
    (_lo : a ≤ start) (hi : start+count ≤ a+n) :
    AddressSpace.isUserRange start count = true := by
  simp only [AddressSpace.isUserRange, Bool.and_eq_true, decide_eq_true_eq] at *
  omega

/-- For a complete ordinary range the observational readPrefix and the handler's readBytes
select the same bytes, including reads from a copy-on-write file page. -/
theorem copy_bytes {sp : AddressSpace} {bk : BackingStore} {a n : Nat}
    (range : AddressSpace.isUserRange a n = true) (full : sp.accessiblePrefix bk .read a n = n) :
    sp.readBytes bk a n = some (sp.readPrefix bk .read a n).bytes := by
  have sequence (a n : Nat) (range : AddressSpace.isUserRange a n = true)
      (full : sp.accessiblePrefix bk .read a n = n) :
      (sp.readPrefix bk .read a n).bytes = (List.range n).map (fun i => sp.readByte bk (a+i)) := by
    induction n generalizing a with
    | zero => rfl
    | succ n ih =>
      have user : AddressSpace.isUserAddress a = true := by
        simp only [AddressSpace.isUserRange, AddressSpace.isUserAddress, Bool.and_eq_true, decide_eq_true_eq] at *
        omega
      obtain ⟨m, which, good, allocated⟩ := copyPage_of_full full (p := a) (by omega) (by omega)
      obtain ⟨page, backed, _⟩ := (Option.any_eq_true _ _).mp allocated
      have reads : sp.readByte? bk .read a = some (sp.readByte bk a) := by
        simp [AddressSpace.readByte?, AddressSpace.readByte, AddressSpace.resolve, which, backed,
          (Bool.and_eq_true_iff.mp good).1]
      have tail := ih (a+1) (range_slice range (by omega) (by omega)) (full_slice full (by omega) (by omega))
      simp only [AddressSpace.readPrefix, user, Bool.not_true, Bool.false_eq_true, ite_false, reads,
        tail, List.range_succ_eq_map, List.map_cons, List.map_map, Nat.add_zero]
      congr 1
      apply List.map_congr_left
      intro i _
      simp [Nat.add_assoc, Nat.add_comm 1 i]
  simp [AddressSpace.readBytes, full, guard, sequence a n range full]

end ProvableZdr.Llama2c.Pipe
