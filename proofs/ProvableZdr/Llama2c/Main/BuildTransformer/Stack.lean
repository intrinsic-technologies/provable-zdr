import ProvableZdr.Llama2c.Game.Cuts
import LinuxUserProofs.Lift.Eval

namespace ProvableZdr.Llama2c.Composition

open LinuxUser LinuxUserProofs

private theorem fullPrefixByte (sp : AddressSpace) (bk : BackingStore) (a n : Nat)
    (full : (sp.readPrefix bk .read a n).bytes.length = n) (i : Nat) (hi : i < n) :
    a + i < AddressSpace.userAddressLimit ∧ (sp.readByte? bk .read (a + i)).isSome := by
  induction n generalizing a i with
  | zero => omega
  | succ n ih =>
    rw [AddressSpace.readPrefix] at full
    split at full
    · simp at full
    · rename_i user
      split at full
      · simp at full
      · rename_i byte got
        have tail := Nat.succ.inj full
        cases i with
        | zero =>
          simp only [Nat.add_zero]
          exact ⟨by simpa [AddressSpace.isUserAddress] using user, by simp [got]⟩
        | succ i =>
          simpa only [Nat.add_succ, Nat.succ_add] using ih (a + 1) tail i (by omega)

private theorem readPermission {sp : AddressSpace} {bk : BackingStore} {a : Nat}
    (present : (sp.readByte? bk .read a).isSome) :
    ∃ m, sp.mappingAt? a = some m ∧ m.pagePermissions.allows .read = true := by
  cases mapped : sp.mappingAt? a with
  | none => simp [AddressSpace.readByte?, AddressSpace.resolve, mapped] at present
  | some m =>
    cases backed : m.backing with
    | none => simp [AddressSpace.readByte?, AddressSpace.resolve, mapped, backed] at present
    | some page =>
      have perm : m.permissions.allows .read = true := by
        cases h : m.permissions.allows .read <;>
          simp_all [AddressSpace.readByte?, AddressSpace.resolve]
      refine ⟨m, rfl, ?_⟩
      cases kind : m.kind <;> cases state : m.fileState <;>
        simpa [AddressSpace.Mapping.pagePermissions, backed, kind, state,
          AddressSpace.Permissions.allows, Bool.or_assoc] using perm

/-- A complete positive-width read lies below the modeled user address limit. -/
theorem Word.bound {s : KernelState} {a : BitVec 64} {n v : Nat}
    (word : Word s a n v) (positive : 0 < n) : a.toNat + n ≤ AddressSpace.userAddressLimit := by
  obtain ⟨sp, _, bytes⟩ := word
  have full : (sp.readPrefix s.external.backing .read a.toNat n).bytes.length = n := by simp [bytes]
  have last := (fullPrefixByte sp s.external.backing a.toNat n full (n-1) (by omega)).1
  omega

/-- A positive-width word at a physical cut supplies the read permission checked by a lifted load. -/
theorem Word.readable {s : KernelState} {a : BitVec 64} {n v : Nat}
    (word : Word s a n v) (positive : 0 < n) : Readable s.external a n := by
  have bound := word.bound positive
  obtain ⟨sp, selected, bytes⟩ := word
  have full : (sp.readPrefix s.external.backing .read a.toNat n).bytes.length = n := by simp [bytes]
  have byte := fullPrefixByte sp s.external.backing a.toNat n full
  constructor
  · exact Nat.le_trans bound (by decide)
  · intro i hi
    have current : Memory.space s.external = sp :=
      congrArg (fun o : Option AddressSpace => o.getD {}) selected
    rw [current]
    exact readPermission (byte i hi).2

private theorem equalOfBytes {n v w : Nat} (left : v < 256^n) (right : w < 256^n)
    (bytes : ∀ i < n, v / 256^i % 256 = w / 256^i % 256) : v = w := by
  induction n generalizing v w with
  | zero => simp at left right; omega
  | succ n ih =>
    have upper {x : Nat} (lt : x < 256^(n+1)) : x / 256 < 256^n :=
      (Nat.div_lt_iff_lt_mul (by decide)).2 (by simpa [Nat.pow_succ] using lt)
    have high : v / 256 = w / 256 := by
      apply ih (upper left) (upper right)
      intro i inside
      simpa [Nat.div_div_eq_div_mul, Nat.pow_succ, Nat.mul_comm] using bytes (i+1) (by omega)
    have low := bytes 0 (by omega)
    simp only [Nat.pow_zero, Nat.div_one] at low
    omega

/-- A physical word determines its bounded little-endian value. -/
theorem Word.unique {s : KernelState} {a : BitVec 64} {n v w : Nat}
    (first : Word s a n v) (second : Word s a n w) (lv : v < 256^n) (lw : w < 256^n) : v = w := by
  obtain ⟨sp, selected, left⟩ := first
  obtain ⟨sp', selected', right⟩ := second
  obtain rfl := Option.some.inj (selected.symm.trans selected')
  have bytes := left.symm.trans right
  apply equalOfBytes lv lw
  intro i hi
  have same := congrArg (fun xs : List UInt8 => xs[i]?.map UInt8.toNat) bytes
  simpa [List.getElem?_map, List.getElem?_range, hi, UInt8.toNat_ofNat] using same

end ProvableZdr.Llama2c.Composition
