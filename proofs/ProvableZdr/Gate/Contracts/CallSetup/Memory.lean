import ProvableZdr.Gate.Proof.Crypto.Operation

namespace ProvableZdr.Gate.Proof.CallSetup
open Spec Spec.Gate LinuxUser LinuxUserProofs X86 Prelude Crypto

private def pageBytes (pages : List Nat) : List (BitVec 64) :=
  pages.flatMap fun p => (List.range BackingStore.pageSize).map fun i =>
    BitVec.ofNat 64 (p * BackingStore.pageSize + i)

private theorem in_pageBytes {pages : List Nat} {a : BitVec 64}
    (page : a.toNat / BackingStore.pageSize ∈ pages) : a ∈ pageBytes pages := by
  apply List.mem_flatMap.mpr
  refine ⟨_, page, List.mem_map.mpr ⟨a.toNat % BackingStore.pageSize, ?_, ?_⟩⟩
  · exact List.mem_range.mpr (Nat.mod_lt _ (by decide))
  · simp [Nat.div_add_mod']

private def tableByte (a : BitVec 64) : Option UInt8 :=
  let n := a.toNat
  if 0x1000 ≤ n ∧ n < 0x1008 then
    some (UInt8.ofNat ((0x2027 : Nat) >>> (8 * (n - 0x1000)) % 256))
  else if 0x2000 ≤ n ∧ n < 0x2020 then
    some (UInt8.ofNat (((((n - 0x2000) / 8) <<< 30 ||| 0xe7 : Nat) >>>
      (8 * ((n - 0x2000) % 8))) % 256))
  else none

private def collect (cell : BitVec 64 → Option UInt8) : List (BitVec 64) → X86.Machine.Ram
  | [] => {}
  | a :: rest =>
    let tail := collect cell rest
    match cell a with
    | none => tail
    | some b => tail.insert a b

private theorem collect_get (cell : BitVec 64 → Option UInt8) (xs : List (BitVec 64)) (a : BitVec 64) :
    (collect cell xs)[a]? = if a ∈ xs then cell a else none := by
  induction xs with
  | nil => simp [collect]
  | cons x xs ih =>
    by_cases eq : x = a
    · subst x
      cases hx : cell a <;> simp [collect, hx, ih]
    · have ne := Ne.symm eq
      cases hx : cell x <;> simp [collect, hx, Std.ExtHashMap.getElem?_insert, eq, ne, ih]

private def cell (space : AddressSpace) (backing : BackingStore) (a : BitVec 64) : Option UInt8 :=
  (tableByte a).or (if a.toNat < 2^32 then space.readByte? backing .read a.toNat else none)

/-- Identity page-table entries and the readable low bytes of a single process. -/
def snapshot (space : AddressSpace) (backing : BackingStore) : X86.Machine.Ram :=
  collect (cell space backing) (pageBytes (1 :: 2 :: space.pages.keys))

private theorem readPage {space : AddressSpace} {backing : BackingStore} {n : Nat}
    (read : (space.readByte? backing .read n).isSome) :
    n / BackingStore.pageSize ∈ space.pages.keys := by
  apply Std.TreeMap.mem_keys.mpr
  apply Std.TreeMap.mem_iff_isSome_getElem?.mpr
  cases hp : space.pages[n / BackingStore.pageSize]? with
  | none =>
    simp [AddressSpace.readByte?, AddressSpace.resolve, AddressSpace.mappingAt?,
      AddressSpace.mapping?, hp, bind, Option.bind] at read
  | some p => rfl

private theorem snapshot_get (space : AddressSpace) (backing : BackingStore) (a : BitVec 64) :
    (snapshot space backing)[a]? = cell space backing a := by
  unfold snapshot
  rw [collect_get]
  split
  · rfl
  · rename_i missing
    symm
    unfold cell tableByte
    dsimp only
    split
    · rename_i bounds
      exact (missing (in_pageBytes (by simp only [List.mem_cons]; left; change a.toNat / 4096 = 1; omega))).elim
    split
    · rename_i bounds
      exact (missing (in_pageBytes (by simp only [List.mem_cons]; right; left; change a.toNat / 4096 = 2; omega))).elim
    by_cases low : a.toNat < 2^32
    · simp only [low, ite_true, Option.none_or]
      cases rd : space.readByte? backing .read a.toNat with
      | none => rfl
      | some b =>
        exact (missing (in_pageBytes (by right; right; exact readPage (by rw [rd]; rfl)))).elim
    · simp [low]

/-- The bare page walker reads the PML4 entry and the four 1 GiB PDPT entries. -/
theorem snapshot_tables {space backing} {r : X86.Machine.RamState}
    (ram : r.external = snapshot space backing) (cr3 : r.CR3 = 0x1000) :
    IdentityMappedMemory r := by
  refine ⟨cr3, fun i => ?_, fun page i => ?_⟩
  · rw [ram, snapshot_get]
    have entry : ∀ j : Fin 8, tableByte (BitVec.ofNat 64 (0x1000 + j.val)) =
        some (UInt8.ofNat ((0x2027 : Nat) >>> (8 * j.val) % 256)) := by decide +kernel
    simp [cell, entry]
  · rw [ram, snapshot_get]
    have entry : ∀ p : Fin 4, ∀ j : Fin 8, tableByte (BitVec.ofNat 64 (0x2000 + 8*p.val + j.val)) =
        some (UInt8.ofNat (((p.val <<< 30 ||| 0xe7) : Nat) >>> (8*j.val) % 256)) := by decide +kernel
    simp [cell, entry]

/-- The other low RAM cells agree exactly with virtual reads, including faults. -/
theorem snapshot_low {space backing} (a : BitVec 64) (low : a.toNat < 2^32)
    (outside : a.toNat < 0x1000 ∨ 0x3000 ≤ a.toNat) :
    (snapshot space backing)[a]? = space.readByte? backing .read a.toNat := by
  rw [snapshot_get]
  have first : ¬ (0x1000 ≤ a.toNat ∧ a.toNat < 0x1008) := by omega
  have second : ¬ (0x2000 ≤ a.toNat ∧ a.toNat < 0x2020) := by omega
  simp [cell, tableByte, low, first, second]

end ProvableZdr.Gate.Proof.CallSetup
