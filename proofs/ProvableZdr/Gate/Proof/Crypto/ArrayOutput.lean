import Hkdf.Spec.Program
import P256.Gate
import ProvableZdr.Gate.Proof.Crypto.Word

namespace ProvableZdr.Gate.Proof.Crypto
open X86 Prelude

private theorem cells_of_mapM {f : Nat → Except Machine.Fault UInt8} {xs : List Nat}
    {ys : List UInt8} (read : xs.mapM f = .ok ys) :
    ys.length = xs.length ∧ ∀ i : Nat, (xs[i]?.bind (fun a => (f a).toOption)) = ys[i]? := by
  induction xs generalizing ys with
  | nil =>
    change Except.ok [] = Except.ok ys at read
    cases read
    exact ⟨rfl, by simp⟩
  | cons x xs ih =>
    rw [List.mapM_cons] at read
    cases cell : f x with
    | error e => simp [cell, bind, Except.bind] at read
    | ok y =>
      cases rest : xs.mapM f with
      | error e => simp [cell, rest, bind, Except.bind] at read
      | ok tail =>
        obtain rfl : y :: tail = ys := by simpa [cell, rest, bind, Except.bind, pure, Except.pure] using read
        obtain ⟨sz, cells⟩ := ih rest
        refine ⟨by simp [sz], ?_⟩
        intro i
        cases i with
        | zero => simp [cell, Except.toOption]
        | succ j => simpa using cells j

private def byte (ram : Machine.Ram) (base i : Nat) : Except Machine.Fault UInt8 :=
  let a := BitVec.ofNat 64 (base+i)
  match ram[a]? with
  | some b => .ok b
  | none => .error (.unmappedMemory a)

private theorem bytes_of_mapRead {base n ram ys}
    (read : (List.range n).mapM (byte ram base) = .ok ys) :
    (⟨base,n⟩ : MemoryRegion).HasBytes ram ⟨ys.toArray⟩ := by
  obtain ⟨len,cells⟩ := cells_of_mapM read
  have length : ys.length = n := by simpa using len
  refine ⟨by simpa [MemoryRegion.HasLength, ByteArray.size] using length, ?_⟩
  intro i
  have valid : i.val < ys.length := by simpa [ByteArray.size] using i.isLt
  have elem := cells i.val
  have hit : (List.range n)[i.val]? = some i.val := by
    rw [List.getElem?_eq_getElem (by simpa using (length ▸ valid : i.val < n))]
    simp
  rw [hit, List.getElem?_eq_getElem valid] at elem
  change (byte ram base i.val).toOption = some ys[i.val] at elem
  change ram[BitVec.ofNat 64 (base+i.val)]? = some ys[i.val]
  cases h : ram[BitVec.ofNat 64 (base+i.val)]? <;> simpa [byte, h, Except.toOption] using elem

/-- HKDF returns exactly the bytes of its output region, addressed from the entry state. -/
theorem hkdfOutput {out : MemoryRegion} {ram : Machine.Ram} {bs : ByteArray}
    (read : Hkdf.Spec.Program.readOutput out ram = .ok bs) : out.HasBytes ram bs := by
  unfold Hkdf.Spec.Program.readOutput at read
  rw [Array.mapM_eq_mapM_toList, Array.toList_range] at read
  cases h : (List.range out.size).mapM (byte ram out.start) with
  | error e =>
    change (ByteArray.mk <$> (List.toArray <$> (List.range out.size).mapM (byte ram out.start))) = .ok bs at read
    simp [h, Functor.map, Except.map] at read
  | ok ys =>
    change (ByteArray.mk <$> (List.toArray <$> (List.range out.size).mapM (byte ram out.start))) = .ok bs at read
    obtain rfl : (⟨ys.toArray⟩ : ByteArray) = bs := by simpa [h, Functor.map, Except.map] using read
    exact bytes_of_mapRead h

private def readWord (r : Machine.Ram) (a : Nat) (offsets : List Nat) : Except Machine.Fault Nat :=
  offsets.foldrM (fun i acc => do return acc*256 + (← byte r a i).toNat) 0

private theorem headerBytes {ram a n} (is : List Nat) (h : readWord ram a is = .ok n) :
    ∃ xs, is.mapM (byte ram a) = .ok xs ∧ xs.foldr (fun b acc => acc*256+b.toNat) 0 = n := by
  induction is generalizing n with
  | nil =>
    change Except.ok 0 = Except.ok n at h
    cases h
    exact ⟨[], rfl, rfl⟩
  | cons i is ih =>
    unfold readWord at h
    rw [List.foldrM_cons] at h
    change (do let k ← readWord ram a is; let b ← byte ram a i; return k*256+b.toNat) = .ok n at h
    cases tail : readWord ram a is with
    | error e => simp [tail, bind, Except.bind] at h
    | ok k =>
      cases cell : byte ram a i with
      | error e => simp [tail, cell, bind, Except.bind] at h
      | ok b =>
        obtain ⟨xs, rest, value⟩ := ih tail
        refine ⟨b :: xs, by simp [List.mapM_cons, cell, rest, bind, Except.bind, pure, Except.pure], ?_⟩
        simpa [tail, cell, value, bind, Except.bind, pure, Except.pure] using h

/-- The successful P-256 length decoder recovers every byte of the original little-endian header. -/
theorem p256Header {fn s t n} (read : P256.Gate.readLength fn s t = .ok n) :
    (⟨(s.regValue fn.outputPointer).toNat, 8⟩ : MemoryRegion).HasBytes t.external
      (littleBytes 8 n) := by
  let base := (s.regValue fn.outputPointer).toNat
  obtain ⟨xs, raw, val⟩ := headerBytes (ram := t.external) (a := base) (List.range 8) read
  have len : xs.length = 8 := by simpa using (cells_of_mapM raw).1
  rw [← val, littleBytes_of_fold xs len]
  exact bytes_of_mapRead raw

/-- The P-256 payload follows the eight-byte result header at the original output pointer. -/
theorem p256Output {fn s t bs} (read : P256.Spec.Program.Routines.readOutput fn s t = .ok bs) :
    (⟨(s.regValue fn.outputPointer).toNat+8,bs.size⟩ : MemoryRegion).HasBytes t.external bs := by
  let base := (s.regValue fn.outputPointer).toNat
  have hl := P256.Gate.readLength_of_readOutput read
  change (do
    let n ← P256.Gate.readLength fn s t
    let xs ← (List.range n).mapM (byte t.external (base+8))
    pure (ByteArray.mk xs.toArray)) = .ok bs at read
  rw [hl] at read
  cases h : (List.range bs.size).mapM (byte t.external (base+8)) with
  | error e => simp [h, bind, Except.bind] at read
  | ok xs =>
    have eq : (⟨xs.toArray⟩ : ByteArray) = bs := by simpa [h, bind, Except.bind, pure, Except.pure] using read
    simpa only [eq] using bytes_of_mapRead h

end ProvableZdr.Gate.Proof.Crypto
