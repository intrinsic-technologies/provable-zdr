import ProvableZdr.Llama2c.Deploy.Executable

/-!
# The ELF reader depends on its source only through sizes and reads

`Loader.readExecutableFile` decodes an executable from the pages of a file, through a byte source
of its own, while `Llama2c.Deploy.program` is decoded from the chunked literal `Gate.engineElf`.
`read_congr` identifies two decodings whose sources have the same size and the same reads, and
`readLE_bytewise` reduces the chunked literal's reads to its bytes.
-/

namespace ProvableZdr.Gate.Proof.Sub.ExecIsolation
open LinuxUser LinuxUser.Loader Elf Prelude.Bytes

/-- A byte source that is nothing but its two methods. -/
structure Probe where
  size : Nat
  readLE : Nat → Nat → Nat

instance : ByteSource Probe := ⟨Probe.size, Probe.readLE⟩

/-- A source seen through its two methods only. -/
def probe {α : Type} [ByteSource α] (file : α) : Probe :=
  ⟨ByteSource.size file, ByteSource.readLE file⟩

theorem header_probe {α : Type} [ByteSource α] (file : α) :
    fileHeader (probe file) = fileHeader file := rfl

theorem headerAt_probe {α : Type} [ByteSource α] (file : α) (o : Nat) :
    programHeaderAt (probe file) o = programHeaderAt file o := rfl

theorem headersFrom_probe {α : Type} [ByteSource α] (file : α) :
    ∀ n o, programHeadersFrom (probe file) n o = programHeadersFrom file n o
  | 0, _ => rfl
  | n + 1, o => by
    simp only [programHeadersFrom, headerAt_probe, headersFrom_probe file n]

theorem segments_probe {α : Type} [ByteSource α] (file : α) :
    segments (probe file) = segments file := by
  simp only [segments, header_probe, programHeadersOf, headersFrom_probe]

theorem read_probe {α : Type} [ByteSource α] (file : α) :
    readExecutable (probe file) = readExecutable file := by
  unfold readExecutable
  rw [segments_probe]
  rfl

/-- Two sources with the same size and the same reads decode to the same executable. -/
theorem read_congr {α β : Type} [ByteSource α] [ByteSource β] (a : α) (b : β)
    (size : ByteSource.size a = ByteSource.size b)
    (reads : ∀ o w, ByteSource.readLE a o w = ByteSource.readLE b o w) :
    readExecutable a = readExecutable b := by
  rw [← read_probe a, ← read_probe b]
  unfold probe
  rw [size, show ByteSource.readLE a = ByteSource.readLE b from
    funext fun o => funext (reads o)]

/-- The literal starts at its first chunk and stores nothing past its size. -/
def Sealed (d : Chunked) : Prop :=
  d.base = 0 ∧ 0 < d.chunkSize ∧ (d.chunks.size - 1) * d.chunkSize ≤ d.size ∧
    d.chunk (d.chunks.size - 1) < 256 ^ (d.size - (d.chunks.size - 1) * d.chunkSize)

theorem chunk_byte {d : Chunked} (sealed : Sealed d) (o : Nat) :
    (d.getD o).toNat = (d.chunk (o / d.chunkSize) >>> (8 * (o % d.chunkSize))) % 256 := by
  obtain ⟨base, positive, last, bound⟩ := sealed
  by_cases inside : o < d.size
  · simp [Chunked.getD, Chunked.get?, Chunked.chunk, inside, base, List.getD_eq_getElem?_getD]
    cases at_ : d.chunks[o / d.chunkSize]? <;> simp [getElem!_def, at_]
  · have past : d.size ≤ o := Nat.le_of_not_lt inside
    have zero : d.getD o = 0 := by simp [Chunked.getD, Chunked.get?, inside]
    have shifted : d.chunk (o / d.chunkSize) >>> (8 * (o % d.chunkSize)) = 0 := by
      by_cases out : d.chunks.size ≤ o / d.chunkSize
      · have none : d.chunk (o / d.chunkSize) = 0 := by
          simp [Chunked.chunk, List.getD_eq_getElem?_getD, out]
        rw [none, Nat.zero_shiftRight]
      · have low : d.chunks.size - 1 ≤ o / d.chunkSize :=
          (Nat.le_div_iff_mul_le positive).mpr (Nat.le_trans last past)
        have idx : o / d.chunkSize = d.chunks.size - 1 := by omega
        have rem : d.size - (d.chunks.size - 1) * d.chunkSize ≤ o % d.chunkSize := by
          have split := Nat.div_add_mod o d.chunkSize
          rw [idx] at split
          have comm : d.chunkSize * (d.chunks.size - 1) = (d.chunks.size - 1) * d.chunkSize :=
            Nat.mul_comm _ _
          omega
        rw [idx, Nat.shiftRight_eq_div_pow]
        apply Nat.div_eq_of_lt
        calc d.chunk (d.chunks.size - 1)
            < 256 ^ (d.size - (d.chunks.size - 1) * d.chunkSize) := bound
          _ = 2 ^ (8 * (d.size - (d.chunks.size - 1) * d.chunkSize)) := by
            rw [Nat.pow_mul]
          _ ≤ 2 ^ (8 * (o % d.chunkSize)) := Nat.pow_le_pow_right (by decide) (by omega)
    rw [zero, shifted]
    rfl

/-- A read inside one chunk is the bytewise read. -/
theorem slice_bytewise {d : Chunked} (sealed : Sealed d) :
    ∀ (w o : Nat), o % d.chunkSize + w ≤ d.chunkSize →
      (d.chunk (o / d.chunkSize) >>> (8 * (o % d.chunkSize))) % 2 ^ (8 * w) =
        d.readLEBytewise o w
  | 0, o, _ => by simp [Chunked.readLEBytewise, Nat.mod_one]
  | w + 1, o, fits => by
    rw [Chunked.readLEBytewise, chunk_byte sealed o]
    cases w with
    | zero => simp [Chunked.readLEBytewise]
    | succ v =>
      have step := Nat.div_add_mod o d.chunkSize
      obtain ⟨quotient, remainder⟩ := (Nat.div_mod_unique sealed.2.1
        (a := o + 1) (c := o % d.chunkSize + 1) (d := o / d.chunkSize)).mpr
        ⟨by omega, by omega⟩
      rw [← slice_bytewise sealed (v + 1) (o + 1) (by omega), remainder, quotient]
      have e1 : 8 * (o % d.chunkSize + 1) = 8 * (o % d.chunkSize) + 8 := by omega
      have e2 : 2 ^ (8 * (v + 1 + 1)) = 256 * 2 ^ (8 * (v + 1)) := by
        simp [show 8 * (v + 1 + 1) = 8 + 8 * (v + 1) by omega, Nat.pow_add]
      rw [e1, Nat.shiftRight_add, e2, Nat.mod_mul]
      simp [Nat.shiftRight_eq_div_pow]

theorem readLE_bytewise {d : Chunked} (sealed : Sealed d) (o w : Nat) :
    d.readLE o w = d.readLEBytewise o w := by
  unfold Chunked.readLE
  simp only [sealed.1, Nat.zero_add]
  split
  · rename_i fits
    exact slice_bytewise sealed w o fits
  · rfl

/-- A source with the literal's size and bytewise reads decodes as the literal does. -/
theorem read_of_bytes {α : Type} [ByteSource α] (file : α) {d : Chunked} (sealed : Sealed d)
    (size : ByteSource.size file = d.size)
    (reads : ∀ o w, ByteSource.readLE file o w = d.readLEBytewise o w) :
    readExecutable file = readExecutable d :=
  read_congr file d size fun o w => (reads o w).trans (readLE_bytewise sealed o w).symm

theorem engine_sealed : Sealed Spec.Gate.engineElf := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

end ProvableZdr.Gate.Proof.Sub.ExecIsolation
