import ProvableZdr.Llama2c.Calls.Tokenizer.Frozen

namespace ProvableZdr.Llama2c.Calls.Tokenizer
open Spec.Llama2c
open Prelude.Bytes

/-- File cursor after the first n records beginning at pos. -/
def cursor (data : Chunked) : Nat → Nat → Nat
  | 0, pos => pos
  | n+1, pos => cursor data n (following data pos)

theorem Entries.atCursor {data id pos n last} (entries : Entries data id pos n last) {i : Nat}
    (inside : i < n) : Valid data (id+i) (cursor data i pos) := by
  induction entries generalizing i with
  | nil => omega
  | @cons id pos n stop valid rest ih =>
    cases i with
    | zero => simpa only [Nat.add_zero,cursor] using valid
    | succ i => simpa [cursor,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ih (by omega : i < n)

def piece (id : Nat) := pieceAt tokBytes (cursor tokBytes id 4)

private theorem listSize (data : Chunked) (p n : Nat) : (data.toListFrom p n).length = n := by
  simp [Chunked.toListFrom]

theorem pieceSize (id : Nat) (h : id < 32000) :
    0 < (piece id).length ∧ (piece id).length ≤ maxPiece ∧ (piece id).contains 0 = false := by
  have valid := Frozen.entries.atCursor h
  exact ⟨by simpa [piece,pieceAt,sizeAt,listSize] using valid.nonempty,
    by simpa [piece,pieceAt,listSize] using valid.bound,valid.nulFree⟩

/-- The BOS string is unique as a prefix. The tokenizer cannot replace BOS and the
following token with one token in the BPE merge pass. -/
theorem noMergeBos {id after : Nat} (i : id < 32000) (j : after < 32000) :
    piece id ≠ piece 1 ++ piece after := by
  have first : piece 1 = bos := by
    change pieceAt tokBytes (following tokBytes 4) = bos
    rw [Frozen.bosRecord.1]; exact Frozen.bosRecord.2
  intro merged
  have prefixOf : bos.isPrefixOf (piece id) = true := by rw [merged,first]; simp
  have valid := Frozen.entries.atCursor i
  have isBos : id = 1 := by simpa using valid.bosPrefix prefixOf
  subst id
  have h := congrArg List.length merged
  have nonempty := (pieceSize after j).1
  simp only [List.length_append] at h
  omega

end ProvableZdr.Llama2c.Calls.Tokenizer
