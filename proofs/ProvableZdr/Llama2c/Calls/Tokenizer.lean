import ProvableZdr.Spec.Llama2c.Basic

namespace ProvableZdr.Llama2c.Calls.Tokenizer
open Spec.Llama2c
open Prelude.Bytes

/-- Each record is the 4-byte score, the 4-byte length, and that many piece bytes. -/
def sizeAt (data : Chunked) (pos : Nat) := data.readLE (pos+4) 4
def pieceAt (data : Chunked) (pos : Nat) := data.toListFrom (pos+8) (sizeAt data pos)
def following (data : Chunked) (pos : Nat) := pos+8+sizeAt data pos
def bos : List UInt8 := [10,60,115,62,10]

structure Valid (data : Chunked) (id pos : Nat) : Prop where
  nonempty : 0 < sizeAt data pos
  bound : sizeAt data pos ≤ maxPiece
  fits : following data pos ≤ data.size
  nulFree : (pieceAt data pos).contains 0 = false
  bosPrefix : bos.isPrefixOf (pieceAt data pos) = true → id = 1

def checks (data : Chunked) (id pos : Nat) : Bool :=
  0 < sizeAt data pos && sizeAt data pos ≤ maxPiece && following data pos ≤ data.size &&
    !(pieceAt data pos).contains 0 && (id == 1 || !bos.isPrefixOf (pieceAt data pos))

theorem checked {data id pos} (h : checks data id pos = true) : Valid data id pos := by
  simp only [checks,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true',Bool.or_eq_true,beq_iff_eq] at h
  refine ⟨h.1.1.1.1,h.1.1.1.2,h.1.1.2,h.1.2,?_⟩
  intro hp
  rcases h.2 with eq|no
  · exact eq
  · simp [hp] at no

inductive Entries (data : Chunked) : Nat → Nat → Nat → Nat → Prop where
  | nil (id pos : Nat) : Entries data id pos 0 pos
  | cons {id pos n stop} : Valid data id pos → Entries data (id+1) (following data pos) n stop →
      Entries data id pos (n+1) stop

/-- A scan returns the first unread byte, allowing several independently checked ranges to compose. -/
def scan (data : Chunked) : Nat → Nat → Nat → Option Nat
  | 0, _, pos => some pos
  | n+1, id, pos => if checks data id pos then scan data n (id+1) (following data pos) else none

theorem scanned {data n id pos stop} (h : scan data n id pos = some stop) : Entries data id pos n stop := by
  induction n generalizing id pos with
  | zero =>
    change some pos = some stop at h
    cases h; exact .nil _ _
  | succ n ih =>
    simp only [scan] at h
    split at h
    next ok => exact .cons (checked ok) (ih h)
    next => contradiction

theorem Entries.append {data id pos n mid k stop} (h : Entries data id pos n mid)
    (j : Entries data (id+n) mid k stop) : Entries data id pos (n+k) stop := by
  induction h with
  | nil => simpa using j
  | @cons i p n z valid rest ih =>
    rw [Nat.succ_add]
    exact .cons valid (ih (by simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using j))

/-- Every index of a checked prefix names a complete nonempty record in the original file. -/
theorem Entries.record {data id pos n stop} (h : Entries data id pos n stop) {i : Nat} (inside : i < n) :
    ∃ p, pos ≤ p ∧ Valid data (id+i) p ∧ following data p ≤ stop := by
  have endBound {id pos n stop} (hs : Entries data id pos n stop) : pos ≤ stop := by
    induction hs with
    | nil => exact Nat.le_refl _
    | cons _ _ ih => unfold following at ih; omega
  induction h generalizing i with
  | nil => omega
  | @cons id pos n stop valid rest ih =>
    cases i with
    | zero => exact ⟨pos,Nat.le_refl _,by simpa using valid,endBound rest⟩
    | succ i =>
      obtain ⟨p,lo,cell,hi⟩ := ih (by omega : i < n)
      refine ⟨p,?_,?_,hi⟩
      · unfold following at lo; omega
      · simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using cell

end ProvableZdr.Llama2c.Calls.Tokenizer
