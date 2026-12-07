import ProvableZdr.Llama2c.Calls.Tokenizer.Pieces
import ProvableZdr.Llama2c.Musl.Stdio.Formats

namespace ProvableZdr.Llama2c.ChatLoop.Decode
open Spec.Llama2c Calls.Tokenizer Musl.Stdio.Formats Prelude.Bytes

/-- Decode skips one leading ASCII space after the BOS token. -/
def strip : List UInt8 → List UInt8
  | 32 :: xs => xs
  | xs => xs

private def nibble (b : UInt8) : Fin 16 :=
  Fin.ofNat 16 (if b.toNat≤57 then b.toNat-48 else b.toNat-55)

private def candidate : List UInt8 → Option ScanPiece
  | [] => some (.short 0)
  | a::xs =>
    if ha : a≠60 then some (.mismatch 0 a xs ha) else
    match xs with
    | [] => some (.short 1)
    | b::ys =>
      if hb : b≠48 then some (.mismatch 1 b ys hb) else
      match ys with
      | [] => some (.short 2)
      | c::zs =>
        if hc : c≠120 then some (.mismatch 2 c zs hc) else
        match zs with
        | [x,y,62] => some (.encoded (nibble x) (nibble y))
        | _ => none

def classify (bs : List UInt8) : Option ScanPiece :=
  (candidate bs).filter (fun c => c.bytes==bs)

theorem classified {bs c} (h : classify bs=some c) : c.bytes=bs := by
  unfold classify at h
  obtain ⟨_,test⟩ := Option.filter_eq_some_iff.mp h
  exact beq_iff_eq.mp test

def scan (data : Chunked) : Nat → Nat → Option Nat
  | 0, pos => some pos
  | n+1,pos =>
    let bytes := pieceAt data pos
    if (classify bytes).isSome && (classify (strip bytes)).isSome then scan data n (following data pos) else none

structure Verified (data : Chunked) (start count stop : Nat) : Prop where
  finish : cursor data count start=stop
  classes : ∀ i<count, ∀ bos : Bool, ∃ c : ScanPiece,
    c.bytes=(if bos then strip (pieceAt data (cursor data i start)) else pieceAt data (cursor data i start))

theorem verified {data n start stop} (h : scan data n start=some stop) : Verified data start n stop := by
  induction n generalizing start with
  | zero =>
    change some start=some stop at h
    exact ⟨Option.some.inj h,by intro i hi; omega⟩
  | succ n ih =>
    simp only [scan] at h
    split at h
    next ok =>
      have tail := ih h
      refine ⟨tail.finish,?_⟩
      intro i hi bos
      cases i with
      | zero =>
        simp only [Bool.and_eq_true] at ok
        obtain ⟨raw,trim⟩ := ok
        cases bos
        · obtain ⟨c,hc⟩ := Option.isSome_iff_exists.mp raw; exact ⟨c,classified hc⟩
        · obtain ⟨c,hc⟩ := Option.isSome_iff_exists.mp trim; exact ⟨c,classified hc⟩
      | succ i => exact tail.classes i (by omega) bos
    next => contradiction

private theorem cursorAdd (data : Chunked) (a b start : Nat) : cursor data (a+b) start=cursor data b (cursor data a start) := by
  induction a generalizing start with
  | zero => simp [cursor]
  | succ a ih => rw [Nat.succ_add]; exact ih _

theorem Verified.append {data start a mid b stop} (x : Verified data start a mid) (y : Verified data mid b stop) :
    Verified data start (a+b) stop := by
  refine ⟨by rw [cursorAdd,x.finish,y.finish],?_⟩
  intro i hi bos
  by_cases first : i<a
  · exact x.classes i first bos
  · have split : i=a+(i-a) := by omega
    have off : cursor data i start=cursor data (i-a) mid := calc
      cursor data i start=cursor data (a+(i-a)) start := congrArg (fun j => cursor data j start) split
      _ = cursor data (i-a) mid := by rw [cursorAdd,x.finish]
    rw [off]; exact y.classes (i-a) (by omega) bos

end ProvableZdr.Llama2c.ChatLoop.Decode
