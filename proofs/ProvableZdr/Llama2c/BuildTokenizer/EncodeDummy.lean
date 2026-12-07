import ProvableZdr.Llama2c.BuildTokenizer.BuildIndex

namespace ProvableZdr.Llama2c.BuildTokenizer.Encode
open Spec.Llama2c Calls.Tokenizer
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

private theorem cursorAdd (a b pos : Nat) :
    cursor tokBytes (a+b) pos=cursor tokBytes b (cursor tokBytes a pos) := by
  induction a generalizing pos with
  | zero => simp [cursor]
  | succ a ih => rw [Nat.succ_add]; exact ih (following tokBytes pos)

/-- File offsets after successive groups of 1000 vocabulary records. -/
private def starts : Array Nat := #[4, 11919, 23930, 36421, 49051, 61965, 75052, 88333, 101750, 115176, 128750, 142362, 156062, 169877, 183769, 197622, 211695, 225780, 239952, 254147, 268376, 282759, 297074, 311338, 325826, 340353, 354995, 369474, 384026, 398588]

private theorem thousand : ∀ i : Fin 29, cursor tokBytes 1000 starts[i.val]! = starts[i.val+1]! := by
  decide +kernel

private theorem startAt (i : Nat) (hi : i≤29) : cursor tokBytes (1000*i) 4=starts[i]! := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Nat.mul_succ,cursorAdd,ih (by omega)]
    exact thousand ⟨i,by omega⟩

/-- The literal dummy-prefix search has an occupied vocabulary record.
    Its offset and both the length and payload come from the embedded file. -/
theorem dummyPiece : piece 29871=[32] := by
  have last : cursor tokBytes 871 398588=411186 := by decide +kernel
  have start := startAt 29 (by decide)
  change cursor tokBytes 29000 4=398588 at start
  unfold piece
  rw [show 29871=29000+871 by decide,cursorAdd,start,last]
  decide +kernel

end ProvableZdr.Llama2c.BuildTokenizer.Encode
