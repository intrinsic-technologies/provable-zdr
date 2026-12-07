import ProvableZdr.Spec.Llama2c.Basic

namespace ProvableZdr.Llama2c.ChatLoop
open Spec.Llama2c

def systemGuide := "Enter system prompt (optional): ".toUTF8.toList
def userGuide := "User: ".toUTF8.toList
def assistantGuide := "Assistant: ".toUTF8.toList

/-- The arguments are the post-increment user index and the sampled token. A suppressed
or partially printed piece may be represented by any printed prefix of that piece. -/
def outputCharge (pos : Nat) (fresh : Bool) (numPrompt userIdx next pieceBytes : Nat) : Nat :=
  (if fresh then (if pos = 0 then systemGuide.length else 0) + userGuide.length + assistantGuide.length else 0) +
    (if numPrompt ≤ userIdx ∧ next ≠ 2 then pieceBytes else 0) + (if next = 2 then 1 else 0)

/-- Bytes reserved for completed positions, with the last newline kept separate. -/
def prefixLimit : Nat → Nat
  | 0 => 0
  | n+1 => 50 + maxPiece*n

theorem position {pos num idx next piece : Nat} {fresh : Bool}
    (pieceBound : piece ≤ maxPiece) (prompt : fresh = true → idx < num) :
    outputCharge pos fresh num idx next piece ≤ (if pos = 0 then 50 else maxPiece) := by
  change piece ≤ 27 at pieceBound
  have sizes : systemGuide.length = 32 ∧ userGuide.length = 6 ∧ assistantGuide.length = 11 := by decide +kernel
  unfold outputCharge
  simp only [sizes.1,sizes.2.1,sizes.2.2,maxPiece]
  cases fresh with
  | false => simp only [Bool.false_eq_true,↓reduceIte]; (repeat' split) <;> omega
  | true =>
    have forced := prompt rfl
    simp only [↓reduceIte]; (repeat' split) <;> omega

/-- Charge newly produced bytes whether stdio has delivered them or kept them pending. -/
theorem advance {spent pos num idx next piece produced : Nat} {fresh : Bool} (before : spent ≤ prefixLimit pos)
    (pieceBound : piece ≤ maxPiece) (prompt : fresh = true → idx < num)
    (actual : produced ≤ outputCharge pos fresh num idx next piece) :
    spent+produced ≤ prefixLimit (pos+1) := by
  have h := position (pos := pos) (next := next) pieceBound prompt
  cases pos with
  | zero =>
    change spent ≤ 0 at before
    change _ ≤ 50 at h ⊢
    omega
  | succ pos =>
    change spent ≤ 50+27*pos at before
    change _ ≤ 27 at h
    change _ ≤ 50+27*(pos+1); omega

/-- A partial flush moves bytes from buffered output to the device. It may flush many
positions at once; their bytes were charged as each position produced them. -/
theorem flush {delivered pending sent cap : Nat} (account : delivered+pending ≤ cap) (part : sent ≤ pending) :
    delivered+sent+(pending-sent) = delivered+pending ∧ delivered+sent ≤ cap := by omega

/-- When spent counts delivered and pending bytes together, the final newline fits the
release limit. The flush lemma bounds delivered bytes at every partial write. -/
theorem total {pos spent trailing : Nat} (steps : pos ≤ nSteps) (before : spent ≤ prefixLimit pos)
    (last : trailing ≤ 1) : spent+trailing ≤ outMax := by
  change pos ≤ 512 at steps
  change _ ≤ 13848
  cases pos with
  | zero => change spent ≤ 0 at before; omega
  | succ pos => change spent ≤ 50+27*pos at before; omega

end ProvableZdr.Llama2c.ChatLoop
