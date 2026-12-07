import ProvableZdr.Llama2c.ChatLoop.Output.Route
import ProvableZdr.Llama2c.ChatLoop.Budget
import ProvableZdr.Llama2c.Musl.Stdio.WriterHeadroom
import ProvableZdr.Llama2c.Musl.Stdio.VfprintfTempFormat

namespace ProvableZdr.Llama2c.ChatLoop.Output
open LinuxUser LinuxUserProofs Musl.Stdio
open Compute.Greedy (Site)

/-- Preserve the exact amount of remaining headroom across code that
    preserves every reservation. The entry invariant supplies the cap. -/
theorem costOfRoom {s m n} (cap : outputUsed s m ≤ Spec.Llama2c.outMax)
    (keep : ∀ k, OutputRoom s m k → OutputRoom s n k) : outputUsed s n ≤ outputUsed s m := by
  let left := Spec.Llama2c.outMax - outputUsed s m
  have room : OutputRoom s m left := by change outputUsed s m + left ≤ _; dsimp [left]; omega
  have after_ : outputUsed s n + left ≤ Spec.Llama2c.outMax := keep left room
  dsimp [left] at after_; omega

/-- The public stdout formatter's byte result includes its still-buffered
    bytes. Length therefore charges a successful call even across a flush. -/
theorem formattedCost {s t args c o}
    (result : Musl.Fmt.FileFormatResult (fileSink s) t args stdout c o)
    (baseline : ((s.initial.external.tty? s.pty).map (·.output.length)).getD 0 ≤
      (((o.store.tty? s.pty).map (·.output)).getD []).length)
    (other : Musl.Stdio.pending o.store stderr ≤ Musl.Stdio.pending c.mem stderr) :
    outputUsed s o.store ≤ outputUsed s c.mem + (Musl.Fmt.renderTemplate t args).length := by
  have contents := congrArg List.length result.2.1
  change (streamContents s stdout o.store).length =
    (streamContents s stdout c.mem ++ Musl.Fmt.renderTemplate t args).length at contents
  simp only [streamContents,List.length_append,WriteRequest.chunk,List.length_ofFn] at contents
  unfold outputUsed written
  dsimp only
  omega

/-- The three output branches of the machine pay zero, one newline, or the
    filtered piece length. The successful greedy scan makes the 32-bit EOS
    comparison equivalent to testing the full selected token. -/
def actionBytes (piece : Nat) : Action → Nat
  | .next => 0
  | .newline => 1
  | .piece => piece

def guideBytes (pos : Nat) (fresh : Bool) : Nat :=
  if fresh then (if pos = 0 then systemGuide.length else 0) + userGuide.length + assistantGuide.length else 0

theorem routeCharge (site : Site) (v : Regs) (pos piece : Nat) (fresh : Bool)
    (valid : (site.index v).toNat < 32000) :
    guideBytes pos fresh + actionBytes piece (action (pending v) (eos site v)) =
      outputCharge pos fresh (Assistant.length v).toNat (Assistant.index v).toNat (site.index v).toNat piece := by
  have eq : eos site v = decide ((site.index v).toNat = 2) := by
    unfold eos
    rw [Bool.eq_iff_iff,beq_iff_eq,decide_eq_true_eq,← BitVec.toNat_inj]
    rw [BitVec.toNat_setWidth,Nat.mod_eq_of_lt (by omega : (site.index v).toNat < 2^32)]
    rfl
  unfold outputCharge pending
  rw [eq]
  by_cases more : (Assistant.index v).toNat < (Assistant.length v).toNat <;>
    by_cases stop : (site.index v).toNat = 2 <;>
    simp [guideBytes,actionBytes,action,more,stop,Nat.not_le.mpr,Nat.le_of_not_gt] <;> omega

/-- Transfer a completed position's public stdio costs to the next loop
    invariant, with the real sampled token and post-increment counters. -/
theorem positionCost {s before m n site v pos piece fresh}
    (valid : (site.index v).toNat < 32000) (start : outputUsed s before ≤ prefixLimit pos)
    (guide : outputUsed s m ≤ outputUsed s before + guideBytes pos fresh)
    (body : outputUsed s n ≤ outputUsed s m + actionBytes piece (action (pending v) (eos site v)))
    (small : piece ≤ Spec.Llama2c.maxPiece)
    (forced : fresh = true → (Assistant.index v).toNat < (Assistant.length v).toNat) :
    outputUsed s n ≤ prefixLimit (pos+1) := by
  have charge := routeCharge site v pos piece fresh valid
  have bound := advance (next := (site.index v).toNat) start small forced
    (Nat.le_refl (outputCharge pos fresh (Assistant.length v).toNat (Assistant.index v).toNat (site.index v).toNat piece))
  omega

/-- Reserve the complete position, including an EOS newline, before any
    guide or piece is emitted. The final putchar has its own reserved byte. -/
theorem positionRoom {s m site v pos piece fresh} (valid : (site.index v).toNat < 32000)
    (before : outputUsed s m ≤ prefixLimit pos) (steps : pos < Spec.Llama2c.nSteps)
    (small : piece ≤ Spec.Llama2c.maxPiece)
    (forced : fresh = true → (Assistant.index v).toNat < (Assistant.length v).toNat) :
    OutputRoom s m (guideBytes pos fresh + actionBytes piece (action (pending v) (eos site v)) + 1) := by
  rw [routeCharge site v pos piece fresh valid]
  have bound := advance before small forced (Nat.le_refl (outputCharge pos fresh
    (Assistant.length v).toNat (Assistant.index v).toNat (site.index v).toNat piece))
  have last := total (Nat.succ_le_of_lt steps) bound (Nat.le_refl 1)
  change outputUsed s m + _ ≤ _
  omega

end ProvableZdr.Llama2c.ChatLoop.Output
