import ProvableZdr.Llama2c.Calls.Room.Prefix

namespace ProvableZdr.Llama2c.Calls.Room

open LinuxUser Mallocng Budget Spec.Llama2c

abbrev pieceTail := pieceAllowance 32000 + afterAllowance

/-- Instantiate the ordinary prefix for the first FILE from the frozen launch. -/
theorem start {s tid launch input body sys user tty ckpt tok}
    (h : L2LaunchFor elfBytes s tid launch input body sys user tty ckpt tok) :
    DataRoom s.external (emptyHeap (spaceDataPages (LinuxUserProofs.Memory.space s.external)))
      (cost beforePieces + pieceTail) := allowance_split ▸ launchCalleeRoom h

/-- The two arrays and tokenizer FILE have returned. The loop still owns its
entire amortized allowance, and the caller has retained the whole chat suffix. -/
theorem pieceEntry {m m' : KernelData} {H P plan}
    (prior : Prefix H plan P []) (entry : DataRoom m H (cost plan + pieceTail))
    (process : m'.currentProcess? = m.currentProcess?) (base : P.dataBase = H.dataBase) :
    DataRoom m' P pieceTail := by
  simpa only [cost, List.map_nil, List.sum_nil, Nat.zero_add] using prior.remaining entry process base

def pieceBytes (i : Nat) := (Tokenizer.piece i).length + 1

/-- Only the next frozen record can extend this history. A null return ends it. -/
inductive PiecePrefix (P : HeapState) : HeapState → Nat → Prop where
  | start : PiecePrefix P P 0
  | returned {I J i r} (prior : PiecePrefix P I i) (valid : i < 32000) (ok : r ≠ 0)
      (charge : CallCharge (some (pieceBytes i)) r I J) : PiecePrefix P J (i + 1)

theorem PiecePrefix.successes {P I i} (h : PiecePrefix P I i) : Pieces P I i := by
  induction h with
  | start => exact .nil _
  | returned _ valid ok charge ih => exact ih.token valid ok charge

private theorem pieceSmall {i : Nat} (valid : i < 32000) : pieceBytes i ≤ 28 := by
  have h := (Tokenizer.pieceSize i valid).2.1
  change _ ≤ 27 at h
  unfold pieceBytes
  omega

/-- Admission counts exactly i successful allocations. The pending attempt can fail. -/
theorem pieceRoom {m m' : KernelData} {P I i}
    (entry : DataRoom m P pieceTail) (prior : PiecePrefix P I i) (valid : i < 32000)
    (process : m'.currentProcess? = m.currentProcess?) (base : I.dataBase = P.dataBase) :
    DataRoom m' I (need (pieceBytes i)) := by
  have pages := prior.successes.next valid (pieceSmall valid)
  apply prefixRoom entry process base
  unfold pieceTail
  omega

/-- After k attempts, reserve everything following the loop and the as-yet
unspent part of the loop's allowance. This also applies to a final null attempt. -/
theorem pieceResidual {m m' : KernelData} {P J k}
    (entry : DataRoom m P pieceTail) (block : PieceBlock P J k) (count : k ≤ 32000)
    (process : m'.currentProcess? = m.currentProcess?) (base : J.dataBase = P.dataBase) :
    DataRoom m' J (pieceAllowance 32000 - pieceAllowance k + afterAllowance) := by
  have pages := block.pages (N := k) (Nat.le_refl k)
  have mono : pieceAllowance k ≤ pieceAllowance 32000 := by
    unfold pieceAllowance
    split <;> rename_i eq
    · exact Nat.zero_le _
    · change _ ≤ (24 * (31999 + 28)) / 15 + 24
      omega
  apply residualRoom (cap := pieceAllowance k) _ process base pages
  rwa [show pieceAllowance k + (pieceAllowance 32000 - pieceAllowance k + afterAllowance) =
    pieceTail by unfold pieceTail; omega]

/-- Use the result of this very malloc. A nonzero result extends the loop;
either result closes an attempted prefix and yields its residual room. -/
theorem pieceAfterPost {m : KernelData} {P i} {c : HeapCall} {o J depth}
    (entry : DataRoom m P pieceTail) (prior : PiecePrefix P c.H i) (valid : i < 32000)
    (process : c.call.mem.currentProcess? = m.currentProcess?) (base : c.H.dataBase = P.dataBase)
    (post : HeapPost c o J depth (some (pieceBytes i))) :
    (word o.values 0 ≠ 0 → PiecePrefix P J (i + 1)) ∧ PieceBlock P J (i + 1) ∧
      DataRoom o.store J (pieceAllowance 32000 - pieceAllowance (i + 1) + afterAllowance) := by
  have more := fun (ok : word o.values 0 ≠ 0) => prior.returned valid ok post.charge
  have done_ : PieceBlock P J (i + 1) := by
    by_cases zero : word o.values 0 = 0
    · exact .failed prior.successes (pieceSmall valid) (zero ▸ post.charge)
    · exact .successes (more zero).successes
  exact ⟨more, done_, pieceResidual entry done_ (by omega)
    (post.frame.kernel.currentProcess.trans process) (post.dataBase.trans base)⟩

/-- At fclose all pieces have succeeded. Instantiate the suffix with any admitted
number of encodes, retaining the unused allowance even at the end of teardown. -/
theorem afterEntry {m m' : KernelData} {P J k}
    (entry : DataRoom m P pieceTail) (pieces : PiecePrefix P J 32000) (turns : k ≤ nSteps)
    (process : m'.currentProcess? = m.currentProcess?) (base : J.dataBase = P.dataBase) :
    DataRoom m' J (cost (afterPieces k) + (afterAllowance - cost (afterPieces k))) := by
  have residual := pieceResidual entry (.successes pieces.successes) (Nat.le_refl _) process base
  have fits := afterFits turns
  rw [show cost (afterPieces k) + (afterAllowance - cost (afterPieces k)) = afterAllowance by omega]
  simpa only [Nat.sub_self, Nat.zero_add] using residual

/-- Online chat can use the maximum encode count for every admission. If it
returns earlier, jump directly to the free-only teardown with the current residual. -/
theorem teardownEntry {m : KernelData} {H remaining}
    (room : DataRoom m H remaining) : DataRoom m H (cost (teardownTargets.map Site.free) + remaining) := by
  rwa [freeCost, Nat.zero_add]

end ProvableZdr.Llama2c.Calls.Room
