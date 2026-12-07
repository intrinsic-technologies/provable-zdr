import ProvableZdr.Mallocng.Budget.History
import ProvableZdr.Llama2c.Calls.DataBudget.R7
import ProvableZdr.Llama2c.Launch.Foreign.Segments

namespace ProvableZdr.Mallocng.Budget

open LinuxUser
open ProvableZdr.Llama2c.Calls.DataBudget
open Spec.Llama2c

/-- Use the checked tokenizer input length at the call, including the NUL byte. -/
theorem Pieces.token {H I J k r i} (prior : Pieces H I k) (valid : i < 32000) (ok : r ≠ 0)
    (charge : CallCharge (some ((ProvableZdr.Llama2c.Calls.Tokenizer.piece i).length + 1)) r I J) :
    Pieces H J (k + 1) := by
  have width := (ProvableZdr.Llama2c.Calls.Tokenizer.pieceSize i valid).2.1
  change _ ≤ 27 at width
  exact .step prior (by omega) ok charge

/-- Entry allowance in whole pages for all three release call families. -/
def releaseAllowance : Nat := (fixed.map need).sum + pieceAllowance 32000 + 24 * nSteps

theorem releaseAllowance_le : releaseAllowance ≤ r7Ceiling / 4096 + 81875 := by decide +kernel

/-- Equality at mallocng's threshold takes the direct-map path. R7 uses the
group charge there, which also covers its 32 payload pages. -/
theorem payload_r7 (n : Nat) : 4096 * payloadPages n ≤ r7Charge n := by
  rcases Nat.lt_trichotomy n mmapThreshold with lt | eq | gt
  · simp [payloadPages, Nat.not_le_of_lt lt]
  · subst n; decide +kernel
  · simp [payloadPages, Nat.le_of_lt gt, r7Charge, gt, pageBytes]

theorem payload_sum (xs : List Nat) : 4096 * (xs.map payloadPages).sum ≤ (xs.map r7Charge).sum := by
  induction xs with
  | nil => simp
  | cons n ns ih =>
    have := payload_r7 n
    simp only [List.map_cons, List.sum_cons, Nat.mul_add]
    omega

/-- The fixed allocations may straddle tokenizer construction. Free can appear arbitrarily
in the ordinary phases. The piece phase admits a last failed attempt. -/
theorem releasePages {first mid after last : HeapState} {pre post left : List Nat} {a b k : Nat}
    (before : Ordinary first mid pre a) (pieces : PieceBlock mid after k)
    (later : Ordinary after last post b) (census : ((pre ++ post) ++ left).Perm fixed)
    (count : k ≤ 32000) (turns : a + b ≤ nSteps) :
    last.dataPages ≤ first.dataPages + ((pre ++ post).map payloadPages).sum + 72267 := by
  have x := before.pages
  have y := pieces.pages count
  have z := later.pages
  have lens := census.length_eq
  have total := releaseTotals.1
  simp only [List.length_append] at lens
  simp only [List.map_append, List.sum_append]
  change _ ≤ _ + 51267 at y
  change a + b ≤ 512 at turns
  omega

/-- Either returning or in-flight fixed requests can be the last payload in the prefix. -/
theorem releaseRoom {m : KernelData} {first mid after last : HeapState} {pre post pending left : List Nat}
    {a b k now : Nat} (before : Ordinary first mid pre a) (pieces : PieceBlock mid after k)
    (later : Ordinary after last post b) (census : (((pre ++ post) ++ pending) ++ left).Perm fixed)
    (count : k ≤ 32000) (turns : a + b ≤ nSteps)
    (next : now ≤ (pending.map payloadPages).sum + 264)
    (empty : first.dataPages = 0) (image : last.dataBase ≤ 3) (limit : HasLimit m) :
    4096 * (last.dataPages + now) ≤ r7Ceiling + 4096 * 81875 ∧ DataRoom m last now := by
  have pages := releasePages before pieces later (left := pending ++ left)
    (by simpa only [List.append_assoc] using census) count turns
  let issued := (pre ++ post) ++ pending
  have prior := r7Prefix (tokens := []) (encodes := 0) (issued := issued) census
    (by simp) (by simp) (by simp)
  simp only [List.map_nil, List.sum_nil, Nat.add_zero, Nat.zero_mul] at prior
  have charged := payload_sum issued
  change 4096 * (((pre ++ post) ++ pending).map payloadPages).sum ≤ _ at charged
  rw [List.map_append, List.sum_append] at charged
  have bound : 4096 * (last.dataPages + now) ≤ r7Ceiling + 4096 * 72531 := by omega
  refine ⟨Nat.le_trans bound (Nat.add_le_add_left (by decide : 4096 * 72531 ≤ 4096 * 81875) _), ?_⟩
  intro proc lim current found
  have budget := limit.lower current found
  have total := r7Totals.2.2.2.1
  change 5368709120 ≤ lim.soft.toNat at budget
  change _ ≤ lim.soft.toNat / 4096
  omega

/-- The release begins with enough room to frame the entire R7 census and overhead reserve. -/
theorem launchRoom {s tid launch input body sys user tty ckpt tok}
    (h : L2LaunchFor ProvableZdr.Llama2c.elfBytes s tid launch input body sys user tty ckpt tok) :
    DataRoom s.external (emptyHeap (spaceDataPages (LinuxUserProofs.Memory.space s.external)))
      (r7Ceiling / 4096 + 81875) := by
  have image := ProvableZdr.Llama2c.Launch.Foreign.dataPagesAtLaunch h.loaded
  intro proc lim current found
  have budget := (limitAtLaunch h).lower current found
  have fits (initial soft : Nat) (base : initial ≤ 3) (limit : 5368709120 ≤ soft) :
      initial + 0 + (4827819408 / 4096 + 81875) ≤ soft / 4096 := by omega
  rw [r7Totals.2.2.2.1]
  exact fits _ _ image budget

theorem launchCalleeRoom {s tid launch input body sys user tty ckpt tok}
    (h : L2LaunchFor ProvableZdr.Llama2c.elfBytes s tid launch input body sys user tty ckpt tok) :
    DataRoom s.external (emptyHeap (spaceDataPages (LinuxUserProofs.Memory.space s.external)))
      releaseAllowance := by
  intro proc lim current found
  exact Nat.le_trans (Nat.add_le_add_left releaseAllowance_le _) (launchRoom h proc lim current found)

/-- The kernel's actual writable-page count is also within the selected process limit. -/
theorem spaceWithinLimit {m H E} (heap : HeapInv E m H) (room : DataRoom m H 0)
    {proc lim} (current : m.currentProcess? = some proc) (found : proc.limits[RLIMIT_DATA]? = some lim) :
    spaceDataPages (LinuxUserProofs.Memory.space m) ≤ lim.soft.toNat / 4096 := by
  have bound := room proc lim current found
  change H.dataBase + H.dataPages + 0 ≤ lim.soft.toNat / 4096 at bound
  exact Nat.le_trans heap.2.2.budget (Nat.add_zero _ ▸ bound)

end ProvableZdr.Mallocng.Budget
