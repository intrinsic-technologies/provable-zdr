import ProvableZdr.Mallocng.Budget.Charge
import ProvableZdr.Mallocng.Contracts

namespace ProvableZdr.Mallocng.Budget

/-- One allowance for an entire allocating callee. The caller may reserve any tail. -/
theorem residualRoom {m m' : LinuxUser.KernelData} {H J : HeapState} {cap tail : Nat}
    (entry : DataRoom m H (cap + tail)) (process : m'.currentProcess? = m.currentProcess?)
    (base : J.dataBase = H.dataBase) (pages : J.dataPages ≤ H.dataPages + cap) :
    DataRoom m' J tail := by
  intro proc lim selected found
  have := entry proc lim (process ▸ selected) found
  omega

/-- The admission needed *before* the next inner call, including an eventual failure. -/
theorem prefixRoom {m m' : LinuxUser.KernelData} {H J : HeapState} {cap now : Nat}
    (entry : DataRoom m H cap) (process : m'.currentProcess? = m.currentProcess?)
    (base : J.dataBase = H.dataBase) (prior : J.dataPages + now ≤ H.dataPages + cap) :
    DataRoom m' J now := by
  intro proc lim selected found
  have := entry proc lim (process ▸ selected) found
  omega

/-- Fixed requests, encode scratch allocations and frees in execution order.
The result word is universally permitted at each allocation. -/
inductive Ordinary : HeapState → HeapState → List Nat → Nat → Prop where
  | nil (H : HeapState) : Ordinary H H [] 0
  | fixed {H I J : HeapState} {fixed : List Nat} {n encodes : Nat} {r : BitVec 64}
      (prior : Ordinary H I fixed encodes) (charge : CallCharge (some n) r I J) :
      Ordinary H J (n :: fixed) encodes
  | encode {H I J : HeapState} {fixed : List Nat} {encodes : Nat} {r : BitVec 64}
      (prior : Ordinary H I fixed encodes) (charge : CallCharge (some 57) r I J) :
      Ordinary H J fixed (encodes + 1)
  | free {H I J : HeapState} {fixed : List Nat} {encodes : Nat} {r : BitVec 64}
      (prior : Ordinary H I fixed encodes) (charge : CallCharge none r I J) :
      Ordinary H J fixed encodes

theorem Ordinary.pages {H J fixed encodes} (h : Ordinary H J fixed encodes) :
    J.dataPages ≤ H.dataPages + (fixed.map payloadPages).sum + 264 * fixed.length + 24 * encodes := by
  induction h with
  | nil => simp
  | @fixed _ _ _ n _ _ _ charge ih =>
    have := charge.1
    have := need_le n
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    omega
  | encode _ charge ih =>
    have := charge.1
    rw [need_small (by decide)] at this
    omega
  | free _ charge ih => rwa [show _ = _ from charge]

/-- A multi-call callee can advertise the sum for its own fixed list, including failed calls.
A zero-length suffix takes zero pages. -/
theorem Ordinary.allowance {H J fixed encodes} (h : Ordinary H J fixed encodes) :
    J.dataPages ≤ H.dataPages + (fixed.map need).sum + 24 * encodes := by
  induction h with
  | nil => simp
  | fixed _ charge ih =>
    have := charge.1
    simp only [List.map_cons, List.sum_cons]
    omega
  | encode _ charge ih =>
    have := charge.1
    rw [need_small (by decide)] at this
    omega
  | free _ charge ih => rwa [show _ = _ from charge]

/-- A contiguous sequence of successful tokenizer-piece allocations. -/
inductive Pieces : HeapState → HeapState → Nat → Prop where
  | nil (H : HeapState) : Pieces H H 0
  | step {H I J : HeapState} {k n : Nat} {r : BitVec 64}
      (prior : Pieces H I k) (small : n ≤ 28) (ok : r ≠ 0)
      (charge : CallCharge (some n) r I J) : Pieces H J (k + 1)

theorem Pieces.telescopes {H J count} (h : Pieces H J count) :
    15 * J.dataPages + 24 * vacancies H ≤
      15 * H.dataPages + 24 * count + 24 * vacancies J := by
  induction h with
  | nil => simp
  | step _ small ok charge ih =>
    have := charge.2 small ok
    omega

theorem Pieces.pages {H J count} (h : Pieces H J count) :
    J.dataPages ≤ H.dataPages + (24 * (count + 28)) / 15 := by
  have := h.telescopes
  have := vacancies_le J
  omega

/-- Uniform room for a piece loop with at most N calls. It covers the last call's
raw need even when no new group is published, or when that call is still running. -/
def pieceAllowance (N : Nat) : Nat := if N = 0 then 0 else (24 * ((N - 1) + 28)) / 15 + 24

theorem Pieces.next {H J k N n} (h : Pieces H J k) (more : k < N) (small : n ≤ 28) :
    J.dataPages + need n ≤ H.dataPages + pieceAllowance N := by
  have := h.pages
  rw [pieceAllowance, ite_eq_right (by omega), need_small (by omega)]
  omega

/-- The final attempted piece may return null, including after metadata growth. -/
inductive PieceBlock (H : HeapState) : HeapState → Nat → Prop where
  | successes {J : HeapState} {k : Nat} (h : Pieces H J k) : PieceBlock H J k
  | failed {I J : HeapState} {k n : Nat} (h : Pieces H I k) (small : n ≤ 28) (charge : CallCharge (some n) 0 I J) :
      PieceBlock H J (k + 1)

theorem PieceBlock.pages {H J k N} (h : PieceBlock H J k) (count : k ≤ N) :
    J.dataPages ≤ H.dataPages + pieceAllowance N := by
  cases h with
  | successes h =>
    cases h with
    | nil => omega
    | step prior small ok charge =>
      have := prior.next (N := N) (by omega) small
      have := charge.1
      omega
  | failed prior small charge =>
    have := prior.next (N := N) (by omega) small
    have := charge.1
    omega

end ProvableZdr.Mallocng.Budget
