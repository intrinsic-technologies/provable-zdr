import ProvableZdr.Spec.Llama2c.Basic
import LinuxUser.Pipe

namespace ProvableZdr.Llama2c.Pipe

open LinuxUser Spec.Llama2c

def queued (q : Pipe) : Nat := (q.buffers.flatMap (·.bytes)).length

private def lastSize (q : Pipe) : Nat :=
  (q.buffers.getLast?.map (·.bytes.length)).getD 0

/-- A pushed page starts at zero. When a write starts a new short page, the old tail
and the new page together exceed a page. Charging their sizes to their common boundary
charges each byte at most twice. The current tail has paid for just one boundary. -/
structure Packed (q : Pipe) : Prop where
  offset : ∀ b, q.buffers.getLast? = some b → b.offset = 0
  occupancy : q.buffers.length * Pipe.pageSize + lastSize q ≤ 2 * queued q + Pipe.pageSize

theorem packed_empty {q : Pipe} (empty : q.buffers = []) : Packed q := by
  constructor <;> simp [empty, lastSize, queued]

theorem queued_push (q : Pipe) (bs : List UInt8) :
    queued (q.push bs) = queued q + bs.length := by simp [queued, Pipe.push]

private theorem split_tail {q : Pipe} {b : Pipe.Buffer} (h : q.buffers.getLast? = some b) :
    q.buffers.dropLast ++ [b] = q.buffers := by
  have ne : q.buffers ≠ [] := by intro e; simp [e] at h
  rw [List.getLast?_eq_some_getLast ne] at h
  cases h
  exact List.dropLast_concat_getLast ne

theorem queued_merge {q : Pipe} {b : Pipe.Buffer} (tail : q.buffers.getLast? = some b)
    (bs : List UInt8) : queued (q.merge bs) = queued q + bs.length := by
  have decomp := split_tail tail
  unfold queued
  conv => rhs; rw [← decomp]
  simp [Pipe.merge, tail, Nat.add_assoc]

theorem packed_merge {q : Pipe} (h : Packed q) {b : Pipe.Buffer}
    (tail : q.buffers.getLast? = some b) (bs : List UInt8) : Packed (q.merge bs) := by
  have lengthEq := congrArg List.length (split_tail tail)
  simp only [List.length_append, List.length_singleton] at lengthEq
  have before := h.occupancy
  simp [lastSize, tail] at before
  constructor
  · simp [Pipe.merge, tail, h.offset b tail]
  · rw [queued_merge tail]
    simp only [Pipe.merge, tail, lastSize, List.length_append, List.length_singleton,
      List.getLast?_append, List.getLast?_singleton, Option.some_or, Option.map_some,
      Option.getD_some, lengthEq]
    omega

theorem packed_push {q : Pipe} (h : Packed q) (bs : List UInt8)
    (boundary : ∀ b, q.buffers.getLast? = some b → Pipe.pageSize ≤ b.bytes.length + bs.length) :
    Packed (q.push bs) := by
  constructor
  · simp [Pipe.push]
  · rw [queued_push]
    simp [Pipe.push, lastSize, Nat.add_mul]
    cases tail : q.buffers.getLast? with
    | none =>
      have e := List.getLast?_eq_none_iff.mp tail
      simp [e, queued]
      omega
    | some b =>
      have before := h.occupancy
      have adj := boundary b tail
      simp [lastSize, tail] at before
      omega

/-- Nine free slots suffice even if a callback flushes the entire remaining release budget. -/
theorem freeSlots_of_budget {q : Pipe} (h : Packed q) (budget : queued q ≤ outMax) :
    9 ≤ q.freeSlots := by
  have n := h.occupancy
  change q.buffers.length * 4096 + _ ≤ 2 * queued q + 4096 at n
  change queued q ≤ 13848 at budget
  change 9 ≤ 16 - q.buffers.length
  omega

private theorem merge_le (q : Pipe) (n : Nat) : q.mergeLength n ≤ n := by
  simp only [Pipe.mergeLength]
  split
  · split
    · exact Nat.mod_le ..
    · omega
  · omega

/-- The chunk planner schedules the complete charged request on the first pass. -/
theorem writeChunks_sum {q : Pipe} (packed : Packed q) {n : Nat}
    (budget : queued q + n ≤ outMax) : (q.writeChunks n true).sum = n := by
  have room := freeSlots_of_budget packed (by omega)
  have merged := merge_le q n
  let m := q.mergeLength n
  let rest := n - m
  have hl : m ≤ n := merged
  have bound : rest ≤ 13848 := by change queued q + n ≤ 13848 at budget; dsimp [rest]; omega
  have pages : (rest + 4095) / 4096 ≤ 4 := by omega
  have slots := Nat.min_eq_right (Nat.le_trans pages (by omega : 4 ≤ q.freeSlots))
  have partialSum (k : Nat) : ((List.range k).map
      (fun page => min 4096 (rest - page * 4096))).sum = min rest (k*4096) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [List.range_succ, List.map_append, List.sum_append, ih]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero, Nat.succ_mul]
      omega
  have covers : rest ≤ ((rest+4095)/4096)*4096 := by omega
  have sums := (partialSum ((rest+4095)/4096)).trans (Nat.min_eq_left covers)
  change ((if m = 0 then [] else [m]) ++
    (List.range (min q.freeSlots ((rest+4095)/4096))).map
      (fun page => min 4096 (rest-page*4096))).sum = n
  rw [slots, List.sum_append, sums]
  split <;> simp_all [rest]

/-- Stdio requests of at most PIPE_BUF have one copy. A transfer fault can end the
request before that copy. There is no successful positive short prefix of the copy. -/
theorem writeChunks_small {q : Pipe} (h : Packed q) {n : Nat}
    (pos : 0 < n) (small : n ≤ Pipe.pageSize) (budget : queued q + n ≤ outMax) :
    q.writeChunks n true = [n] := by
  have room := freeSlots_of_budget h (by omega)
  have ms : q.mergeLength n = 0 ∨ q.mergeLength n = n := by
    simp only [Pipe.mergeLength]
    split
    · split
      · change n ≤ 4096 at small
        change n % 4096 = 0 ∨ n % 4096 = n
        rcases Nat.eq_or_lt_of_le small with rfl | lt
        · decide
        · exact .inr (Nat.mod_eq_of_lt lt)
      · exact .inl rfl
    · exact .inl rfl
  rcases ms with hz | hn
  · have pages : (n + 4095) / 4096 = 1 := by change n ≤ 4096 at small; omega
    change ((if q.mergeLength n = 0 then [] else [q.mergeLength n]) ++
      (List.range (min q.freeSlots ((n-q.mergeLength n+4095)/4096))).map
        (fun p => min 4096 (n-q.mergeLength n-p*4096))) = _
    change n ≤ 4096 at small
    simp [hz, pages, Nat.min_eq_right (by omega : 1 ≤ q.freeSlots), Nat.min_eq_right small]
  · simp [Pipe.writeChunks, hn, Nat.ne_of_gt pos, Pipe.pageSize, BackingStore.pageSize]

/-- The queue the kernel installs after the successful copy of a short first-pass write.
The kernel may also debit a cached page when it pushes. Its cached count does not occur
in the byte count or packing bound. -/
theorem short_copy {q : Pipe} (h : Packed q) (bs : List UInt8)
    (pos : 0 < bs.length) (small : bs.length ≤ Pipe.pageSize) :
    let after := if q.mergeLength bs.length = 0 then
      ({q with cachedPages := q.cachedPages - 1} : Pipe).push bs else q.merge bs
    Packed after ∧ queued after = queued q + bs.length := by
  dsimp only
  split
  next fresh =>
    refine ⟨packed_push (q := {q with cachedPages := q.cachedPages - 1}) ⟨h.offset, h.occupancy⟩ bs ?_, queued_push ..⟩
    intro b tail
    change q.buffers.getLast? = some b at tail
    have off := h.offset b tail
    simp only [Pipe.mergeLength, tail, off, Nat.zero_add] at fresh
    by_cases full : bs.length = Pipe.pageSize
    · omega
    · have rem := Nat.mod_eq_of_lt (by omega : bs.length < Pipe.pageSize)
      rw [rem] at fresh
      split at fresh <;> omega
  next merges =>
    cases tail : q.buffers.getLast? with
    | none => simp [Pipe.mergeLength, tail] at merges
    | some last => exact ⟨packed_merge h tail bs, queued_merge tail bs⟩

/-- Full slot occupancy and a small byte count can coexist in a valid kernel pipe. -/
theorem byteBound_alone_insufficient :
    ∃ q : Pipe, q.valid = true ∧ queued q ≤ outMax ∧ q.writeChunks 1 true = [] := by
  exact ⟨{buffers := List.replicate 16 ⟨4095, [0]⟩}, by decide, by decide, by decide⟩

end ProvableZdr.Llama2c.Pipe
