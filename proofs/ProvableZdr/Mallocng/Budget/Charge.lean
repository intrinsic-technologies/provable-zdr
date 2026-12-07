import ProvableZdr.Mallocng.Physical

namespace ProvableZdr.Mallocng.Budget

/-- Direct-map pages of the public request, including the header, trailer and page rounding. -/
def payloadPages (n : Nat) : Nat :=
  if mmapThreshold ≤ n then (n + 20 + 4095) / 4096 else 0

/-- Gross growth at the public boundary, including any internal metadata allocations. -/
def need (n : Nat) : Nat :=
  payloadPages n + (if mmapThreshold ≤ n then 2 else if n ≤ 57 then 24 else 264)

/-- Count each reusable index once, including slots that can become active later. -/
def maskSlots (g : Meta) : Nat :=
  ((List.range 32).filter (fun i => (g.avail ||| g.freed).getLsbD i)).length

def classSlots (gs : List Meta) (sc : Nat) : Nat :=
  (gs.map (fun g => if g.sc = sc then maskSlots g else 0)).sum

def vacancies (H : HeapState) : Nat :=
  min 14 (classSlots H.metas 0) + min 14 (classSlots H.metas 1)

theorem vacancies_le (H : HeapState) : vacancies H ≤ 28 := by unfold vacancies; omega

/-- Per-call field for the common heap post. A null allocation can have paid for metadata. -/
def CallCharge (request : Option Nat) (result : BitVec 64) (H J : HeapState) : Prop :=
  match request with
  | none => J.dataPages = H.dataPages
  | some n => J.dataPages ≤ H.dataPages + need n ∧
      (n ≤ 28 → result ≠ 0 →
        15 * J.dataPages + 24 * vacancies H ≤ 15 * H.dataPages + 24 + 24 * vacancies J)

theorem need_small {n} (small : n ≤ 57) : need n = 24 := by
  have grouped : ¬ mmapThreshold ≤ n := by unfold mmapThreshold; omega
  simp [need, payloadPages, grouped, small]

theorem need_le (n : Nat) : need n ≤ payloadPages n + 264 := by
  unfold need
  split <;> (try split) <;> omega

theorem need_direct {n} (direct : mmapThreshold ≤ n) : need n = payloadPages n + 2 := by
  simp [need, direct]

theorem unchanged {n r} {H J : HeapState} (pages : J.dataPages = H.dataPages)
    (slots : vacancies H ≤ vacancies J + 1) : CallCharge (some n) r H J := by
  exact ⟨by omega, fun _ _ => by omega⟩

theorem nullReturn {n} {H J : HeapState} (hard : J.dataPages ≤ H.dataPages + need n) :
    CallCharge (some n) 0 H J := ⟨hard, fun _ nonzero => (nonzero rfl).elim⟩

/-- On a successful new small group, slot zero has been issued and at least 14 remain. -/
theorem fresh {n r} {H J : HeapState} (hard : J.dataPages ≤ H.dataPages + need n)
    (slots : n ≤ 28 → r ≠ 0 → vacancies H + 14 ≤ vacancies J) :
    CallCharge (some n) r H J := by
  refine ⟨hard, fun small nz => ?_⟩
  have := slots small nz
  rw [need_small (by omega)] at hard
  omega

end ProvableZdr.Mallocng.Budget
