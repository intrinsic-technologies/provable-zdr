import ProvableZdr.Mallocng.Budget.Paths
import ProvableZdr.Mallocng.Budget.Masks
import ProvableZdr.Mallocng.Budget.History
import ProvableZdr.Mallocng.Calloc.Malloc
import ProvableZdr.Mallocng.SlotInstall

namespace ProvableZdr.Mallocng.Budget

open AllocSlot
open ProvableZdr.Llama2c (word)

/-- The final enframe adds only a user slot. This is the heap used in Malloc.fast_post. -/
theorem fastCharge {E H g n result} (wf : HeapWF E H) (member : g ∈ H.metas) (avail : g.avail ≠ 0)
    (s : Slot) : CallCharge (some n) result H ((H.updMetas (setAvail g.addr (remainingAvail g))).addSlot s) :=
  unchanged rfl (selected_vacancies wf member avail)

theorem unchangedCharge (H : HeapState) (request : Option Nat) (r : BitVec 64) : CallCharge request r H H := by
  cases request with
  | none => rfl
  | some n => exact unchanged rfl (by omega)

/-- A-charge: small grouped return. The class selection and publication proofs identify
which of these two effects was applied to the externally visible heap on success. -/
inductive SmallSuccess (H J : HeapState) : Prop where
  | reused (pages : J.dataPages = H.dataPages) (slots : vacancies H ≤ vacancies J + 1)
  | published (slots : vacancies H + 14 ≤ vacancies J)

/-- A-charge: public malloc dispatch. Fields refer to the actual entry and returned heap.
The direct path allows metadata growth and a mapping even if the ultimate result is null. -/
inductive MallocPath (n : Nat) (result : BitVec 64) (H J : HeapState) : Prop where
  | earlyNull (null : result = 0) (same : J = H)
  | direct (large : mmapThreshold ≤ n) (metaPages mappedPages : Nat) (overhead : metaPages ≤ 2)
      (map : mappedPages ≤ (n + 20 + 4095) / 4096)
      (finish : J.dataPages ≤ H.dataPages + metaPages + mappedPages)
  | grouped (sc : Nat) (grouped : n < mmapThreshold) (chosen : Malloc.ChosenClass n sc)
      (path : SlotPath sc n H J) (smallReturn : n ≤ 28 → result ≠ 0 → SmallSuccess H J)

theorem mallocCharge {n r H J} (aChargeMalloc : MallocPath n r H J) : CallCharge (some n) r H J := by
  cases aChargeMalloc with
  | earlyNull null same => subst J; exact unchangedCharge H _ _
  | direct large _ _ overhead map finish =>
    exact ⟨directNeed large overhead map finish, fun small _ => by unfold mmapThreshold at large; omega⟩
  | grouped sc grouped chosen path smallReturn =>
    have hard := slotNeed path chosen grouped
    refine ⟨hard, fun small nz => ?_⟩
    cases smallReturn small nz with
    | reused pages slots => omega
    | published slots =>
      rw [need_small (by omega)] at hard
      omega

/-- The actual nested register carries the full non-overflow product. The subsequent
calloc clears modify payload and stack bytes and return the same heap and pointer. -/
theorem callocCharge {c u J r r'} (site : Calloc.MallocSite c u)
    (inner : CallCharge (some (word u 7).toNat) r (Calloc.inner c u).H J) (returned : r' = r) :
    CallCharge (some (Calloc.count c.call)) r' c.H J := by
  rw [returned, ← site.size]
  exact inner

/-- The next brk may occur after the metadata calls of several outer recursive frames.
The witness stops immediately before the selected frame's metadata entry. -/
inductive MetaPrefix : Nat → HeapState → HeapState → Prop where
  | here {sc : Nat} {H J : HeapState} (prior : J.dataPages = H.dataPages) : MetaPrefix sc H J
  | nested {sc usage : Nat} {H I J : HeapState} (overhead : I.dataPages ≤ H.dataPages + 2)
      (cls : sc < 48) (half : 16 * (sizeClass sc * groupCount sc usage) + 16 ≤ 2048)
      (prior : MetaPrefix (parentClass (sizeClass sc * groupCount sc usage)) I J) :
      MetaPrefix sc H J

theorem MetaPrefix.pages {sc H J} (prior : MetaPrefix sc H J) :
    J.dataPages + 2 ≤ H.dataPages + 2 * frameBound sc := by
  induction prior with
  | @here sc H J eq =>
    have pos : 0 < frameBound sc := by unfold frameBound; split <;> (repeat' split) <;> decide
    omega
  | nested overhead cls half _ ih =>
    have rank := ((groupCount_facts _ _ cls).2.2.2 half).2.2.2
    omega

/-- Public admission discharges the internal two-page precondition at any recursive metadata site. -/
theorem metaRoom {m m' : LinuxUser.KernelData} {sc n H J} (prior : MetaPrefix sc H J)
    (grouped : n < mmapThreshold) (room : DataRoom m H (need n))
    (current : m'.currentProcess? = m.currentProcess?) (base : J.dataBase = H.dataBase) :
    DataRoom m' J 2 := by
  have depth : frameBound sc ≤ 4 := by unfold frameBound; split <;> (repeat' split) <;> decide
  have := prior.pages
  apply prefixRoom room current base
  simp only [need, ite_eq_right (Nat.not_le_of_lt grouped)]
  split <;> omega

/-- A-charge: direct mmap before metadata. The mapping reply charges its rounded payload
once. Even a subsequent metadata failure fits the reserved two pages. -/
theorem directMetaRoom {m m' : LinuxUser.KernelData} {H J : HeapState} {n}
    (large : mmapThreshold ≤ n) (room : DataRoom m H (need n))
    (mapped : J.dataPages ≤ H.dataPages + payloadPages n)
    (current : m'.currentProcess? = m.currentProcess?) (base : J.dataBase = H.dataBase) :
    DataRoom m' J 2 := by
  apply prefixRoom room current base
  rw [need_direct large]
  omega

end ProvableZdr.Mallocng.Budget
