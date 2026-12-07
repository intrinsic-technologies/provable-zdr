import ProvableZdr.Mallocng.Budget.Charge
import ProvableZdr.Mallocng.AllocSlot.GroupPages
import ProvableZdr.Mallocng.AllocSlot.GroupMapReply
import ProvableZdr.Mallocng.AllocSlot.MapPageCount
import ProvableZdr.Mallocng.AllocSlot.InitialMasks
import ProvableZdr.Mallocng.Malloc.ClassShape
import ProvableZdr.Mallocng.Free.UnmapHeap

namespace ProvableZdr.Mallocng.Budget

open AllocSlot
open LinuxUser

/-- A's metadata contract covers brk, reserve mprotect (also failure), reserve mmap and reuse. -/
theorem metadata {c o J} (post : AmPost c o J) : J.dataPages ≤ c.H.dataPages + 2 :=
  post.dataPages

theorem metadata_vacancies {c o J} (post : AmPost c o J) : vacancies J = vacancies c.H := by
  simp only [vacancies, post.rel.metas]

/-- The exact heap selected by a successful anonymous mapping. -/
theorem mapped (H : HeapState) (base addr : BitVec 64) (pages : Nat) :
    ({H with regions := H.regions ++ [groupRegion base addr pages]} : HeapState).dataPages =
      H.dataPages + pages := groupRegion_charge H base addr pages

/-- The public release discharges its charge on both answers to munmap. -/
theorem freeRelease {E H J K g idx mi r value result} (rel : NtfRel H g idx J mi)
    (reply : Free.AfterRelease E J r value K) : CallCharge none result H K := by
  change K.dataPages = H.dataPages
  rw [reply.charge, HeapState.dataPages, HeapState.dataPages, rel.keeps.regions, (Free.ntf_charges rel).1]

theorem freeInternal {H J g idx mi result} (rel : NtfRel H g idx J mi) :
    CallCharge none result H J := by
  change J.dataPages = H.dataPages
  simp only [HeapState.dataPages, rel.keeps.regions, (Free.ntf_charges rel).1]

/-- The fast free post uses exactly this ghost heap after retiring the user header. -/
theorem freeFast (H : HeapState) (ptr result : BitVec 64) (g : Meta) (idx : Nat) :
    CallCharge none result H ((dropUser H ptr).updMetas (orMeta g idx)) := rfl

/-- The incoming slow-free relation starts after the header was invalidated.
Its input charge definitionally equals the public caller's charge. -/
theorem freeUnmapSite {c g s mi H v d r value J result} (site : Free.UnmapSite c g s mi H v d r)
    (after : Free.AfterRelease c.E H r value J) : CallCharge none result c.H J :=
  freeRelease (H := dropUser c.H s.ptr) (result := result) site.ready.rel after

/-- Sizes reaching a successful classed map come from the two alternatives of MappedSizing. -/
structure MapSize (sc n pages : Nat) : Prop where
  bound : pages ≤ 256
  small : sc ≤ 23 → n ≤ 2044 → pages ≤ 16

theorem mapSize {sc usage planned n} {g : Meta} (cls : sc < 48) (grouped : n < 131052)
    (counts : planned = groupCount sc usage ∨ planned = 2 ∨ planned = 3 ∨ planned = 5)
    (sizing : Malloc.MappedSizing g sc planned n) : MapSize sc n g.maplen := by
  obtain ⟨_, bound, _, single⟩ := groupMmap_pageBounds sc usage planned n cls counts grouped
  rcases sizing with ⟨_, pages⟩ | ⟨_, pages, _⟩
  · exact ⟨pages ▸ bound, fun low _ => pages ▸ smallGroupPages sc usage planned low counts⟩
  · exact ⟨by omega, fun _ short => by omega⟩

/-- The mapping length in the actual argument register, including singleton sizing. -/
theorem registerMapSize {sc usage planned n w} (cls : sc < 48) (grouped : n < 131052)
    (counts : planned = groupCount sc usage ∨ planned = 2 ∨ planned = 3 ∨ planned = 5)
    (chosen : ChosenMapPages sc planned n w) :
    MapSize sc n (Syscalls.Memory.Range.pageCount (ProvableZdr.Llama2c.word w 10)) := by
  obtain ⟨count, pages, len, _, _, cap, pos, cnt, sizing⟩ := chosen
  let g := newGroup 0 0 sc (count - 1) 0 pages 0
  obtain ⟨_, last, _, _, pg⟩ := newGroup_fields (addr := 0) (base := 0) (pages := pages)
    (last := count - 1) (active := 0) 0 (by omega : sc < 64) (by omega) (Nat.zero_le _) (by omega)
  change g.lastIdx = count - 1 at last
  change g.maplen = pages at pg
  have shape := mapSize cls grouped counts (sizing g (by change g.lastIdx + 1 = count; omega) pg)
  change MapSize sc n g.maplen at shape
  have length : Syscalls.Memory.Range.pageCount (ProvableZdr.Llama2c.word w 10) = pages := by
    rw [len]
    change (((BitVec.ofNat 64 (4096 * pages)).toNat + 4096 - 1) / 4096) = pages
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    omega
  rwa [length, ← pg]

open LinuxUser.Syscalls.Memory in
/-- Both alternatives of the raw kernel choice, using the exact heap of groupMmap_heap_reply. -/
theorem replyCharge {E H m} {task : Task} {sp : AddressSpace} (len addr : BitVec 64)
    (inv : HeapInv E m H) (sys : HeapSys m) (inj : ProvableZdr.Llama2c.AllInjective m)
    (code : E.code = ProvableZdr.Llama2c.Img.image.code)
    (codeM : ∀ x ∈ E.code, (LinuxUserProofs.Memory.space m).mappingAt? x.1.toNat ≠ none)
    (cur : m.currentTask? = some task) (found : m.space? task.space = some sp)
    (choice : Mmap.Choice sp m.placementFloor (groupMmapArgs len) (.ofAnonymous (groupMmapArgs len))) :
    let e := Mmap.effect m task.space sp (groupMmapArgs len) choice
    ∃ J, HeapInv E e.kernel J ∧ J.dataPages ≤ H.dataPages + Range.pageCount len ∧
      ((J = H ∧ LinuxUserProofs.Musl.ErrorResult e.value) ∨
        (GroupPlacement m e.value (Range.pageCount len) ∧
          J.dataPages = H.dataPages + Range.pageCount len)) := by
  intro e
  rcases groupMmap_heap_reply len addr inv sys inj code codeM cur found choice with
    ⟨same, err⟩ | ⟨place, heap, _, _, exactPages, _⟩
  · exact ⟨H, same ▸ inv, Nat.le_add_right _ _, .inl ⟨rfl, err⟩⟩
  · exact ⟨_, heap, Nat.le_of_eq exactPages, .inr ⟨place, exactPages⟩⟩

/-- Accounting certificate for a single execution of alloc_slot, indexed by the chosen class
and recursive request. Each recursive edge consumes the actual parent-class rank.
`finish` includes the publication, recycle or enframe stores after the child returns. -/
inductive SlotPath : Nat → Nat → HeapState → HeapState → Prop where
  | reuse {H J : HeapState} {sc n : Nat} (pages : J.dataPages = H.dataPages) : SlotPath sc n H J
  | refused {H I J : HeapState} {sc n : Nat} (overhead : I.dataPages ≤ H.dataPages + 2) (finish : J.dataPages = I.dataPages) :
      SlotPath sc n H J
  | map {I H : HeapState} {sc n pages : Nat} {K J : HeapState}
      (overhead : I.dataPages ≤ H.dataPages + 2) (size : MapSize sc n pages)
      (reply : K.dataPages ≤ I.dataPages + pages) (finish : J.dataPages = K.dataPages) :
      SlotPath sc n H J
  | nest {I H : HeapState} {sc usage : Nat} {K J : HeapState} {n : Nat}
      (overhead : I.dataPages ≤ H.dataPages + 2) (cls : sc < 48)
      (half : 16 * (sizeClass sc * groupCount sc usage) + 16 ≤ 2048)
      (child : SlotPath (parentClass (sizeClass sc * groupCount sc usage))
        (16 * (sizeClass sc * groupCount sc usage) + 12) I K)
      (finish : J.dataPages = K.dataPages) : SlotPath sc n H J

theorem SlotPath.bounds {H J sc n} (p : SlotPath sc n H J) :
    J.dataPages ≤ H.dataPages + 2 * frameBound sc + 256 ∧
    (sc ≤ 23 → n ≤ 2044 → J.dataPages ≤ H.dataPages + 2 * frameBound sc + 16) := by
  have positive (s : Nat) : 0 < frameBound s := by unfold frameBound; split <;> (repeat' split) <;> decide
  induction p with
  | reuse same => exact ⟨by omega, fun _ _ => by omega⟩
  | refused overhead finish => exact ⟨by omega, fun _ _ => by omega⟩
  | @map I H sc n pages K J overhead size reply finish =>
    have := positive sc
    exact ⟨by have := size.bound; omega, fun low short => by have := size.small low short; omega⟩
  | @nest I H sc usage K J n overhead cls half child finish ih =>
    obtain ⟨parents, _, _, rank⟩ := (groupCount_facts sc usage cls).2.2.2 half
    have low : parentClass (sizeClass sc * groupCount sc usage) ≤ 23 := by rcases parents with h|h|h <;> omega
    have := ih.2 low (by omega)
    exact ⟨by omega, fun _ _ => by omega⟩

theorem slotNeed {H J sc n} (path : SlotPath sc n H J) (chosen : Malloc.ChosenClass n sc)
    (grouped : n < mmapThreshold) : J.dataPages ≤ H.dataPages + need n := by
  have depth : frameBound sc ≤ 4 := by unfold frameBound; split <;> (repeat' split) <;> decide
  have none : payloadPages n = 0 := by simp [payloadPages, Nat.not_le_of_lt grouped]
  by_cases small : n ≤ 57
  · have base : (n + 3) / 16 < 4 := by omega
    have words : parentClass ((n + 3) / 16) = (n + 3) / 16 := by simp [parentClass, show (n+3)/16<10 by omega]
    rcases chosen with h | ⟨larger, _, _, _⟩
    · have := path.bounds.2 (by omega) (by omega)
      rw [need_small small]; omega
    · omega
  · have := path.bounds.1
    simp only [need, none, ite_eq_right (Nat.not_le_of_lt grouped), ite_eq_right small, Nat.zero_add]
    omega

/-- The direct allocation can acquire its metadata either before or after mapping the payload. -/
theorem directNeed {H J : HeapState} {n metapages mappedPages : Nat} (large : mmapThreshold ≤ n)
    (overhead : metapages ≤ 2) (map : mappedPages ≤ (n + 20 + 4095) / 4096)
    (finish : J.dataPages ≤ H.dataPages + metapages + mappedPages) :
    J.dataPages ≤ H.dataPages + need n := by
  rw [need_direct large, payloadPages, ite_eq_left large]
  omega

end ProvableZdr.Mallocng.Budget
