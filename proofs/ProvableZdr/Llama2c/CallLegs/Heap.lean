import ProvableZdr.Llama2c.Game.Cuts
import LinuxUserProofs.Memory

namespace ProvableZdr.Llama2c.Composition.CallLegs

open LinuxUser LinuxUserProofs ProvableZdr.Spec

/-- The two numerical projections of  HeapState, including its spent pages. -/
structure HeapView (Heap : Type) where
  base : Heap → Nat
  pages : Heap → Nat

def HeapView.account {Heap : Type} (v : HeapView Heap) (h : Heap) : Account :=
  ⟨v.base h, v.pages h⟩

/-- Mallocng.DataRoom after projecting its two heap counters. -/
def RoomAt {Heap : Type} (v : HeapView Heap) (m : KernelData) (h : Heap) (pages : Nat) : Prop :=
  ∀ proc lim, m.currentProcess? = some proc → proc.limits[RLIMIT_DATA]? = some lim →
    v.base h + v.pages h + pages ≤ lim.soft.toNat / BackingStore.pageSize

/-- Ordinary, recursive and piece-loop reservations all reduce to this
    subtraction: the processed prefix and pending site fit in the initial cap. -/
theorem roomOfPrefix {Heap : Type} {v : HeapView Heap} {initial current : KernelData}
    {first reached : Heap} {cap need : Nat} (reserve : RoomAt v initial first cap)
    (process : current.currentProcess? = initial.currentProcess?) (base : v.base reached = v.base first)
    (prefixBound : v.pages reached + need ≤ v.pages first + cap) : RoomAt v current reached need := by
  intro p lim hp hl
  have allowed := reserve p lim (process ▸ hp) hl
  rw [base]
  omega

/-- Physical correspondence needed from the owner of a schedule prefix. The
    account, store, admitted byte count and budget all refer to one invocation. -/
structure ChargedSite {Heap : Type} (v : HeapView Heap) (s : KernelState) (a : Account) (n : Nat) where
  heap : Heap
  recorded : v.account heap = a
  budget : dataPages (Memory.space s.external) ≤ v.base heap + v.pages heap
  room : RoomAt v s.external heap (needPages n)

/-- Numerical form of Mallocng.Budget.need, with its payload and overhead kept separate. -/
def scheduledPages (n : Nat) : Nat :=
  (if 131052 ≤ n then (n + 20 + 4095) / 4096 else 0) +
    (if 131052 ≤ n then 2 else if n ≤ 57 then 24 else 264)

theorem scheduledPages_eq (n : Nat) : scheduledPages n = needPages n := by
  by_cases large : 131052 ≤ n <;> simp [scheduledPages, needPages, large]

/-- Apply Control.Room.Prefix.heapPreRoom directly to the reached site's full request.
    The room proof and the kernel's page census use the same heap. -/
def ChargedSite.ofSchedule {Heap : Type} (v : HeapView Heap) (s : KernelState) (a : Account)
    (heap : Heap) (n : Nat) (request : Option Nat) (atSite : request = some n)
    (valid : n ≤ 9223372036854771710) (recorded : v.account heap = a)
    (budget : dataPages (Memory.space s.external) ≤ v.base heap + v.pages heap)
    (schedule : ∀ k, request = some k → k ≤ 9223372036854771710 →
      RoomAt v s.external heap (scheduledPages k)) : ChargedSite v s a n :=
  ⟨heap, recorded, budget, scheduledPages_eq n ▸ schedule n atSite valid⟩

def ChargedSite.ofPrefix {Heap : Type} (v : HeapView Heap) (s : KernelState) (a : Account)
    (n cap : Nat) (initial : KernelData) (first reached : Heap) (recorded : v.account reached = a)
    (budget : dataPages (Memory.space s.external) ≤ v.base reached + v.pages reached)
    (reserve : RoomAt v initial first cap) (process : s.external.currentProcess? = initial.currentProcess?)
    (base : v.base reached = v.base first)
    (charged : v.pages reached + needPages n ≤ v.pages first + cap) : ChargedSite v s a n :=
  ⟨reached, recorded, budget, roomOfPrefix reserve process base charged⟩

/-- Every reached public malloc/calloc is classified by R's schedule (or an
    admitted nested site). Convert that evidence once for the whole run. -/
theorem heapRoom {Heap : Type} (v : HeapView Heap) (accounts : Accounts) (l : Launch)
    (site : ∀ ds : List Decision, let tr := Ladder.trace P l.initial ds
      tr.ending = .exhausted → ∀ pc, AtPC l tr.state pc → (pc = 0x40639d ∨ pc = 0x406040) →
      let n := if pc = 0x406040 then (reg tr.state .rdi).toNat * (reg tr.state .rsi).toNat
               else (reg tr.state .rdi).toNat
      n ≤ 9223372036854771710 → (∃ a, accounts l ds a) ∧
        ∀ a, accounts l ds a → Nonempty (ChargedSite v tr.state a n)) :
    HeapRoom accounts l := by
  intro ds tr finished pc atPc alloc n valid
  obtain ⟨someAccount, sites⟩ := site ds finished pc atPc alloc valid
  refine ⟨someAccount, ?_⟩
  intro a recorded space proc lim hs hp hl
  obtain ⟨h⟩ := sites a recorded
  have same : Memory.space tr.state.external = space :=
    congrArg (fun o : Option AddressSpace => o.getD {}) hs
  change dataPages space ≤ a.dataBase + a.dataPages ∧ _
  change _ ∧ a.dataBase + a.dataPages + needPages n ≤ _
  rw [← h.recorded, ← same]
  exact ⟨h.budget, h.room proc lim hp hl⟩

end ProvableZdr.Llama2c.Composition.CallLegs
