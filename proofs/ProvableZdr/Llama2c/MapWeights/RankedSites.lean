import ProvableZdr.Llama2c.MapWeights.LandingRank

namespace ProvableZdr.Llama2c.MapWeights
open X86Proofs X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Concrete CallLegs Llama2c.Main.BuildTokenizerSampler Mallocng Mallocng.ScratchDepth.Interior Img

/-- The ordinary rank and site coverage at the same physical decision prefix. -/
structure RankedSites (l : Launch) (stop : KernelState → Prop) (q : List Decision)
    (x : State image) (b : Nat) : Prop where
  rank : MapperRank l stop x.machine b
  sites : SitesFrom l .weightsBack q

theorem RankedSites.indexed {l stop q x b} (h : RankedSites l stop q x b) :
    IndexedToCut l .weightsBack stop q x.machine (b+armedCount x.machine.external) :=
  ⟨h.rank.continuation.toCut,h.sites⟩

theorem RankedSites.weaken {l stop q x b c} (h : RankedSites l stop q x b) (le : b ≤ c) :
    RankedSites l stop q x c := by
  obtain ⟨I,n,live,cap⟩ := h.rank
  exact ⟨⟨I,n,live,Nat.le_trans cap le⟩,h.sites⟩

/-- A mapper RET pays its allocation on all histories at that prefix. An
    ordinary span preserves that payment and the selected heap's history. -/
structure PaidSpan (l : Launch) (ds : List Decision) (ns : List Nat) (H : HeapState)
    (q : List Decision) : Prop where
  base : H.dataBase = (firstHeap l).dataBase
  paid : MapperPops l ds q ns
  closed : heapCallsClosed l q
  history : ∃ fixed k, Receipts l q H fixed k

theorem PaidSpan.ofHeap {l ds ns q H} (heap : HeapAt l q H)
    (paid : MapperPops l ds q ns) (closed : heapCallsClosed l q) : PaidSpan l ds ns H q :=
  ⟨heap.base,paid,closed,heap.history⟩

theorem PaidSpan.after {l ds ns H q x t} (h : PaidSpan l ds ns H q)
    (state : atPrefix l q = x.machine) (ag : Agrees instrs.lifting x) (run : Running x l.tid t)
    (fn : t.fn = "memory_map_weights") (d : Decision) : PaidSpan l ds ns H (q++[d]) := by
  have ordinary := mapperCursorOrdinary state ag run fn
  have gap : OrdinaryTravel.NoEntry l q (q++[d]) := by
    intro a lo _ lt
    obtain rfl := lo.eq_of_length_le (by simp at lt; omega)
    exact MallocReach.noPublic ordinary
  have travel := OrdinaryTravel.noReturn gap (OrdinaryTravel.OutsideHeap.noCrossing h.closed)
  obtain ⟨fixed,k,history⟩ := h.history
  exact ⟨h.base,h.paid.travel _ travel,
    OrdinaryTravel.OutsideHeap.travel h.closed (List.prefix_append _ _) gap,fixed,k,history.travel _ travel⟩

abbrev PaidFacts (l : Launch) (R : List Decision → State image → Prop) (ds : List Decision)
    (ns : List Nat) (H : HeapState) (q : List Decision) (x : State image) : Prop :=
  R q x ∧ PaidSpan l ds ns H q

theorem RankFrame.withPayments {l R ds ns H} (frame : RankFrame l R) :
    RankFrame l (PaidFacts l R ds ns H) where
  safe h := frame.safe h.1
  kept h at_ ag run fn inst go :=
    ⟨frame.kept h.1 at_ ag run fn inst go,h.2.after at_ ag run fn _⟩
  observe h := frame.observe h.1
  network h := frame.network h.1
  reap h := frame.reap h.1

abbrev RankedAt {l : Launch} (R : List Decision → State image → Prop) (stop : KernelState → Prop)
    (ds : List Decision) (ns : List Nat) (H : HeapState) (t : Thread KernelData) (b : Nat) : Prop :=
  ∀ {q x}, RankCursor l (PaidFacts l R ds ns H) t q x → RankedSites l stop q x b

theorem RankFrame.span {l R stop ds ns H t u b n} (frame : RankFrame l R)
    (path : MapperSteps n t u) (finish : RankedAt (l:=l) R stop ds ns H u b) :
    RankedAt (l:=l) R stop ds ns H t (b+n) := fun point =>
  ⟨point.prependRank frame.withPayments path (fun h => (finish h).rank),
   point.prependSites frame.withPayments path (fun h => (finish h).sites)⟩

/-- Rank and index the null-store branch and the success branch using the
    first RET's native post on the same selected heap. -/
theorem Landing.rankedSites {l R stop p ds ns g H a v m w o rs J s bound label body next b}
    (landing : Landing a s o bound label body next)
    (frame : RankFrame l R) (tid : p.tid = l.tid) (out : CallOut p g H a v m w o rs J)
    (resources : ∀ {q y}, R q y → FaultExit.StoreInputs l b y)
    (finish : ∀ v' m', next v' m' → RankedAt (l:=l) R stop ds ns J (block label body v' m' s) b) :
    RankedAt (l:=l) R stop ds ns J (block (a.callLabel+1) a.resumeBody o.values o.store s) (b+bound) := by
  intro q x point
  refine ⟨landing.rank frame.withPayments tid out (fun h => resources h.1)
    (fun v' m' next {_ _} h => (finish v' m' next h).rank) point,?_⟩
  rcases landing with ⟨_,u,path,stuck⟩ | ⟨v',m',path,post⟩
  · apply RankCursor.prependSites frame.withPayments path _ point
    intro z y atStore
    obtain ⟨_,run,k,times,rfl⟩ := atStore.running
    have loc := Locality.cursor (running_relation atStore.agrees run).boundary stuck.name
    obtain ⟨_,eqn⟩ := stuck.store
    have task : CallsTaskEntry u.cursor.store l.tid := by rw [eqn,←tid]; exact out.task.of_tasks rfl rfl
    have fatal : Fatal u.cursor.store l.tid := by rw [eqn,←tid]; exact out.fatal.backing _
    have cursor := (stuck.storeCursor loc task fatal).shifted ⟨k,times,rfl⟩
    exact ((resources atStore.held.1).indexed (stop:=stop) atStore.state (frame.safe atStore.held.1)
      atStore.agrees run atStore.only cursor).sites
  · exact point.prependSites frame.withPayments path (fun h => (finish v' m' post h).sites)

end ProvableZdr.Llama2c.MapWeights
