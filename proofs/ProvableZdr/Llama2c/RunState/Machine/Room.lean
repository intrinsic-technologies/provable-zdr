import ProvableZdr.Llama2c.Game.Carry
import ProvableZdr.Llama2c.Launch.Foreign.Segments
import ProvableZdr.Llama2c.Main.Startup.RunStateRoom

namespace ProvableZdr.Llama2c.RunState.Machine
open LinuxUser LinuxUserProofs Mallocng Composition Composition.Concrete
open Llama2c.Main.Startup Constructor

/-- Reserve all sixteen products from the data limit of the process at the state cut.
    The FILE and the ten mapper allocations have already charged this same heap. -/
theorem roomAtCut {l ds H} (cut : CutState l .state ds H) :
    DataRoom (atPrefix l ds).external H (runStateRemaining 1) := by
  intro proc lim current selected
  have soft := cut.kernel.dataLimit.soft current selected
  change 5368709120 ≤ lim.soft.toNat at soft
  have already : Budget.Ordinary (firstHeap l) H ([1264] ++ weights).reverse 0 := cut.budget
  have pages := already.allowance
  change H.dataPages ≤ 0 + (([1264] ++ weights).reverse.map Budget.need).sum + 24 * 0 at pages
  have reserve : 3 + (([1264] ++ weights).reverse.map Budget.need).sum + runStateRemaining 1
      ≤ 5368709120 / 4096 := by decide +kernel
  have image : (firstHeap l).dataBase ≤ 3 := Launch.Foreign.dataPagesAtLaunch l.ok.loaded
  have base : H.dataBase ≤ 3 := cut.heap.base ▸ image
  change H.dataBase + H.dataPages + _ ≤ lim.soft.toNat / 4096
  omega

/-- Composition.At each reached entry the pending product fits even when previous null results
    consumed allocator metadata. -/
theorem sitesRoomAtCut {l ds H} (cut : CutState l .state ds H) {p : Caller}
    (store : p.call.mem = (atPrefix l ds).external) (initial : p.initial = H) :
    SiteRoom p := by
  apply runStateSiteRoom (tail := 0)
  simpa only [store, initial, Nat.add_zero] using roomAtCut cut

/-- Every actual calloc result charges its own product, in execution order. -/
theorem reachedBudget {p k v m H grants first requests encodes}
    (walk : Reached p k v m H grants) (before : Budget.Ordinary first p.initial requests encodes) :
    Budget.Ordinary first H ((grants.map (fun g => g.field.bytes)).reverse ++ requests) encodes := by
  induction walk with
  | start => exact before
  | @returned v w m H g f previous site args pre out replies next trace post kept allocs access ih =>
    have product : payload w = some f.bytes := by
      unfold payload
      rw [args.count, args.size]
      cases f <;> rfl
    have charge := post.charge
    rw [product] at charge
    simpa only [List.map_append, List.map_cons, List.map_nil, List.reverse_append,
      List.reverse_cons, List.reverse_nil, List.nil_append, List.append_assoc,
      List.singleton_append,List.cons_append] using Budget.Ordinary.fixed ih charge

theorem budgetAtReturn {l ds initial p k v m H grants} (cut : CutState l .state ds initial)
    (same : p.initial = initial) (walk : Reached p k v m H grants)
    (order : grants.map Grant.field = Field.all) : BudgetAt l .transformerBack H := by
  have before : Budget.Ordinary (firstHeap l) p.initial ([1264] ++ weights).reverse 0 :=
    same ▸ cut.budget
  have paid := reachedBudget walk before
  have requests : grants.map (fun g => g.field.bytes) = stateFields := by
    change grants.map (Field.bytes ∘ Grant.field) = _
    rw [← List.map_map, order]
    exact Field.requests
  simpa only [BudgetAt, throughState, List.reverse_append, requests, List.append_assoc] using paid

end ProvableZdr.Llama2c.RunState.Machine
