import ProvableZdr.Llama2c.MapWeights.PageBound
import ProvableZdr.Llama2c.MapWeights.ClassifierSite

namespace ProvableZdr.Llama2c.MapWeights
open LinuxUser Mallocng Composition Concrete Llama2c.Calls

private theorem extendOrdinary {J K ns k} (after_ : Budget.Ordinary J K ns k)
    {I prev} (before : Budget.Ordinary I J prev 0) : Budget.Ordinary I K (ns++prev) k := by
  induction after_ with
  | nil => exact before
  | fixed _ charge ih => exact .fixed ih charge
  | encode _ charge ih => exact .encode ih charge
  | free _ charge ih => exact .free ih charge

theorem FinalAt.backBudget {l p g C o J} (f : FinalAt p g C o J)
    (initial : BudgetAt l .weights p.initial) : BudgetAt l .weightsBack J := by
  have charges := f.live.charges
  rw [f.grants,allocationBytes_eq_weights] at charges
  change Budget.Ordinary (firstHeap l) J ([1264]++Concrete.weights).reverse 0
  rw [List.reverse_append]
  exact extendOrdinary charges initial

theorem FinalAt.initialized {p g C o J} (f : FinalAt p g C o J) (r : Ready p) :
    J.ctx.initDone ≠ 0 := by
  cases g with
  | nil => have impossible := f.grants; contradiction
  | cons e rest => exact initOfAlloc f.live.heap.inv (f.live.owns r (List.mem_cons_self ..))

end ProvableZdr.Llama2c.MapWeights
