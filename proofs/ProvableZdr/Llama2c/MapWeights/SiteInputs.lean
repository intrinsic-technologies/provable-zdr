import ProvableZdr.Llama2c.MapWeights.Live

namespace ProvableZdr.Llama2c.MapWeights
open LinuxUser Mallocng

/-- Native admission at a particular mapper call block, before it pushes the return word. -/
structure SiteInputs (p : Plan) (g : List Grant) (H : HeapState) (a : Allocation)
    (v : Regs) (m : KernelData) (after : List Allocation) : Prop where
  live : Live p g H m
  room : a.Room v m
  request : a.ReleaseSize v
  pieces : ∀ x∈a.writes v++[(word v 4-8,8)], Piece p g x
  sp : word v 4=p.outer.rsp-136
  fs : word v 53=p.tp
  df : v[22].get 1=0
  order : g.map Grant.alloc ++ a :: after = Allocation.all

end ProvableZdr.Llama2c.MapWeights
