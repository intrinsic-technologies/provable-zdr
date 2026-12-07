import ProvableZdr.Llama2c.MapWeights.Satisfies
import ProvableZdr.Mallocng.Public.Contract
import ProvableZdr.Llama2c.CallLegs.AnnotatedSites

namespace ProvableZdr.Llama2c.MapWeights
open X86Proofs X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Concrete CallLegs Mallocng

/-- Use the mapper's native contract and the same indexed physical walk for
    both the returning row and its interval of heap and exit sites. -/
theorem rowOfIndexedWalk {l : Launch} (cap : Nat)
    (walk : ∀ ds H, (cut : CutState l .weights ds H) →
      Here carry l .weights (atPrefix l ds) → (Ladder.trace P l.initial ds).ending = .exhausted →
      ∃ (p : Plan) (stack : Frames) (F : CallerFrame l Img.instrs (RowStop l .weights (atPrefix l ds)))
        (x : State Img.image), p.outer.mem = (atPrefix l ds).external ∧ Ready p ∧
        TaskAlone (atPrefix l ds).external l.tid ∧ F.expiryBudget ≤ cap ∧ x.machine = atPrefix l ds ∧
        F.holds x ∧ Agrees Img.instrs.lifting x ∧
        (∀ t, Thread.enterFn Img.image "memory_map_weights" p.outer.args (atPrefix l ds).external stack = some t →
          Running x l.tid t) ∧ IndexedToCut l .weightsBack (RowStop l .weights (atPrefix l ds)) ds x.machine cap) :
    NativeCallAt carry l .weights ∧ SiteInterval l .weights (some .weightsBack) := by
  constructor
  · refine ⟨Img.instrs,true,spec,0,cap,contract (Malloc.Public.malloc_satisfies _),?_⟩
    intro s here _
    obtain ⟨ds,H,ex,rfl,cut⟩ := here.2.1
    obtain ⟨p,stack,F,x,mem,ready,alone,room,state,held,agree,enter,done_⟩ := walk ds H cut here ex
    exact ⟨Admission.ofAnnotated p p.outer.args stack (Nat.zero_le _) ⟨⟨rfl,mem.symm⟩,ready⟩
      alone F room x state held agree enter done_.game⟩
  · apply SitesFrom.interval
    rintro ds ⟨here,H,cut⟩ ex
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,done_⟩ := walk ds H cut here ex
    exact done_.sites

end ProvableZdr.Llama2c.MapWeights
