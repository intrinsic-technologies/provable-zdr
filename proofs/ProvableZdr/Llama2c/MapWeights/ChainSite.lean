import ProvableZdr.Llama2c.MapWeights.ChainPoint
import ProvableZdr.Llama2c.MapWeights.DescriptorExpiry

namespace ProvableZdr.Llama2c.MapWeights
open X86Proofs X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Composition Concrete CallLegs Mallocng Img

/-- The ordinary call block, allocator and its first RET, followed by the
    native span on either branch of its returned pointer. -/
noncomputable def siteCost (bound budget : Nat) : Nat :=
  ((budget+bound)+(callsBudget image "malloc" (mallocSpec replyRule) 0+1))+16

theorem ChainFrame.site {l row p ds reserve} {F : CallerFrame l instrs (RowStop l .weights row)}
    {g H a v m after bound label body next s budget} (c : ChainFrame p ds F reserve)
    (room : reserve ≤ budget)
    (at_ : ∀ {k}, TimersExpired m k → SiteInputs p g H a v k after ∧
      SiteLanding p g H a v k bound label body next)
    (finish : ∀ e J v' m', next e J v' m' →
      ChainAt F ds ((g++[e]).map (fun e => e.alloc.bytes)) J (block label body v' m' s) budget) :
    ChainAt F ds (g.map (fun e => e.alloc.bytes)) H (block a.callLabel a.callBody v m s) (siteCost bound budget) := by
  apply c.malloc (Nat.le_trans room (Nat.le_add_right _ _))
  · intro k hist
    obtain ⟨site,_⟩ := at_ hist
    refine ⟨after,site,?_⟩
    intro w l ds entry start s t row b H₀
    exact @SiteInputs.toCut p g H a v k after w l ds entry start s t row b H₀ site c.ready
  · intro k w o rs J hist out
    apply c.landed room out ((at_ hist).2 s out)
    intro v' m' post
    simpa only [List.map_append,List.map_cons,List.map_nil] using
      finish ⟨a,word o.values 0,rs⟩ J v' m' post

end ProvableZdr.Llama2c.MapWeights
