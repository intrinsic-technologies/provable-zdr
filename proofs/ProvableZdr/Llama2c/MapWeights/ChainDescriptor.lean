import ProvableZdr.Llama2c.MapWeights.ChainReturn
import ProvableZdr.Llama2c.MapWeights.Satisfies

namespace ProvableZdr.Llama2c.MapWeights
open X86Proofs X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Composition Concrete CallLegs Mallocng Img Img.Fn.memory_map_weights

/-- Seven layer tables, then the unshared classifier branch and its return. -/
noncomputable def descriptorCost (reserve : Nat) : Nat :=
  [245,240,240,240,240,240,240].foldr siteCost (siteCost 5 (reserve+10) + 6)

theorem ChainFrame.descriptors {l row p ds reserve}
    {F : CallerFrame l instrs (RowStop l .weights row)} {caller tok emb H v m}
    (c : ChainFrame p ds F reserve) (saved : p.outer.ret = 0x4020d8)
    (at8 : AtQuery p tok emb H v m)
    (finish : ∀ qd kd vd ad gd dd ud cd, MapperReturned p F ds caller reserve
      [tok,emb,qd,kd,vd,ad,gd,dd,ud,cd] (FinalC p tok emb qd kd vd ad gd dd ud cd)) :
    ChainAt F ds ([tok,emb].map (fun e => e.alloc.bytes)) H
      (block 8 (b8 π) v m (Llama2c.ReadCheckpoint.frames 22 0x4020d8 caller)) (descriptorCost reserve) := by
  dsimp only [descriptorCost,List.foldr]
  apply c.site (by simp only [siteCost]; omega) (fun hist => (at8.afterTimers hist).siteAndLanding c.ready)
  intro qd _ _ _ at12
  apply c.site (by simp only [siteCost]; omega) (fun hist => (at12.afterTimers hist).siteAndLanding c.ready)
  intro kd _ _ _ at15
  apply c.site (by simp only [siteCost]; omega) (fun hist => (at15.afterTimers hist).siteAndLanding c.ready)
  intro vd _ _ _ at18
  apply c.site (by simp only [siteCost]; omega) (fun hist => (at18.afterTimers hist).siteAndLanding c.ready)
  intro ad _ _ _ at21
  apply c.site (by simp only [siteCost]; omega) (fun hist => (at21.afterTimers hist).siteAndLanding c.ready)
  intro gd _ _ _ at24
  apply c.site (by simp only [siteCost]; omega) (fun hist => (at24.afterTimers hist).siteAndLanding c.ready)
  intro dd _ _ _ at27
  apply c.site (by simp only [siteCost]; omega) (fun hist => (at27.afterTimers hist).siteAndLanding c.ready)
  intro ud _ _ _ at30
  obtain ⟨w,branch,site⟩ := at30.classifier c.ready (Llama2c.ReadCheckpoint.frames 22 0x4020d8 caller)
  apply c.span (by simp only [siteCost]; omega) branch
  apply c.site (by omega) (fun hist => (site.afterTimers hist).siteAndLanding c.ready
    (fun _ h => h.1.1.1.1.1.1.1.1.1.1.1.1.1.saves))
  intro cd _ _ _ epilogue
  exact c.epilogue (Nat.le_refl _) saved epilogue (finish qd kd vd ad gd dd ud cd)

end ProvableZdr.Llama2c.MapWeights
