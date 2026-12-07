import ProvableZdr.Llama2c.Main.Cleanup.TransformerReady
import ProvableZdr.Llama2c.Main.Cleanup.NativeEntry
import ProvableZdr.Llama2c.Main.Cleanup.RowSuffix
import ProvableZdr.Llama2c.CallLegs.Contract
import ProvableZdr.Llama2c.Pipe.Device
import ProvableZdr.Llama2c.Free.Transformer

namespace ProvableZdr.Llama2c.Main.Cleanup.Transformer
open X86 X86Proofs X86Proofs.VM LinuxUser LinuxUser.Machine LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Composition.Concrete Composition.CallLegs Llama2c.RunState

noncomputable def entryVM (l : Launch) (row : List Decision) : State Img.image :=
  let s := atPrefix l row
  launchThread Img.image s l.tid (some (Cleanup.after .transformer ⟨argsOf (ThreadContext.capture s),s.external⟩))

/-- The same decision-indexed destructor walk gives the native admission and
    every intermediate site's heap and exit observations. -/
theorem rowOfSuffix (l : Launch) (bound : Nat)
    (walk : ∀ row H, (Ladder.trace P l.initial row).ending=.exhausted →
      CutState l .freeTransformer row H → Here carry l .freeTransformer (atPrefix l row) →
      RowSuffix l .freeTransformer (atPrefix l row) bound row (entryVM l row)) :
    NativeCallAt carry l .freeTransformer ∧ SiteInterval l .freeTransformer (some .transformerFreed) := by
  constructor
  · refine ⟨Img.instrs,true,Free.Transformer.spec,0,bound,Free.Transformer.contract,?_⟩
    intro s reached _
    obtain ⟨row,H,ex,rfl,cut⟩ := reached.2.1
    let s := atPrefix l row
    let p := planAt l row H
    let x := entryVM l row
    let w : RowWalk l .freeTransformer s Img.instrs (fun _ y => WalkAt l .freeTransformer s bound y) := WalkAt.walk
    have section_ := walk row H ex cut reached
    obtain ⟨ag,active,only⟩ := Cleanup.nativeEntry .transformer reached
    refine ⟨Admission.ofAnnotated p p.outer.args (LegPlans.Site.freeTransformer.frames []) (Nat.le_refl _)
      (admits reached.1 cut) only (rowFrame row (Pipe.device l) w) (Nat.le_refl _)
      x rfl (rowHeldEntry (I:=fun _ y => WalkAt l .freeTransformer s bound y) ex rfl section_.walk)
      ag ?_ section_.expiry.toCut⟩
    intro t ent
    have entered := (Cleanup.linkedCallee .transformer p.outer).1
    cases Option.some.inj (entered.symm.trans ent)
    exact active
  · apply SitesFrom.interval
    rintro row ⟨here,H,cut⟩ ex
    exact (walk row H ex cut here).sites

end ProvableZdr.Llama2c.Main.Cleanup.Transformer
