import ProvableZdr.Llama2c.RunState.Machine.GuardFinish
import ProvableZdr.Llama2c.RunState.Machine.NativeEntry
import ProvableZdr.Llama2c.CallLegs.AnnotatedCall

namespace ProvableZdr.Llama2c.RunState.Machine
open X86Proofs X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Img Spec Composition Composition.Concrete Composition.CallLegs Mallocng Llama2c.Main Llama2c.Main.Cleanup

/-- The constructor's context uses the model and tokenizer of the same
    launch. Its message writer resolves descriptor 2 through the pipe. -/
def stateSession (l : Launch) : Musl.Stdio.Session :=
  ⟨l.initial,default,l.ports.model,l.ports.tokenizer,l.sys,l.user,[]⟩

/-- Compose the native constructor and its decision-indexed heap walk. The
    same physical suffix supplies the native admission and the site interval. -/
theorem rowOfMessage {l price cost} (device : PipeDevice l)
    (writer : ∀ row H, CutState l .state row H →
      Entry (callerAt l (atPrefix l row) H (stateSession l)) →
      Machine.MessageWriter (callerAt l (atPrefix l row) H (stateSession l)) price)
    (message : MessageSuffix l cost) :
    NativeCallAt carry l .state ∧ SiteInterval l .state (some .transformerBack) := by
  let ending := max cost (armedCount l.initial.external)+(53+armedCount l.initial.external)
  let bound := chainCost l ending Field.all.length+(10+armedCount l.initial.external)
  have section_ {row H} (ex : (Ladder.trace P l.initial row).ending=.exhausted)
      (cut : CutState l .state row H) (here : Here carry l .state (atPrefix l row)) :
      RowSuffix l .state (atPrefix l row) bound row
        (launchThread image (atPrefix l row) l.tid (some (entryThread (atPrefix l row)))) := by
    have entry := (admits cut (stateSession l) here.1.1.current here.1.2.1).1
    exact sixteenFields cut ex here device (stateSession l) (guardSuffix here cut entry message)
  constructor
  · refine ⟨instrs,true,spec price,0,bound,linkedNative price,?_⟩
    intro s here _
    obtain ⟨row,H,ex,rfl,cut⟩ := here.2.1
    let s := atPrefix l row
    let p := callerAt l s H (stateSession l)
    let x := launchThread image s l.tid (some (entryThread s))
    have tail := section_ ex cut here
    obtain ⟨entry,room⟩ := admits cut (stateSession l) here.1.1.current here.1.2.1
    obtain ⟨ag,run,only⟩ := machineEntry here
    let w : RowWalk l .state s instrs (fun _ y => WalkAt l .state s bound y) := WalkAt.walk
    refine ⟨Admission.ofAnnotated (S:=spec price) p p.call.args (LegPlans.Site.transformer.frames []) (Nat.le_refl _)
      ⟨⟨rfl,rfl⟩,entry,room,messageAtCut cut entry (writer row H cut entry)⟩ only
      (rowFrame row device w) (Nat.le_refl _) x rfl
      (rowHeldEntry (I:=fun _ y => WalkAt l .state s bound y) ex rfl tail.walk)
      ag ?_ tail.expiry.toCut⟩
    intro t ent
    cases Option.some.inj ((RunState.enter p.call (LegPlans.Site.transformer.frames [])).symm.trans ent)
    exact run
  · apply SitesFrom.interval
    rintro row ⟨here,H,cut⟩ ex
    exact (section_ ex cut here).sites

end ProvableZdr.Llama2c.RunState.Machine
