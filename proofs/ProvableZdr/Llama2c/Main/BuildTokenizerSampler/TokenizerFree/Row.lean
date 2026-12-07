import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.TokenizerFree.Loop
import ProvableZdr.Llama2c.BuildTokenizer.FreeContract
import ProvableZdr.Llama2c.CallLegs.Contract
import ProvableZdr.Llama2c.Pipe.Device

namespace ProvableZdr.Llama2c.Main.BuildTokenizerSampler.TokenizerFree
open X86 X86Proofs X86Proofs.Lift X86Proofs.CFG X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Composition.Concrete Composition.CallLegs Mallocng Mallocng.ScratchDepth.Interior Llama2c.BuildTokenizer Cleanup

def cost (l : Launch) (n : Nat) := tableCost l n+32000*pieceCost l n+ordinaryCost l 3+ordinaryCost l 7

private theorem entryGame {l row p x I t idx n} (cut : CutState l .freeTokenizer row I)
    (ready : Free.Ready (plan l row I t idx))
    (limit : CallsBudgetAt Img.image "free" (freeSpec replyRule) 0 n)
    (at_ : AtCursor l row p I (Cleanup.after .tokenizer (callAt (atPrefix l row))) x) :
    RowSuffix l .freeTokenizer (atPrefix l row) (cost l n) p x := by
  let c := callAt (atPrefix l row)
  obtain ⟨v,w,first,second,zero,obj,sp,held⟩ := Free.enterBlocks c sortedReturn.frames ready.entry
  have bank : Free.RegsAt (plan l row I t idx) w := .ofEntry ready.df sp obj held
  apply blockSpan (bound:=7) cut.closed rfl first (by decide) _ p x at_
  intro p' y step
  apply blockSpan (bound:=3) cut.closed rfl second (by decide) _ p' y step
  intro finish z reached
  exact pieces cut ready limit 32000 (i:=0) (by decide) rfl bank ready.initial zero reached

/-- The actual row entry selects the destructor plan and caller VM. One
physical continuation discharges both the native admission and the sites. -/
private theorem admitted {l row I n} (cut : CutState l .freeTokenizer row I)
    (here : Here carry l .freeTokenizer (atPrefix l row))
    (ex : (Ladder.trace P l.initial row).ending=.exhausted)
    (limit : CallsBudgetAt Img.image "free" (freeSpec replyRule) 0 n) :
    Nonempty (Admission carry l .freeTokenizer Img.instrs "free_tokenizer" Free.spec 0 (cost l n) (atPrefix l row)) ∧
      SitesFrom l .tokenizerFreed row := by
  let s := atPrefix l row
  let c := callAt s
  let u := Cleanup.after .tokenizer c
  let x := launchThread Img.image s l.tid (some u)
  obtain ⟨t,idx,ready⟩ := admission cut here.1
  obtain ⟨ag,runs,alone⟩ := Cleanup.nativeEntry .tokenizer here
  obtain ⟨⟨_,built,_⟩,_⟩ := (show FreeTokenizerSlot l I s from cut.extra)
  have point : Point l row row I x := ⟨ex,rfl,.start cut,here.1.2.2,here.2.2.1,.start cut.kernel built.descriptor⟩
  have at_ : AtCursor l row row I u x := ⟨point,ag,alone,u,runs,.start _⟩
  have game := entryGame cut ready limit at_
  let span := WalkAt.walk (l:=l) (site:=.freeTokenizer) (outer:=s) (b:=cost l n)
  let F := rowFrame row (Pipe.device l) span
  have initial : F.holds x := rowHeldEntry ex (show atPrefix l row=x.machine from rfl) game.walk
  refine ⟨⟨Admission.ofAnnotated (plan l row I t idx) c.args sortedReturn.frames (Nat.le_refl _)
    ⟨⟨rfl,rfl⟩,ready⟩ alone F (Nat.le_refl _) x rfl initial ag ?_ game.expiry.toCut⟩,game.sites⟩
  intro other enter
  have linked := (Cleanup.linkedCallee .tokenizer c).1
  cases Option.some.inj (linked.symm.trans enter)
  exact runs

theorem tokenizerFreeAndSites (l : Launch) :
    NativeCallAt carry l .freeTokenizer ∧ SiteInterval l .freeTokenizer (some .tokenizerFreed) := by
  obtain ⟨n,limit⟩ := public_free_satisfies replyRule 0
  constructor
  · refine ⟨Img.instrs,true,Free.spec,0,cost l n,Free.contract,?_⟩
    intro s here _
    obtain ⟨row,I,ex,rfl,cut⟩ := here.2.1
    exact (admitted cut here ex limit).1
  · apply SitesFrom.interval
    rintro row ⟨here,I,cut⟩ ex
    exact (admitted cut here ex limit).2

theorem tokenizerFree (l : Launch) : NativeCallAt carry l .freeTokenizer := (tokenizerFreeAndSites l).1

theorem tokenizerFreeSites (l : Launch) : SiteInterval l .freeTokenizer (some .tokenizerFreed) := (tokenizerFreeAndSites l).2

end ProvableZdr.Llama2c.Main.BuildTokenizerSampler.TokenizerFree
