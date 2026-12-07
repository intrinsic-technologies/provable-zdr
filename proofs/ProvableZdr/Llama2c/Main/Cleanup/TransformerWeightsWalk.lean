import ProvableZdr.Llama2c.Main.Cleanup.TransformerGuardSpan
import ProvableZdr.Llama2c.Main.Cleanup.TransformerRow

namespace ProvableZdr.Llama2c.Main.Cleanup.Transformer
open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Composition.Concrete Composition.CallLegs Mallocng Llama2c.RunState

set_option maxRecDepth 16000

/-- A suffix starting at one of the outer destructor's physical blocks. -/
def OuterSuffix (l : Launch) (row : List Decision) (H : HeapState) (b reserve : Nat) :=
  ∀ {now x J v m rs}, ReleaseLedger l row now J → BlockPrefix l now now x →
    Agrees Img.instrs.lifting x → Running x l.tid (Free.Owner.transformer.block b v m finalReturn.frames) →
    OnlyTask x.machine l.tid → (planAt l row H).holds b v m J rs →
    RowSuffix l .freeTransformer (atPrefix l row) reserve now x

theorem afterDescriptor {l row H} (cut : CutState l .freeTransformer row H) (at_ : At l .freeTransformer (atPrefix l row)) :
    OuterSuffix l row H 15 (nestedReserve l) := fun paid span agree run one held =>
  nestedWalk cut at_ paid span agree run one held

noncomputable def classifierCost (l : Launch) := freeCost+1+armedCount l.initial.external+guardCost l .classifier

/-- Follow the separately-owned classifier branch. Its actual free returns
    into the checkpoint-mapping guard with the tenth allocation removed. -/
theorem classifierWalk {l row H reserve} (cut : CutState l .freeTransformer row H)
    (at_ : At l .freeTransformer (atPrefix l row)) (next : OuterSuffix l row H 11 reserve) :
    OuterSuffix l row H 9 (reserve+classifierCost l) := by
  intro now x J v m rs ledger span ag run only held
  let s := atPrefix l row
  let base := reg s .rsp+8
  let d := mainCall s
  let p := planAt l row H
  let keep := freeKeep s.external base
  obtain ⟨res,built⟩ := (show Resources l s base ∧ Cleanup.Transformer l H s base from cut.extra)
  have old : OrdinalAt l s base keep H.dataPages true d p.fields H 9 v m J := held
  have main : (base,976)∈keep := List.mem_cons_of_mem _ List.mem_cons_self
  rw [classifierCost,←Nat.add_assoc]
  apply guardSpan cut .classifier ledger span ag run only old.retained old.bank main
    (fun r hr => (spillsClear res built.mapping hr).2)
  intro before entry y z w u t prior path moved bank test call site enter mem agree active one
  have nowHeld : p.holds 9 v u J rs := (show OrdinalAt l s base keep H.dataPages true d p.fields H 9 v u J from
    ⟨moved,bank,old.balance⟩)
  have optional := (readyAt at_ cut).action .classifier _ _ _ _ nowHeld
  have obj : word d.args 7=base+80 := (mainObject s).trans (atEntry cut).1
  have taken := (guardFields .classifier built moved main bank obj).2.2
  obtain ⟨c,same,env,pre,after_⟩ := (optional.use w test taken).2.2 z call
  change c.call=⟨z,Free.Action.classifier.pushed w u⟩ at same
  have values : c.call.args=z := congrArg Call.args same
  have native : (freeSpec replyRule).pre c c.call.args y.machine.external := by rw [values,mem]; exact pre
  let resume := ReleaseSite.classifier.innerReturn finalReturn.frames
  have enters : Thread.enterFn Img.image "free" c.call.args y.machine.external resume.frames=some t := values ▸ enter
  have word_ : c.call.ret=resume.pc := same ▸ site.ret
  have depth : c.call.rsp=base+968-992 := (congrArg Call.rsp same).trans (site.sp.trans (show base-24=base+968-992 by bv_omega))
  have arrival := prior.arriveFree cut path native enters agree active env.2 env.1 word_ (offset:=992) (by decide) depth
  apply prependFree resume arrival native enters agree active one (nativeBudget native enters active one)
  intro q i back o replies K finish _ _ ex state agree' returned alone safe pipe heap receipts budget trace hp removed kept
  have post : Free.Action.classifier.spec.post c o replies := ⟨trace,K,hp,env.1 ▸ removed,kept⟩
  have afterK := (after_ o replies post).2 K ⟨hp,env.1 ▸ removed,kept⟩
  have survivor : AfterWeights l s base d H 11 o.values o.store K := afterK
  exact next (rs:=rs++replies) ⟨heap,receipts,budget⟩
    (freshBlock ex state agree' returned safe pipe survivor.retained.kernel rfl) agree' returned alone afterK

/-- Reach the three outer actions via all nine mandatory weight releases. -/
theorem weightWalk {l row H reserve} (cut : CutState l .freeTransformer row H)
    (at_ : At l .freeTransformer (atPrefix l row)) (guard : OuterSuffix l row H 9 reserve) :
    OuterSuffix l row H 0 (reserve+iterationCost l*9) := by
  intro now x J v m rs ledger prefix_ agree running only held
  let s := atPrefix l row
  let base := reg s .rsp+8
  let d := mainCall s
  let p := planAt l row H
  have pos : d.rsp=base-8 := (mainStack s).trans (BitVec.add_sub_cancel _ _).symm
  apply ordinalFold (k:=.transformer) (p:=p.toPlan) (s:=s) (keep:=freeKeep s.external base)
    (pages:=H.dataPages) (fd:=true) cut rfl (readyAt at_ cut).toPrefixReady finalReturn.frames pos rfl _ guard
    9 (i:=0) rfl ledger prefix_ agree running only held
  intro i hi v m K rs
  change i≤9 at hi
  simp only [p,planAt,destructorPlan,ite_eq_left hi]
  rfl

end ProvableZdr.Llama2c.Main.Cleanup.Transformer
