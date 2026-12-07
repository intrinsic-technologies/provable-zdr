import ProvableZdr.Llama2c.Main.Cleanup.UnmapWalk

namespace ProvableZdr.Llama2c.Main.Cleanup.Transformer
open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Composition.Concrete Composition.CallLegs Mallocng Llama2c.RunState

set_option maxRecDepth 14000

/-- The remaining physical interval starts at musl's close entry, after the
    fd-3 guard and CALL have set RDI, pushed the return word and selected
    the model description. Its first matching RET enters block 15. -/
def DescriptorBody (l : Launch) (cost : Nat) : Prop :=
  ∀ {row H before entry x J t} {v : Regs} {m : KernelData} {rs reserve},
    let c : Call := ⟨v,m⟩
    CutState l .freeTransformer row H → At l .freeTransformer (atPrefix l row) →
    ReleaseLedger l row before J → BlockPrefix l before entry x →
    (Close.spec Img.code).pre (v,m) v x.machine.external →
    Thread.enterFn Img.image "close" v x.machine.external (Free.Action.fd.frames finalReturn.frames)=some t →
    c.ret=Free.Action.fd.pc → word v 7=3 → Musl.Stdio.DescriptorIs m 3 (.file l.ports.model) →
    Agrees Img.instrs.lifting x → Running x l.tid t → OnlyTask x.machine l.tid →
    (∀ o seen, (Close.spec Img.code).post (v,m) o seen → (planAt l row H).holds 15 o.values o.store J (rs++seen)) →
    OuterSuffix l row H 15 reserve → RowSuffix l .freeTransformer (atPrefix l row) (reserve+cost) entry x

theorem descriptorWalk {l row H cost reserve} (body : DescriptorBody l cost) (cut : CutState l .freeTransformer row H)
    (at_ : At l .freeTransformer (atPrefix l row)) (next : OuterSuffix l row H 15 reserve) :
    OuterSuffix l row H 13 (reserve+(cost+guardCost l .fd)) := by
  intro now x J v m rs ledger span ag run only held
  let s := atPrefix l row
  let base := reg s .rsp+8
  let d := mainCall s
  let p := planAt l row H
  obtain ⟨res,built⟩ := (show Resources l s base ∧ Cleanup.Transformer l H s base from cut.extra)
  have old : AfterWeights l s base d H 13 v m J := held
  rw [←Nat.add_assoc]
  apply guardSpan cut .fd ledger span ag run only old.retained old.bank List.mem_cons_self
    (fun r hr => (spillsClear res built.mapping (List.mem_cons_of_mem _ hr)).2)
  intro before entry y z w u t prior path moved bank test call site enter mem agree active one
  have nowHeld : p.holds 13 v u J rs := (show AfterWeights l s base d H 13 v u J from ⟨moved,bank,old.allocs⟩)
  have optional := (readyAt at_ cut).action .fd _ _ _ _ nowHeld
  have obj : word d.args 7=base+80 := (mainObject s).trans (atEntry cut).1
  have taken := (guardFields .fd built moved List.mem_cons_self bank obj).2.2
  obtain ⟨c,same,_,pre,after_⟩ := (optional.use w test taken).2.2 z call
  obtain ⟨v',k⟩ := c
  change (⟨v',k⟩ : Call)=⟨z,Free.Action.fd.pushed w u⟩ at same
  cases same
  apply body (rs:=rs) cut at_ prior path (mem ▸ pre) enter site.ret site.ptr (site.before.checkpoint rfl) agree active one _ next
  exact fun o seen h => (after_ o seen h).2 J rfl

noncomputable def destructorCost (l : Launch) (closeCost : Nat) :=
  nestedReserve l+(closeCost+guardCost l .fd)+mappingCost l+classifierCost l+iterationCost l*9

/-- Compose all 26 frees and both wrapper guards. The sole remaining
    interval supplied here is the physical fd-3 close itself. -/
theorem rowWithDescriptor (l : Launch) {cost : Nat} (body : DescriptorBody l cost) :
    NativeCallAt carry l .freeTransformer ∧ SiteInterval l .freeTransformer (some .transformerFreed) := by
  apply rowOfSuffix l (destructorCost l cost)
  intro row H ex cut here
  have last : OuterSuffix l row H 13 (nestedReserve l+(cost+guardCost l .fd)) := descriptorWalk body cut here.1 (afterDescriptor cut here.1)
  have plan : OuterSuffix l row H 0 (destructorCost l cost) := weightWalk cut here.1 (classifierWalk cut here.1 (mappingWalk cut here.1 last))
  obtain ⟨ag,run,only⟩ := Cleanup.nativeEntry .transformer here
  exact plan (rs:=[]) (ReleaseLedger.start cut) (freshBlock ex rfl ag run here.1.2.2 here.2.2.1 cut.kernel rfl)
    ag run only (readyAt here.1 cut).entry

end ProvableZdr.Llama2c.Main.Cleanup.Transformer
