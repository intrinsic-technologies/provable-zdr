import ProvableZdr.Mallocng.ScratchDepth.Interior.Entered
import ProvableZdr.Mallocng.ScratchDepth.Interior.DeadEntry

namespace ProvableZdr.Mallocng.ScratchDepth.Interior
open X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM

/-- The actual cursor at the first instruction is the result of entering
    the registered block with its current arguments and store. -/
theorem entered_at_zero {img : Image KernelData} {G : Image.Instrs engineMachine img}
    {root t s} (active : ThreadAt G root t s) (zero : t.index = 0) :
    ∃ args, Thread.enter img t.fn t.label args t.cursor.store t.stack = some t := by
  obtain ⟨fn,label,index,@⟨size,scope,body,k⟩,stack⟩ := t
  change index = 0 at zero
  subst index
  obtain ⟨e,found,⟨whole,block⟩,is,_,pos,atBody,_⟩ := active
  change ((G.fn fn e found).instrs label).drop 0 = ⟨size,is⟩ at pos
  rw [InstrsOn.drop_zero] at pos
  have sizes : Reg.count = size := congrArg Sigma.fst pos
  subst size
  have same := eq_of_heq (Sigma.mk.inj pos).2
  have linked := ((G.fn fn e found).block label whole block).block
  change body = is.block at atBody
  obtain rfl : body = whole := atBody.trans ((congrArg InstrsOn.block same).symm.trans linked)
  exact ⟨scope,Thread.enter_of_blocks (Image.func_of_entry found) block scope k stack⟩

/-- For a member function its table classifies every statically reachable
    block as live-RSP, `DeadRspNeutral`, `EpilogueFpBlock`, or `DeadBlock`. -/
def Classifies {img : Image KernelData} {G : Image.Instrs engineMachine img} (layout : AllocatorLayout G) : Prop :=
  ∀ f e (found : img.entry f = some e) b, layout.member f → layout.reach f b → (e.func.blocks b).isSome = true →
    (4,4) ∈ ((G.fn f e found).instrs b).map ∨
    layout.isNeutral f b ∨
    (∃ fpOff fpDelta, layout.isEpilogue f b fpOff fpDelta) ∨
    DeadBlock e.func b

/-- A returning invocation rules out every `DeadBlock` (at any instruction
    index, including cuts, multi-op blocks, conditional branches, switches,
    and cycles) and supplies `BlockAllowed` for every reachable member block. -/
theorem permits_of_walk {img : Image KernelData} {G : Image.Instrs engineMachine img} {layout : AllocatorLayout G}
    (classifies : Classifies layout) {root t s} (active : ThreadAt G root t s)
    {α : Type} {tid obs keep} {Q : List α → Thread KernelData → Prop}
    (returns : ∀ acc u, Q acc u → ∃ stack o, ReturnThread img stack o u)
    {n acc} (walk : CallSteps G.lifting tid obs keep Q n acc t) : Permits layout t := by
  intro member reach e found
  have atCursor := active
  obtain ⟨e',found',⟨body,registered⟩,_⟩ := active
  have same := Option.some.inj (found'.symm.trans found)
  subst e'
  refine ⟨fun dead => dead.noWalk_of_threadAt atCursor found returns walk, ?_⟩
  rcases classifies _ e found t.label member reach (by rw [registered]; rfl) with live | neut | ep | dead
  · exact .inl live
  · exact .inr (.inl neut)
  · exact .inr (.inr ep)
  · exact (dead.noWalk_of_threadAt atCursor found returns walk).elim

end ProvableZdr.Mallocng.ScratchDepth.Interior
