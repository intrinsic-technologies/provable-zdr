import ProvableZdr.Llama2c.Main.BuildTransformer.TransformerHandoff
import ProvableZdr.Llama2c.Main.BuildTransformer.TransformerWalk
import ProvableZdr.Llama2c.Main.BuildTransformer.TransformerSites
import ProvableZdr.Llama2c.Main.BuildTransformer.ReturnBlock
import LinuxUserProofs.VM.AllocationCursor

namespace ProvableZdr.Llama2c.Composition.TransformerEnter

open X86 X86Proofs X86Proofs.VM LinuxUser LinuxUser.Machine LinuxUserProofs LinuxUserProofs.VM
open ProvableZdr.Llama2c Concrete CallLegs Spec Llama2c.Main

set_option maxRecDepth 16000
set_option maxHeartbeats 1400000

abbrev view (s : KernelState) (m : KernelData) : KernelState := {s with external := m}

/-- Timers may fire between any two instructions. The replay store applies
    those expiries to the parsed cut before evaluating the same instructions. -/
structure Cursor (l : Launch) (ds turns : List Decision) (x : State Img.image)
    (j : Nat) (t : Thread KernelData) (m : KernelData) : Prop where
  exhausted : OutsidePrefix l ds turns
  state : atPrefix l (ds++turns) = x.machine
  history : ReturnStores (atPrefix l ds).external m
  agree : Agrees Img.instrs.lifting x
  run : Running x l.tid t
  only : OnlyTask x.machine l.tid
  count : j ≤ 35
  path : StepsN Img.image j (before (view (atPrefix l ds) m)) t

namespace Cursor

variable {l : Launch} {ds turns : List Decision} {H : Mallocng.HeapState}
  {x : State Img.image} {j : Nat} {t : Thread KernelData} {m : KernelData}

theorem backing (p : Cursor l ds turns x j t m) :
    x.machine.external = {m with backing := x.machine.external.backing} := by
  have store := (runningAt p.agree p.run).1
  rw [←store]
  exact stepsN_store p.path

theorem ready (p : Cursor l ds turns x j t m) (src : CutState l .parsed ds H)
    (at_ : At l .parsed (atPrefix l ds)) :
    ∃ c, LegPlans.Arguments .transformer (argsOf (ThreadContext.capture (atPrefix l ds))) m c ∧
      Musl.Fmt.MxDefault ((Calls.Transformer.readArgs c.args)[39].get 32) ∧
      Path 35 (before (view (atPrefix l ds) m)) (after c) :=
  checkedPath (retimedLayout at_.2.1 p.history) (retime src.extra p.history)

theorem kernel (p : Cursor l ds turns x j t m) (src : CutState l .parsed ds H)
    (at_ : At l .parsed (atPrefix l ds)) : KernelFacts l x.machine := by
  have r := p.history.resources (t:=view (atPrefix l ds) m) (ReturnStores.Resources.atCut src at_ (by decide))
  apply BuildTokenizerSampler.kernelOnMain r.kernel p.backing
  rw [←(runningAt p.agree p.run).1]
  exact p.path.nextPage

theorem safe (p : Cursor l ds turns x j t m) (src : CutState l .parsed ds H)
    (at_ : At l .parsed (atPrefix l ds)) : Llama2c.Safe l.initial x.machine l.tid l.ports := by
  have r := p.history.resources (t:=view (atPrefix l ds) m) (ReturnStores.Resources.atCut src at_ (by decide))
  have init : BuildTokenizerSampler.Files m m := ⟨r.kernel.filesApart,rfl,fun _ _ _ _ => rfl⟩
  obtain ⟨c,_,_,route⟩ := p.ready src at_
  have post : BuildTokenizerSampler.Files m t.cursor.store := by
    by_cases smaller : j < 35
    · exact (route.proper smaller p.path).2.2 init
    · obtain rfl : j = 35 := by have := p.count; omega
      rw [ReturnBlock.unique p.path route.steps]
      exact route.finish init
  apply BuildTokenizerSampler.safeBacking r.safe p.backing
  rw [←(runningAt p.agree p.run).1]
  exact post.2.2

theorem endpoint (p : Cursor l ds turns x 35 t m) (src : CutState l .parsed ds H)
    (at_ : At l .parsed (atPrefix l ds)) : SiteBoundary l .checkpoint (ds++turns) := by
  obtain ⟨c,args,mx,route⟩ := p.ready src at_
  have same := ReturnBlock.unique p.path route.steps
  exact handoff src at_ p.history p.exhausted p.state p.agree (same ▸ p.run) args mx (p.safe src at_) (p.kernel src at_)

theorem proper (p : Cursor l ds turns x j t m) (src : CutState l .parsed ds H)
    (at_ : At l .parsed (atPrefix l ds)) (inside : ¬Here carry l .checkpoint x.machine) : j < 35 := by
  by_cases less : j < 35
  · exact less
  · obtain rfl : j = 35 := by have := p.count; omega
    exact (inside (p.state ▸ (p.endpoint src at_).1)).elim

theorem observe (p : Cursor l ds turns x j t m) (src : CutState l .parsed ds H)
    (at_ : At l .parsed (atPrefix l ds)) (less : j<35) :
    (∀ i, Observed l x.machine (.run i)) ∧
      ∀ addr ∈ ([Cut.checkpoint.pc,0x40639d,0x406040,0x406127,0x401040] : List (BitVec 64)), x.machine.RIP ≠ addr := by
  obtain ⟨_,_,_,route⟩ := p.ready src at_
  exact wrapperObservations p.agree p.run (route.proper less p.path).1

theorem noHeap (p : Cursor l ds turns x j t m) (src : CutState l .parsed ds H)
    (at_ : At l .parsed (atPrefix l ds)) (less : j<35) :
    publicRequest x.machine x.machine.RIP = none := by
  have away := (p.observe src at_ less).2
  simp only [publicRequest,ite_eq_right (away _ (by decide : (0x40639d : BitVec 64) ∈ _)),
    ite_eq_right (away _ (by decide : (0x406040 : BitVec 64) ∈ _)),ite_eq_right (away _ (by decide : (0x406127 : BitVec 64) ∈ _))]

theorem site (p : Cursor l ds turns x j t m) (src : CutState l .parsed ds H)
    (at_ : At l .parsed (atPrefix l ds)) (less : j<35) : SiteFacts l (ds++turns) := by
  have away := (p.observe src at_ less).2
  constructor
  · rintro pc reached (rfl|rfl) _
    · exact (away 0x40639d (by decide) (p.state ▸ reached.rip)).elim
    · exact (away 0x406040 (by decide) (p.state ▸ reached.rip)).elim
  · intro reached
    exact (away 0x401040 (by decide) (p.state ▸ reached.rip)).elim

end Cursor
end ProvableZdr.Llama2c.Composition.TransformerEnter
