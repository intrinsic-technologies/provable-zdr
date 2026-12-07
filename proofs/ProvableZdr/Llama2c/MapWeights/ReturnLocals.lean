import ProvableZdr.Llama2c.MapWeights.EntryReady
import ProvableZdr.Llama2c.MapWeights.CallerHeap
import ProvableZdr.Llama2c.MapWeights.EndpointLocals
import ProvableZdr.Llama2c.MapWeights.ReaderReturn

namespace ProvableZdr.Llama2c.MapWeights
open X86Proofs X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Concrete CallLegs Mallocng Img Llama2c.Calls Llama2c.Main.BuildTokenizerSampler Musl.Stdio

private theorem completedGrant {g : List Grant} (all : g.map Grant.alloc = Allocation.all) : ∃ e, e∈g := by
  cases g with
  | nil => contradiction
  | cons e es => exact ⟨e,List.mem_cons_self ..⟩

theorem Returned.readerLocals {l ds H o rs g C J stack x} (cut : CutState l .weights ds H)
    (at_ : At l .weights (atPrefix l ds)) :
    let s := atPrefix l ds
    let p := physicalPlan l s H
    Returned p.withEndpointRanges o rs → FinalAt p.withEndpointRanges g C o J →
    Agrees instrs.lifting x → Running x l.tid (Llama2c.ReadCheckpoint.block 22 (Fn.read_checkpoint.b22 place_read_checkpoint)
      o.values o.store stack) → MainLocalsMem l J x.machine (reg s .rsp+120) := by
  intro s p post fa ag run
  have r := readyAtWeights cut at_
  have slot : WeightsSlot l ds H s := cut.extra.2.2
  have sp := (planPointers cut).1
  change p.outer.rsp=reg s .rsp at sp
  let B := p.outer.rsp+120
  have old : MainLocalsMem l H s B := by dsimp only [B]; rw [sp]; exact slot.toMainLocalsMem
  have store : o.store=x.machine.external := (ScratchDepth.Interior.running_relation ag run).store
  have controls := fa.readerControls r ag run
  obtain ⟨grant,inG⟩ := completedGrant fa.grants
  have heap := fa.live.callerHeap (p:=p.withEndpointRanges) (g:=g) (sp:=B+968) (ranges:=samplerKeep s.external B) r inG old.heap old.layout.stackForeign (Plan.samplerCoverage (p:=p) old.heap.window)
  have byte := post.frame _ (p.endpointKeep (k:=(B+8,8)) (by simp [endpointRanges,B]))
  have ptr : memLoad o.store (B+8) 64=memLoad s.external (B+8) 64 := by
    apply memLoad_congr
    intro i hi
    exact byte i hi
  have lists : samplerKeep x.machine.external B = samplerKeep s.external B := by
    rw [store] at ptr
    simp only [samplerKeep,ptr]
  have mapped : HeapHere (heapEnv l) J 0x418078 (samplerKeep x.machine.external B)
      x.machine.external (B+968) 32712 56 := by rw [lists,←store]; exact heap
  have obj := (planPointers cut).2.2.1
  change word p.outer.args 7=p.outer.rsp+232 at obj
  rw [sp] at obj
  have sentinel := sentinelLayoutAtCut cut (p:=p.withEndpointRanges) rfl sp obj
  rw [←sp] at sentinel ⊢
  exact post.mainLocals (p:=p) rfl store old mapped controls.1 controls.2 sentinel

end ProvableZdr.Llama2c.MapWeights
