import ProvableZdr.Llama2c.MapWeights.EntryStack

namespace ProvableZdr.Llama2c.MapWeights
open X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.VM Mallocng Composition Concrete Llama2c.Calls

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1000000 in
theorem readyAtWeights {l ds H} (cut : CutState l .weights ds H)
    (at_ : At l .weights (atPrefix l ds)) : Ready (physicalPlan l (atPrefix l ds) H).withEndpointRanges := by
  let s := atPrefix l ds
  let p := physicalPlan l s H
  let sp := reg s .rsp
  have slot : WeightsSlot l ds H s := cut.extra.2.2
  have cfg : CheckpointConfigAt s (sp+200) := cut.extra.2.1
  obtain ⟨rsp,r6,r7,mapWord⟩ := planPointers cut
  have rsi : word p.outer.args 6=sp+200 := by
    change word p.outer.args 6=p.outer.rsp+200 at r6
    change p.outer.rsp=sp at rsp
    rw [r6,rsp]
  have rdi : word p.outer.args 7=sp+232 := by
    change word p.outer.args 7=p.outer.rsp+232 at r7
    change p.outer.rsp=sp at rsp
    rw [r7,rsp]
  have map := (argumentsAtCut cut).2.2
  have h := entryHeap (p:=p) cut rsp rfl r6 mapWord
  have apart := entryDisjoint (p:=p) cut rsp rfl r6 r7 mapWord
  obtain ⟨abi,readable,writable,objectIn,layout,objectApart⟩ := entryStack cut
  have ret := mapperSavedReturn cut at_
  change Ready p.withEndpointRanges
  constructor
  · exact at_.1.current
  · exact rfl
  · exact h
  · exact slot.fs
  · exact slot.df
  · exact slot.control
  · change p.outer.rsp.toNat%16=8; rw [rsp]; exact abi
  · change p.outer.Returnable
    refine ⟨?_,?_⟩
    · change Readable s.external p.outer.rsp 8; rw [rsp]; exact readable
    change (memLoad s.external p.outer.rsp 64).toNat < Memory.userLimit
    rw [rsp,ret]; decide
  · change word p.outer.args 2 = p.map+256
    have id : word p.outer.args 2=reg s .rdx := by simp only [p,physicalPlan,word,argsOf_get]; rfl
    exact id.trans map
  · change word p.outer.args 1=0
    have id : word p.outer.args 1=reg s .rcx := by simp only [p,physicalPlan,word,argsOf_get]; rfl
    exact id.trans slot.classifier
  · change word p.outer.args 7=word p.outer.args 6+32; rw [rdi,rsi]; bv_omega
  · exact slot.mapping
  · change Writable Img.image.code s.external (word p.outer.args 7) 104
    rw [rdi]; exact writable
  · change Within (word p.outer.args 7,104) (windowRange p.outer.rsp 1168 1144); rw [rdi,rsp]; exact objectIn
  · exact (by decide : 104≤1144)
  · exact apart
  · exact slot.zero
  · change Readable s.external (word p.outer.args 6) 28; rw [rsi]; exact cfg.1
  · change ∀ off val, _ → memLoad s.external (word p.outer.args 6+BitVec.ofNat 64 off) 32=BitVec.ofNat 32 val
    rw [rsi]; exact cfg.2
  · exact slot.gs
  · exact TableQuiet.of_reachable at_.1.current cut.kernel.timers
  · change ReadCheckpoint.StdioLayout (heapEnv l) 0x418078 p.outer.rsp 1168 1144; rw [rsp]
    exact layout
  · change NumDisjoint (word p.outer.args 7,104) (p.outer.rsp-1168,1168); rw [rdi,rsp]; exact objectApart
  · change Fatal s.external l.tid
    obtain ⟨task,proc,a,group,handler⟩ := cut.kernel.staged
    exact ⟨⟨task,proc,⟨a.found,a.group,a.alone,a.robust,a.outsideInit,a.children,a.modeled,
      a.external,a.notifying,a.zombies⟩,group,handler⟩,
      ⟨cut.kernel.low.header,cut.kernel.low.nonStack⟩⟩
  · exact List.mem_cons_self ..
  · exact roomAtCut cut

end ProvableZdr.Llama2c.MapWeights
