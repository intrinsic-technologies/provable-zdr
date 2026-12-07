import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointBlockPrefix
import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointMapper
import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointSegmentPrefix

namespace ProvableZdr.Llama2c.ReadCheckpoint.CheckpointSplice
open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Concrete CallLegs Mallocng.ScratchDepth.Interior Img Img.Fn.read_checkpoint

variable {l : Launch} {F : CallerFrame l instrs (Here carry l .weights)}
  {base now : List Decision} {outer : List (Frame KernelData)} {x : State image}

set_option maxRecDepth 24000 in
private theorem mapperPC {now x args mem stack u}
    (en : Thread.enterFn image "memory_map_weights" args mem stack = some u)
    (run : Running x l.tid u) (ag : Agrees instrs.lifting x)
    (ex : (Ladder.trace P l.initial now).ending = .exhausted) (same : atPrefix l now = x.machine) :
    AtPC l (atPrefix l now) Cut.weights.pc := by
  refine ⟨⟨_,ex,rfl⟩,same ▸ run.current,same ▸ run.user,?_⟩
  rw [same]
  have lookup := Llama2c.MapWeights.lookup
  rw [Thread.enterFn_of_func lookup] at en
  cases en
  obtain ⟨e,found,rip⟩ := (running_relation ag run).boundary.rip
  change image.entry "memory_map_weights" = some e at found
  have linked : image.entry "memory_map_weights" = some ⟨Fn.memory_map_weights.fn,place_memory_map_weights⟩ := rfl
  cases Option.some.inj (found.symm.trans linked)
  exact rip

/-- At the actual mmap return into reader block 20, run the success test
    and the mapper CALL. The paid FILE and the page bound belong to this
    mapper entry on the same decision list, including the pre-call history. -/
theorem Prefix.weightsStored {v k issued} (h : Prefix l F base outer now x)
    (run : Running x l.tid (ReadCheckpoint.block 20 (b20 place_read_checkpoint) v k outer))
    (ok : word v 0 ≠ -1) (save : Writable Img.code k (word v 14) 8)
    (classifier : Readable k (word v 4 + 19) 1) (weights : Readable k (word v 4 + 8) 8)
    (slot : Writable Img.code k (word v 4 - 8) 8)
    (paid : CheckpointAllocations l base issued) (closed : Llama2c.Main.BuildTokenizerSampler.heapCallsClosed l base) :
    ∃ turns y, ∃ (c : Call), ∃ u, (∀ d ∈ turns, d = Decision.run {}) ∧ turns.length ≤ 128 ∧ Prefix l F base outer (now ++ turns) y ∧
      Running y l.tid u ∧ Thread.enterFn image "memory_map_weights" c.args c.mem (frames 22 0x4020d8 outer) = some u ∧
      AtPC l (atPrefix l (now ++ turns)) Cut.weights.pc ∧
      c.rsp = word v 4 - 8 ∧ word c.args 2 = word v 0 + 256 ∧
      c.mem = memStore (memStore k (word v 14) (word v 0)) (word v 4 - 8) (0x4020d8 : BitVec 64) ∧
      CheckpointAllocations l (now ++ turns) issued ∧
      ∀ H rs fuel, Receipts l (now ++ turns) H rs fuel → H.dataPages ≤ Mallocng.Budget.need 1264 := by
  obtain ⟨w,test,keep⟩ := mmapOk v k outer save ok
  obtain ⟨first,y,firstRuns,len,atY,runY⟩ := h.block run (by rfl) ReadCheckpoint.lookup test
  have sp : word w 4 = word v 4 := congrArg (Value.get 64) (keep.get 4 (by decide) (by decide))
  have ax : word w 0 = word v 0 := congrArg (Value.get 64) (keep.get 0 (by decide) (by decide))
  obtain ⟨args,issue,_,_,mapped,_,rsp,_⟩ := weightsCall w _ outer
    (sp ▸ (readable_memStore_iff _).mpr classifier) (sp ▸ (readable_memStore_iff _).mpr weights)
    (sp ▸ (writable_memStore_iff _).mpr slot)
  let c : Call := ⟨args,memStore (memStore k (word v 14) (word v 0)) (word w 4 - 8) (0x4020d8 : BitVec 64)⟩
  let stack := frames 22 0x4020d8 outer
  let u := Llama2c.MapWeights.block 0 (Fn.memory_map_weights.b0 Llama2c.MapWeights.π) c.args c.mem stack
  have en : Thread.enterFn image "memory_map_weights" c.args c.mem stack = some u := by
    rw [Thread.enterFn_of_func Llama2c.MapWeights.lookup,Thread.enter_of_func Llama2c.MapWeights.lookup]; rfl
  rw [en] at issue
  obtain ⟨last,z,lastRuns,len',atZ,runZ⟩ := atY.block runY (by rfl) ReadCheckpoint.lookup issue
  have final : Prefix l F base outer (now ++ (first ++ last)) z := List.append_assoc .. ▸ atZ
  refine ⟨first ++ last,z,c,u,?_,?_,final,runZ,en,mapperPC en runZ final.agrees final.exhausted final.same,
    rsp.trans (congrArg (fun n : BitVec 64 => n - 8) sp),mapped.trans (congrArg (fun n : BitVec 64 => n+256) ax),
    (by dsimp only [c]; rw [sp]),final.receipts paid closed⟩
  · intro d mem
    exact (List.mem_append.mp mem).elim (firstRuns d) (lastRuns d)
  rw [List.length_append,len,len']
  change max 1 ((counts 20).length - 0) + max 1 ((counts 21).length - 0) ≤ 128
  decide +kernel

theorem Prefix.weights {v k issued} (h : Prefix l F base outer now x)
    (run : Running x l.tid (ReadCheckpoint.block 20 (b20 place_read_checkpoint) v k outer))
    (ok : word v 0 ≠ -1) (save : Writable Img.code k (word v 14) 8)
    (classifier : Readable k (word v 4 + 19) 1) (weights : Readable k (word v 4 + 8) 8)
    (slot : Writable Img.code k (word v 4 - 8) 8)
    (paid : CheckpointAllocations l base issued) (closed : Llama2c.Main.BuildTokenizerSampler.heapCallsClosed l base) :
    ∃ turns y, ∃ (c : Call), ∃ u, (∀ d ∈ turns, d = Decision.run {}) ∧ turns.length ≤ 128 ∧ Prefix l F base outer (now ++ turns) y ∧
      Running y l.tid u ∧ Thread.enterFn image "memory_map_weights" c.args c.mem (frames 22 0x4020d8 outer) = some u ∧
      AtPC l (atPrefix l (now ++ turns)) Cut.weights.pc ∧
      c.rsp = word v 4 - 8 ∧ word c.args 2 = word v 0 + 256 ∧
      CheckpointAllocations l (now ++ turns) issued ∧
      ∀ H rs fuel, Receipts l (now ++ turns) H rs fuel → H.dataPages ≤ Mallocng.Budget.need 1264 := by
  obtain ⟨ds,y,c,u,ordinary,len,reached,run',enter,pc,sp,rdx,_,receipts⟩ :=
    h.weightsStored run ok save classifier weights slot paid closed
  exact ⟨ds,y,c,u,ordinary,len,reached,run',enter,pc,sp,rdx,receipts⟩

end ProvableZdr.Llama2c.ReadCheckpoint.CheckpointSplice
