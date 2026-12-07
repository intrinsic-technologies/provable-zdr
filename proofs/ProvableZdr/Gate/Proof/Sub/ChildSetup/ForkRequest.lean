import ProvableZdr.Gate.Proof.Machine.EngineReadRequest

namespace ProvableZdr.Gate.Proof.Sub.ChildSetup
open Spec Spec.Gate Contracts.Reply

/-- Pick the request on the observed input stream at the write. Any recorded
attempt has already authenticated its LOAD, WEIGHTS and REQ frames. -/
theorem forkRequest_of_record {h i q} (record : (monAt installed h).attempts[i]? = some q) :
    ∃ req weights, ChildFds.ForkRequest h i req weights := by
  have bound : i < (cutMon h).attempts.size := (Array.getElem?_eq_some_iff.mp record).1
  obtain ⟨ghost,keys,cs,read,key,kw,afterLoad,afterWeights,weights,load,weightsRead,⟨req,path⟩,_⟩ :=
    (monInv_all h).2 i bound
  exact ⟨req,weights,ghost,keys,cs,kw,afterLoad,afterWeights,read,key,load,weightsRead,path⟩

/-- A request certified before the input write is still certified at the fork.
Later observations append to the same stream and keep the earlier key witness. -/
theorem forkRequest_append {h i req weights} (request : ChildFds.ForkRequest h i req weights) (tail : List Edge) :
    ChildFds.ForkRequest (h ++ tail) i req weights := by
  obtain ⟨g,keys,cs,kw,afterLoad,afterWeights,read,key,load,weightsRead,path⟩ := request
  refine ⟨g,keys,cs,kw,afterLoad,afterWeights,fun X => ?_,fun sk atKey => ?_,load,weightsRead,path⟩
  · have stream : readsOf installed (h ++ tail) = readsOf installed h ++ readsOf installed tail := by
      unfold readsOf
      rw [List.filterMap_append,List.foldl_append,foldl_append_from]
    rw [stream,ByteArray.append_assoc]
    exact read _
  · obtain ⟨pre,rest,split,atCut⟩ := key sk atKey
    exact ⟨pre,rest ++ tail,by simp [split],atCut⟩

end ProvableZdr.Gate.Proof.Sub.ChildSetup
