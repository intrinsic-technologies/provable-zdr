import ProvableZdr.Llama2c.MapWeights.EmbeddingSite

namespace ProvableZdr.Llama2c.MapWeights
open X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Mallocng Img.Fn.memory_map_weights

/-- From any calling block, enter the public malloc with the caller's actual
    stack, pushed store, exact byte request and callee-saved registers. -/
theorem Allocation.enterMalloc {a v m} (room : Allocation.Room a v m)
    (size : a.ReleaseSize v) (s : Frames) :
    ∃ w u, StepsLe Img.image 16 (block a.callLabel a.callBody v m s) u ∧
      Thread.enterFn Img.image "malloc" w (a.pushed v m) (a.frames s) = some u ∧
      (word w 7).toNat = a.bytes ∧ a.Args v w ∧ a.CalleeAt v m w := by
  obtain ⟨w,step,args,callee⟩ := Allocation.mallocEntryAt room s
  have fn : Img.image.func "malloc" = some (Img.Fn.malloc.ir Img.place_malloc) := Musl.Stdio.FileHeap.publicLookup false
  obtain ⟨u,entered⟩ : ∃ u, Thread.enterFn Img.image "malloc" w (a.pushed v m) (a.frames s) = some u := by
    rw [Thread.enterFn_of_func fn]; exact ⟨_,rfl⟩
  rw [entered] at step
  refine ⟨w,u,StepsLe.blockAt lookup step ?_,entered,(congrArg BitVec.toNat args.bytes).trans (Allocation.requestNat size),args,callee⟩
  cases a with
  | embedding => decide
  | descriptor f => cases f <;> decide

/-- Actual mapper entry through its first CALL. The child receives a request
    for 16 bytes and the return frame constructed at the token-descriptor site. -/
theorem firstMallocCursor {p} (r : Ready p) (task : CallsTaskEntry p.outer.mem p.tid) (s : Frames) :
    let a := Allocation.descriptor .tokens
    ∃ v m w u, AtTokens p v m ∧
      StepsLe Img.image 40 (block 0 (b0 π) p.outer.args p.outer.mem s) u ∧
      Thread.enterFn Img.image "malloc" w (a.pushed v m) (a.frames s) = some u ∧
      (word w 7).toNat = 16 ∧ a.Args v w ∧ a.CalleeAt v m w := by
  obtain ⟨v,m,prologue,at_⟩ := entryAt r task s
  obtain ⟨w,u,call,entered,size,args,callee⟩ := Allocation.enterMalloc (at_.callRoom r) trivial s
  exact ⟨v,m,w,u,at_,prologue.trans call,entered,size,args,callee⟩

/-- On the non-null descriptor path, the same mapper stack resumes in block
    3 and reaches the public embedding malloc with its 524288000-byte request. -/
theorem embeddingMallocCursor {p v m w o rs H} (r : Ready p) (at_ : AtTokens p v m) (s : Frames)
    (out : CallOut p [] p.initial (.descriptor .tokens) v m w o rs H)
    (nonzero : word o.values 0 ≠ 0) :
    ∃ v4 w' u, let m4 := Token.tokenStores o.values o.store
      AtEmbedding p ⟨.descriptor .tokens,word o.values 0,rs⟩ H v4 m4 ∧
      StepsLe Img.image 25 (block 3 (b3 π) o.values o.store s) u ∧
      Thread.enterFn Img.image "malloc" w' (Allocation.embedding.pushed v4 m4)
        (Allocation.embedding.frames s) = some u ∧ (word w' 7).toNat = 524288000 := by
  rcases at_.resume r s out with ⟨null,_⟩ | ⟨v4,steps,embedding⟩
  · exact (nonzero null).elim
  obtain ⟨w',u,call,entered,size,_,_⟩ := Allocation.enterMalloc (embedding.callRoom r) embedding.bytes s
  exact ⟨v4,w',u,embedding,steps.trans call,entered,size⟩

end ProvableZdr.Llama2c.MapWeights
