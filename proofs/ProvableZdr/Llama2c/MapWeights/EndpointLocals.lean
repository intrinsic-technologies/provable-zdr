import ProvableZdr.Llama2c.MapWeights.EndpointMode
import ProvableZdr.Llama2c.MapWeights.Room

namespace ProvableZdr.Llama2c.MapWeights
open X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.VM Mallocng Composition Concrete Musl.Stdio Llama2c.Main Llama2c.Main.BuildTokenizerSampler

set_option maxHeartbeats 1200000 in
theorem Returned.mainLocals {p : Plan} {o rs l s z H J} (post : Returned p.withEndpointRanges o rs)
    (entry : p.outer.mem=s.external) (store : o.store=z.external)
    (old : MainLocalsMem l H s (p.outer.rsp+120))
    (heap : Llama2c.Calls.HeapHere (heapEnv l) J 0x418078 (samplerKeep z.external (p.outer.rsp+120))
      z.external (p.outer.rsp+120+968) 32712 56)
    (tls : word (argsOf (Machine.ThreadContext.capture z)) 53 = 0x418078)
    (df : (argsOf (Machine.ThreadContext.capture z))[22].get 1=0)
    (layout : SentinelLayout p.withEndpointRanges (p.outer.rsp+120)) :
    MainLocalsMem l J z (p.outer.rsp+120) := by
  let B := p.outer.rsp+120
  have win := heap.window
  have stack : Readable o.store B 16 := by
    rw [store,show B=B+968-BitVec.ofNat 64 968 by bv_omega]
    exact win.readAt (by decide : 968≤32712) (by decide)
  have ret : B-8=B+968-BitVec.ofNat 64 976 := by bv_omega
  have rd : Readable o.store (B-8) 8 := by rw [store,ret]; exact win.readAt (by decide : 976≤32712) (by decide)
  have wr : Writable Img.image.code o.store (B-8) 8 := by rw [store,ret]; exact win.writeAt (by decide : 976≤32712) (by decide)
  have mode := old.mode
  rw [←entry] at mode
  obtain ⟨cli,ptr,user,system⟩ := post.cli mode stack rd wr (store ▸ win.injective)
  rw [store] at cli
  rw [store,entry] at ptr user system
  have streams (f) (hf : f∈([stdin,stdout,stderr] : List (BitVec 64))) : (f,Musl.Stdio.fileBytes)∈keep p.withEndpointRanges := by
    apply p.staticKeep
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl|rfl|rfl <;> decide
  have clean := post.pristine (by simpa [Plan.withEndpointRanges] using entry) store streams old.pristine
  have frame := post.frame
  change BytesKept p.outer.mem o.store _ at frame
  rw [entry,store] at frame
  have head := FileHeap.fieldKept frame (p.staticKeep (by decide : ((0x4177c0,8) : Range)∈FileHeap.staticRanges)) (by decide : 0+64/8≤8)
  have sent (j : Nat) (member : j ∈ [1729,1217]) :
      memLoad z.external (B-BitVec.ofNat 64 j) 8 = memLoad s.external (B-BitVec.ofNat 64 j) 8 := by
    have eq := post.sentinels B layout j member
    change memByte o.store _ = memByte p.outer.mem _ at eq
    rw [store,entry] at eq
    simpa [memLoad] using congrArg UInt8.toBitVec eq
  exact ⟨cli,ptr ▸ old.argvHigh,user.trans old.user,system.trans old.system,tls,df,old.abi,old.top,heap,old.layout,
    (by simpa [field] using head.trans (by simpa [field] using old.noFiles)),
    ⟨(sent 1729 (by decide)).trans old.sentinels.1,(sent 1217 (by decide)).trans old.sentinels.2⟩,
    old.beforeChat.ofHeapKeep frame (streams _ (by decide)) (streams _ (by decide)),clean⟩

end ProvableZdr.Llama2c.MapWeights
