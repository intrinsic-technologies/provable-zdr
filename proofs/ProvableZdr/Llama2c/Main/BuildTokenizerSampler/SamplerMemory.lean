import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.SamplerPost
import ProvableZdr.Llama2c.RunState.HeapFrame
import ProvableZdr.Llama2c.ReadCheckpoint.StdioLayout

namespace ProvableZdr.Llama2c.Main.BuildTokenizerSampler
open X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.VM Spec Composition Concrete Mallocng Musl.Stdio

set_option maxRecDepth 12000

private theorem stringAfterMalloc {hc : HeapCall} {o J p text} (hp : HeapPost hc o J)
    (input : CString hc.call.mem p text) (held : (p,text.length+1)∈hc.keep) : CString o.store p text := by
  refine ⟨input.1,(hp.keepAfter _ held).2,?_⟩
  intro i hi
  have bound : i<text.length+1 := by simpa using hi
  exact (FileHeap.fieldKept hp.keep held (by omega : i+8/8≤text.length+1)).trans (input.2.2 i hi)

/-- The old vocabulary remains allocated on both normal malloc exits. It
witnesses the warm heap for the next call. The actual keep list covers main's
frame, its three mode strings, the sentinel bytes and the FILE cursor words. -/
theorem samplerMemoryAfter {l H s z o J}
    (slot : SamplerSlot l H s) (hp : HeapPost (heapCallAt l H s) o J)
    (survive : ∀ a∈H.allocs, a∈J.allocs) (stored : o.store=z.external)
    (fs : word (argsOf (Machine.ThreadContext.capture z)) 53=0x418078)
    (df : (argsOf (Machine.ThreadContext.capture z))[22].get 1=0) :
    MainLocalsMem l J z (reg s .rsp+8) := by
  let base := reg s .rsp+8
  let hc := heapCallAt l H s
  have token := slot.1
  have old := token.toMainLocalsMem
  obtain ⟨t,obj,vocab⟩ := token.words
  have tp : FileHeap.Foreign (heapEnv l) (0x418078:Ptr) 8 :=
    ⟨_,old.layout.dataSeg,by decide,by decide⟩
  have err : FileHeap.Foreign (heapEnv l) (errnoAddr (0x418078:Ptr)) 4 :=
    ⟨_,old.layout.dataSeg,by decide,by decide⟩
  have heap := ProvableZdr.Llama2c.RunState.heapAfter (c:=hc) old.heap hp old.layout.codeEq old.layout.instructions
    old.layout.stackForeign tp err ⟨t.vocab,256000,survive _ vocab.table⟩
  have keep : BytesKept s.external z.external (samplerKeep s.external base) := stored ▸ hp.keep
  have main : (base,976)∈samplerKeep s.external base := by simp [samplerKeep]
  have words (off bits : Nat) (fit : off+bits/8≤976) :
      memLoad z.external (base+BitVec.ofNat 64 off) bits=memLoad s.external (base+BitVec.ofNat 64 off) bits :=
    FileHeap.fieldKept keep main fit
  let mode := memLoad s.external (base+8) 64
  have pointer : memLoad z.external (base+8) 64=mode := words 8 64 (by decide)
  have text : CString z.external mode Mode.Test.chat.bytes := by
    rw [←stored]
    apply stringAfterMalloc hp old.mode.argument
    change (mode,Mode.Test.chat.bytes.length+1)∈samplerKeep s.external base
    rw [show Mode.Test.chat.bytes.length+1=5 by decide +kernel]
    simp [samplerKeep,mode]
  have literal (test : Mode.Test) : CString z.external test.literal test.bytes := by
    rw [←stored]
    apply stringAfterMalloc hp (old.mode.literal test)
    change (test.literal,test.bytes.length+1)∈samplerKeep s.external base
    cases test with
    | generate => rw [show Mode.Test.generate.bytes.length+1=9 by decide +kernel]; simp [samplerKeep]
    | chat => rw [show Mode.Test.chat.bytes.length+1=5 by decide +kernel]; simp [samplerKeep]
  have hollow : (base-8)=(base+968)-976 := by bv_normalize
  rw [stored] at heap
  have read := heap.window.readAt (by decide : 968≤32712) (by decide : 16≤968+56)
  change Readable z.external ((base+968)-BitVec.ofNat 64 968) 16 at read
  rw [show (base+968)-BitVec.ofNat 64 968=base by bv_normalize] at read
  have md : Mode.Inputs z.external base mode :=
    ⟨heap.window.injective,old.mode.low,read,
      (by rw [hollow]; exact heap.window.readAt (by decide : 976≤32712) (by decide : 8≤976+56)),
      (by rw [hollow]; exact heap.window.writeAt (by decide : 976≤32712) (by decide : 8≤976)),
      pointer,text,literal,old.mode.argApart,old.mode.litApart⟩
  have ranges : samplerKeep z.external base=samplerKeep s.external base := by unfold samplerKeep; rw [pointer]
  have head : (0x4177c0,8)∈samplerKeep s.external base := by simp [samplerKeep,FileHeap.staticRanges]
  have headWord : memLoad z.external 0x4177c0 64=0 :=
    (FileHeap.fieldKept keep head (by decide : 0+64/8≤8)).trans old.noFiles
  exact ⟨(by rw [pointer]; exact md),by rw [pointer]; exact old.argvHigh,(words 24 64 (by decide)).trans old.user,
    (words 32 64 (by decide)).trans old.system,fs,df,old.abi,old.top,(by rw [ranges]; exact heap),old.layout,
    headWord,sentinelsOfHeapKeep old keep,old.beforeChat.ofSamplerKeep keep,
    old.pristine.ofSamplerKeep (stored ▸ hp.frame.kernel.pipes) keep⟩

end ProvableZdr.Llama2c.Main.BuildTokenizerSampler
