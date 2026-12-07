import ProvableZdr.Llama2c.Main.Cleanup.Slots
import ProvableZdr.Llama2c.BuildTokenizer.Data

namespace ProvableZdr.Llama2c.ChatLoop.Public
open X86 X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.VM Composition Composition.Concrete
open X86Proofs.CFG X86Proofs.Lift Main.Cleanup Mallocng Musl.Stdio

abbrev Out := X86Proofs.CFG.Output Value KernelData Reg.count

/-- Main's live teardown data in the physical returns of chat and its tail free. -/
structure MainData (E : HeapEnv) (model : FileId) (H : HeapState) (o : Out)
    (t : Llama2c.BuildTokenizer.Tables) (sorted : BitVec 64) : Prop where
  fs : word o.values 53 = 0x418078
  df : o.values[22].get 1 = 0
  aligned : (word o.values 4).toNat % 16 = 0
  window : Llama2c.Calls.Window o.store ((word o.values 4)+968) 32712 56
  foreignStack : Musl.Stdio.FileHeap.Foreign E ((word o.values 4)+968-32712) (32712+56)
  stackBase : 0x419000 ≤ (word o.values 4+968).toNat-32712
  transformer : word o.values 3 = (word o.values 4)+80
  owns : ∀ i < 26, let p := transformerField o.store ((word o.values 4)+80) i
    p = 0 ∨ ∃ n, (p,n) ∈ H.allocs
  distinct : ∀ i < 26, ∀ j < i, let p := transformerField o.store ((word o.values 4)+80) i
    p ≠ 0 → p ≠ transformerField o.store ((word o.values 4)+80) j
  classifier : transformerField o.store ((word o.values 4)+80) 9 ≠ 0
  fd : memLoad o.store ((word o.values 4)+80+264) 32 = 3
  descriptor : Musl.Stdio.DescriptorIs o.store 3 (.file model)
  length : memLoad o.store ((word o.values 4)+80+280) 64 = BitVec.ofNat 64 Spec.Llama2c.ckptLen
  mapping : let p := memLoad o.store ((word o.values 4)+80+272) 64
    p.toNat % 4096 = 0 ∧ p.toNat + 7160352768 ≤ Memory.userLimit ∧
    (∀ r ∈ E.foreign, NumDisjoint (p,7160352768) r) ∧
    (∀ r ∈ H.regions, NumDisjoint (p,7160352768) r.range) ∧
    Readable o.store p 7160352768
  tokenizer : word o.values 5 = (word o.values 4)+368
  vocab : memLoad o.store ((word o.values 4)+368) 64 = t.vocab
  scores : memLoad o.store ((word o.values 4)+376) 64 = t.scores
  index : memLoad o.store ((word o.values 4)+384) 64 = sorted
  count : memLoad o.store ((word o.values 4)+392) 32 = 32000
  records : Llama2c.BuildTokenizer.Records t H o.store 32000
  indexOwned : sorted = 0 ∨ (sorted,512000) ∈ H.allocs
  separate : ∀ i < 26, let p := transformerField o.store ((word o.values 4)+80) i
    p ≠ 0 → p ≠ t.vocab ∧ p ≠ t.scores ∧ p ≠ sorted ∧ ∀ j < 32000, p ≠ t.ptr o.store j
  sampler : let base := word o.values 4
            let p := memLoad o.store (base+56) 64
            (p = 0 ∨ (p,256000) ∈ H.allocs) ∧
              (p ≠ 0 → (∀ i < 26, p ≠ transformerField o.store (base+80) i) ∧
                p ≠ memLoad o.store (base+368) 64)

/-- The final allocator re-establishes TLS and errno access in its own post. -/
structure MainFrame (E : HeapEnv) (model : FileId) (tp : Ptr) (H : HeapState) (o : Out)
    (t : Llama2c.BuildTokenizer.Tables) (sorted : BitVec 64) : Prop extends MainData E model H o t sorted where
  errno : ErrnoOk E o.store tp
  threadPointer : word o.values 53 = tp

/-- Removing the chat token allocation keeps both tokenizer tables and
    every vocabulary record. Use the very heap returned by that free. -/
theorem recordsAfterTokenFree {c : Mallocng.HeapCall} {o J t n}
    (records : Llama2c.BuildTokenizer.Records t c.H c.call.mem n)
    (heap : Mallocng.HeapPost c o J Mallocng.freeScratch none)
    (allocs : J.allocs = c.H.allocs.filter (·.1 != word c.call.args 7))
    (kept : Mallocng.BytesKept c.call.mem o.store J.allocs)
    (vocab : t.vocab ≠ word c.call.args 7) (scores : t.scores ≠ word c.call.args 7)
    (pieces : ∀ i < n, t.ptr c.call.mem i ≠ word c.call.args 7) :
    Llama2c.BuildTokenizer.Records t J o.store n := by
  have live {p size} (old : (p,size) ∈ c.H.allocs) (apart : p ≠ word c.call.args 7) :
      (p,size) ∈ J.allocs := by simpa [allocs,apart] using old
  have before : Llama2c.BuildTokenizer.Records t J c.call.mem n := by
    refine ⟨records.bound,live records.vocab vocab,live records.scores scores,?_,records.distinct⟩
    intro i hi
    have entry := records.entries i hi
    exact ⟨live entry.owned (pieces i hi),entry.string,entry.score⟩
  exact before.acrossHeap heap.inv (fun _ h => h) kept

/-- Interpret the native return frame on the processor at main's return PC.
    The heap comes from the final free, and the tokenizer field supplies the post-encode index. -/
theorem MainFrame.chatBack {E modelId tp H o t sorted} {l : Launch} {s : KernelState} (f : MainFrame E modelId tp H o t sorted)
    (memory : o.store = s.external) (env : E = heapEnv l) (model : modelId = l.ports.model)
    (sp : word o.values 4 = reg s .rsp) (bx : word o.values 3 = reg s .rbx)
    (bp : word o.values 5 = reg s .rbp)
    (fs : word (argsOf (Machine.ThreadContext.capture s)) 53 = word o.values 53)
    (df : (argsOf (Machine.ThreadContext.capture s))[22].get 1 = o.values[22].get 1) :
    ChatBackSlot l H s := by
  obtain ⟨hfs,hdf,align,window,foreign_,stackBase,obj,owns,distinct,classifier,fd,descriptor,length_,mapping,
    tok,vocab,scores,index,count,records,indexOwned,separate,sampler⟩ := f.toMainData
  simp only [memory,env,model,sp,bx,bp] at align window foreign_ stackBase obj owns distinct classifier fd descriptor length_ mapping tok vocab scores index count records indexOwned separate sampler
  have errno : ErrnoOk (heapEnv l) s.external 0x418078 := by
    rw [← hfs, f.threadPointer, ← memory, ← env]
    exact f.errno
  have resources : Main.Cleanup.Resources l s (reg s .rsp) := by
    exact ⟨fs.trans hfs,errno,df.trans hdf,align,window,foreign_,stackBase⟩
  exact ⟨⟨resources,
    ⟨obj,owns,distinct,classifier,fd,descriptor,length_,mapping⟩,
    t,sorted,⟨tok,vocab,scores,index,count,records,indexOwned,separate⟩⟩,sampler⟩

end ProvableZdr.Llama2c.ChatLoop.Public
