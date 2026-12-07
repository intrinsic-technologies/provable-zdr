import ProvableZdr.Llama2c.RunState.Machine.ReturnWindow

namespace ProvableZdr.Llama2c.RunState.Machine
open X86 X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.VM Composition Composition.Concrete Mallocng Musl.Stdio
open Llama2c.Main Constructor Llama2c.Calls

set_option maxRecDepth 12000

private theorem stringAfter {m n : KernelData} {p bs ranges} (old : CString m p bs)
    (keep : BytesKept m n ranges) (member : (p,bs.length+1)∈ranges) (read : Readable n p (bs.length+1)) :
    CString n p bs := by
  refine ⟨old.1,read,fun i hi => ?_⟩
  have fit : i<bs.length+1 := by simpa using hi
  exact (FileHeap.fieldKept keep member (off:=i) (bits:=8) (by omega)).trans (old.2.2 i hi)

private theorem retainedStatic {s base r} (hr : r∈FileHeap.staticRanges) : r∈retained s base :=
  List.mem_append_right _ (List.mem_append_left _ hr : r∈FileHeap.staticRanges++_)

private theorem singleByte {a b : KernelData} {ranges p} (keep : BytesKept a b ranges)
    (member : (p,1)∈ranges) : memLoad b p 8 = memLoad a p 8 := by
  simpa [field] using FileHeap.fieldKept keep member (off:=0) (bits:=8) (by decide)

/-- Restore main's parser slots, FILE cursors, both chat terminators, and its
    live ABI controls after the state object has been filled in place. -/
theorem mainFrame {l H J s t base}
    (old : BuildTokenizerSampler.MainLocalsMem l H s base)
    (keep : BytesKept s.external t.external (retained s base))
    (heap : HeapHere (heapEnv l) J 0x418078 (BuildTokenizerSampler.samplerKeep t.external base) t.external (base+968) 32712 56)
    (pipes : t.external.pipes=s.external.pipes)
    (fs : word (argsOf (Machine.ThreadContext.capture t)) 53=0x418078)
    (df : (argsOf (Machine.ThreadContext.capture t))[22].get 1=0) : BuildTokenizerSampler.MainLocalsMem l J t base := by
  have head : (base,216)∈retained s base := List.mem_append_left _ (List.mem_append_left _ List.mem_cons_self)
  have pointer := FileHeap.fieldKept keep head (by decide : 8+64/8≤216)
  change memLoad t.external (base+8) 64=memLoad s.external (base+8) 64 at pointer
  have byteRange (r) (hr : r∈[(memLoad s.external (base+8) 64,5),(base-1729,1),(base-1217,1),
      (Mode.Test.generate.literal,9),(Mode.Test.chat.literal,5)]) : r∈retained s base := by
    simp only [retained,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hr ⊢
    grind only
  have chatLen : Mode.Test.chat.bytes.length+1 = 5 := by decide +kernel
  have generateLen : Mode.Test.generate.bytes.length+1 = 9 := by decide +kernel
  have arg : (memLoad s.external (base+8) 64,Mode.Test.chat.bytes.length+1)∈retained s base := by
    rw [chatLen]; exact byteRange _ List.mem_cons_self
  have literals (test : Mode.Test) : (test.literal,test.bytes.length+1)∈retained s base := by
    cases test <;> apply byteRange <;> simp [generateLen,chatLen]
  have argumentRead : Readable t.external (memLoad s.external (base+8) 64) (Mode.Test.chat.bytes.length+1) := by
    rw [←pointer,chatLen]
    exact heap.keepMapped (memLoad t.external (base+8) 64,5)
      (List.mem_append_left _ <| List.mem_append_left _ <| List.mem_cons_of_mem _ List.mem_cons_self)
  have literalRead (test : Mode.Test) : Readable t.external test.literal (test.bytes.length+1) := by
    cases test
    · rw [generateLen]
      exact heap.keepMapped (Mode.Test.generate.literal,9) (by simp [BuildTokenizerSampler.samplerKeep])
    · rw [chatLen]
      exact heap.keepMapped (Mode.Test.chat.literal,5) (by simp [BuildTokenizerSampler.samplerKeep])
  have w := heap.window
  have retAddr : base-8=base+968-976 := by bv_omega
  have stackAddr : base=base+968-968 := by bv_omega
  have mode : Mode.Inputs t.external base (memLoad s.external (base+8) 64) :=
    ⟨w.injective,old.mode.low,stackAddr ▸ w.readAt (by decide : 968≤32712) (by decide : 16≤968+56),
      retAddr ▸ w.readAt (by decide : 976≤32712) (by decide : 8≤976+56),
      retAddr ▸ w.writeAt (by decide : 976≤32712) (by decide : 8≤976),
      pointer,stringAfter old.mode.argument keep arg argumentRead,
      fun test => stringAfter (old.mode.literal test) keep (literals test) (literalRead test),old.mode.argApart,old.mode.litApart⟩
  have file (f) (hr : (f,Musl.Stdio.fileBytes)∈FileHeap.staticRanges) := retainedStatic (s:=s) (base:=base) hr
  have before := old.beforeChat.ofHeapKeep keep (file stdin (by decide)) (file stderr (by decide))
  have samePipe (id) : Spec.Llama2c.pipeBytes t id=Spec.Llama2c.pipeBytes s id := by
    simp only [Spec.Llama2c.pipeBytes,KernelData.pipe?,pipes]
  have pristine := old.pristine.ofFields (samePipe _) (samePipe _) before.empty (by
    intro f hf off ho
    have mem : (f,Musl.Stdio.fileBytes)∈FileHeap.staticRanges := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
      rcases hf with rfl|rfl <;> decide
    apply FileHeap.fieldKept keep (file _ mem)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ho
    rcases ho with rfl|rfl <;> decide)
  have headCell := FileHeap.fieldKept keep (retainedStatic (s:=s) (base:=base)
    (show (0x4177c0,8) ∈ FileHeap.staticRanges by decide)) (off:=0) (bits:=64) (by decide)
  have noFiles : memLoad t.external 0x4177c0 64 = 0 := by
    have same : memLoad t.external 0x4177c0 64 = memLoad s.external 0x4177c0 64 := by simpa [Musl.Stdio.field] using headCell
    exact same.trans old.noFiles
  exact ⟨pointer ▸ mode,pointer ▸ old.argvHigh,
    (FileHeap.fieldKept keep head (by decide : 24+64/8≤216)).trans old.user,
    (FileHeap.fieldKept keep head (by decide : 32+64/8≤216)).trans old.system,
    fs,df,old.abi,old.top,heap,old.layout,noFiles,
    ⟨(singleByte keep (byteRange _ (by simp))).trans old.sentinels.1,
    (singleByte keep (byteRange _ (by simp))).trans old.sentinels.2⟩,before,pristine⟩

end ProvableZdr.Llama2c.RunState.Machine
