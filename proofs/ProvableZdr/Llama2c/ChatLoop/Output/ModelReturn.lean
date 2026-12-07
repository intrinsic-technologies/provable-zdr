import ProvableZdr.Llama2c.ChatLoop.Loop.Model
import ProvableZdr.Llama2c.ChatLoop.Output.FormatterReturn
import ProvableZdr.Llama2c.ChatLoop.Prompt.StackWindow

namespace ProvableZdr.Llama2c.ChatLoop.Loop

open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Output Composition Musl.Stdio

/-- Restore the actual prompt suffix, dynamic user string, timer epoch, heap
    and fixed chat words across a forward/sample or scanner write footprint. -/
theorem PipeMemoryAt.afterWrites {l c m k H phase epoch user W} (mem : PipeMemoryAt l c m H phase epoch user)
    (noFiles : c.files=[]) (frame : KeptBytes m k W) (layout : WriteLayout c H W)
    (text : ∀ w ∈ W, NumDisjoint (Alloc.sp c.caller+656,user.length+1) w)
    (away : StackApart m [] W) (buffer : ∀ i, (field m stdin 8 64).toNat+i < (field m stdin 16 64).toNat →
      ∀ w ∈ W, Apart m (field m stdin 8 64 + BitVec.ofNat 64 i) 1 w.1 w.2) :
    PipeMemoryAt l c k H phase epoch user ∧
      memLoad k (Alloc.sp c.caller+92) 32=memLoad m (Alloc.sp c.caller+92) 32 ∧ pipeSpent l k=pipeSpent l m := by
  obtain ⟨storage,count⟩ := mem.toStorage.afterWritesAt frame layout.heap layout.slots text layout.tokens
    (mem.quiet.afterWrites frame)
  have inv : PipeStdioInv l (FileHeap.owns H) [] {l.initial with external:=m} := noFiles ▸ mem.stdio
  have next := Prompt.stackWindow inv frame away buffer
  have input := Prompt.inputAfterStack mem.input inv.staticIn frame away buffer
  obtain ⟨_,eq⟩ := frame.eq
  have task : CallsTaskEntry k c.tid := mem.task.of_tasks (by rw [eq]) (by rw [eq])
  refine ⟨⟨storage,noFiles ▸ next,input,mem.userFit,task⟩,count,pipeSpentAfterWrites l frame ?_⟩
  intro p hp w hw
  apply away.streams p _ w hw
  rcases List.mem_cons.mp hp with rfl | h
  · decide
  · obtain rfl := List.mem_singleton.mp h; decide

/-- Run the linked forward pass and greedy sampler at either copy. The output
    continuation begins on the sampled registers and its reconstructed pipe memory. -/
theorem sampleToPipeOutput {K : Knows} {L : Lifting Img.image K} {α : Type}
    {obs : KernelState → Decision → List α} {Q : List α → Thread KernelData → Prop} {acc : List α}
    {l c H phase epoch user s v m arrays W} (memory : PipeMemoryAt l c m H phase epoch user)
    (admits : ForwardSite.Input s v m arrays W) (noFiles : c.files=[]) (stack : List (Frame KernelData))
    (layout : WriteLayout c H ([(word v 4-8,8)]++W))
    (text : ∀ w ∈ [(word v 4-8,8)]++W, NumDisjoint (Alloc.sp c.caller+656,user.length+1) w)
    (apart : StackApart m [] ([(word v 4-8,8)]++W))
    (buffer : ∀ i, (field m stdin 8 64).toNat+i < (field m stdin 16 64).toNat →
      ∀ w ∈ [(word v 4-8,8)]++W, Apart m (field m stdin 8 64+BitVec.ofNat 64 i) 1 w.1 w.2)
    (b : Nat) (next : ∀ out k, ForwardSite.Sampled s v out m → KeptBytes m k ([(word v 4-8,8)]++W) →
      PipeMemoryAt l c k H phase epoch user → memLoad k (Alloc.sp c.caller+92) 32=memLoad m (Alloc.sp c.caller+92) 32 →
      pipeSpent l k=pipeSpent l m → CallsSegment L c.tid obs Q b acc ((s.atPhase .finish Img.place_chat out k).withStack stack)) :
    CallsSegment L c.tid obs Q (modelBudget+b) acc ((ForwardSite.block s v m).withStack stack) := by
  obtain ⟨out,k,⟨j,cost,path⟩,sample,frame⟩ := ForwardSite.sample admits
  obtain ⟨updated,count,price⟩ := memory.afterWrites noFiles frame layout text apart buffer
  have bound := modelPrice admits
  apply (CallsInvariant.steps (fun localAt => ?_) (path.append stack)
    (next out k sample frame updated count price)).mono (by omega)
  exact localAt "chat" _ (ForwardSite.label s) _ ForwardSite.lookup (by cases s <;> rfl)

end ProvableZdr.Llama2c.ChatLoop.Loop
