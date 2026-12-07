import ProvableZdr.Llama2c.ChatLoop.Output.GuideReturn
import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.Expiry
import ProvableZdr.Mallocng.AllocMeta.Frame

namespace ProvableZdr.Llama2c.ChatLoop.Loop
open X86 X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.VM Composition Musl.Stdio

private theorem timedRep {m p kind} (h : FileRep m p kind) (file st dl tm) :
    FileRep (expiredKernel m file st dl tm) p kind := {
  nonnull := h.nonnull
  readable := h.readable
  writable := h.writable
  descriptor := h.descriptor
  getlnUnused := h.getlnUnused
  lock := h.lock
  stderrLbf := h.stderrLbf
  flags := h.flags
  callbacks := h.callbacks
  buf := h.buf
  size := h.size
  bufLow := h.bufLow
  bufRead := h.bufRead
  bufWrite := h.bufWrite
  readBounds := h.readBounds
  writeBounds := h.writeBounds
  noPendingWrite := h.noPendingWrite
  noPendingRead := h.noPendingRead
}

private theorem timedLinks {m : KernelData} {fs prev head} (h : Linked m prev head fs) (file st dl tm) :
    Linked (expiredKernel m file st dl tm) prev head fs := by
  induction fs generalizing prev head with
  | nil => exact h
  | cons f fs ih => exact ⟨h.1,h.2.1,ih h.2.2⟩

theorem stdioAfterTimers {l : Launch} {H fs m k}
    (h : PipeStdioInv l (FileHeap.owns H) fs {l.initial with external:=m}) (elapsed : TimersExpired m k) :
    PipeStdioInv l (FileHeap.owns H) fs {l.initial with external:=k} := by
  induction elapsed with
  | refl => exact h
  | @expire m _ file desc st dl tm found target armed _ ih =>
    apply ih
    refine ⟨timedRep h.staticIn ..,timedRep h.staticOut ..,timedRep h.staticErr ..,h.references,
      Main.BuildTokenizerSampler.pipeFrameAfterExpiry dl tm h.pipes found target,h.stderrLbf,h.noThreads,h.needLocks,h.listLock,
      h.listHead,timedLinks h.links ..,h.distinct,h.kinds,h.two,?_,h.slotsApart,h.staticApart,?_,
      Main.BuildTokenizerSampler.cutChargeAfterExpiry dl tm h.budget⟩
    · intro f mem
      obtain ⟨kind,owns,rep,table,fd,description,selected,entry,get,tag⟩ := h.heapFiles f mem
      exact ⟨kind,owns,timedRep rep ..,table,fd,description,selected,entry,
        expiredKernel_static m fd.openFileId description get (.inl ⟨_,tag⟩) file desc st dl tm found target,tag⟩
    · obtain ⟨n,window⟩ := h.input
      exact ⟨n,Guide.windowAfterTimers (.expire tm found target armed (.refl _)) window⟩

/-- Preserve all caller memory and the unread stdin suffix when a timer fires
    between the local FILE result and its physical return to chat. -/
theorem PipeMemoryAt.afterTimers {l c m k H phase epoch user}
    (h : PipeMemoryAt l c m H phase epoch user) (elapsed : TimersExpired m k) :
    PipeMemoryAt l c k H phase epoch user := by
  induction elapsed with
  | refl => exact h
  | @expire m _ file desc st dl tm found target armed _ ih =>
    apply ih
    have time := TimersExpired.expire tm found target armed (.refl _)
    exact ⟨⟨⟨h.room.read,h.room.write,h.room.injective⟩,h.steps,⟨h.saves.bank,h.saves.ret⟩,h.array,
      h.transformer,h.tokenizer,h.previousUser,h.rendered,h.format,h.allocated,h.heap.expired,
      h.sys.expiredKernel tm found target armed,h.injective,h.quiet.afterExpiry time,
      h.userText,h.arrayRead,h.capacity,⟨h.tokensValid.length,h.tokensValid.read,h.tokensValid.vocab⟩⟩,
      stdioAfterTimers h.stdio time,Guide.windowAfterTimers time h.input,h.userFit,
      h.task.of_tasks rfl rfl⟩

end ProvableZdr.Llama2c.ChatLoop.Loop
