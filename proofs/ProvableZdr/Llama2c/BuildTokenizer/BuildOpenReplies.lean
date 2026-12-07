import ProvableZdr.Llama2c.BuildTokenizer.BuildFailureReplies

namespace ProvableZdr.Llama2c.BuildTokenizer.Build
open X86 X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.VM Musl.Stdio Musl.Fmt.Print

private theorem fileWriterReplies {ctx o log} (h : fileWriterSpec.post ctx o log) : SafeLog log := by
  obtain ⟨kind,ctx⟩ := ctx
  cases kind with
  | fitting =>
    obtain ⟨_,_,rfl⟩ := h
    exact fun _ hr => (List.not_mem_nil hr).elim
  | direct =>
    obtain ⟨⟨_,_,_,_,_,_,written⟩,_⟩ := h
    exact writerReplies written
  | line =>
    obtain ⟨⟨_,_,_,_,_,_,_,_,_,written,_⟩,_⟩ := h
    exact writerReplies written

private theorem emittedReplies {s f chunks log} (h : WriterTrace s fileWriterSpec f chunks log) : SafeLog log := by
  induction h with
  | nil => exact fun _ hr => (List.not_mem_nil hr).elim
  | @cons kind ctx d bs o log chunks rest args pre post tail ih =>
    apply safeAppend _ ih
    cases kind with
    | direct => exact fileWriterReplies post
    | padZero =>
      obtain ⟨_,_,_,_,written,_⟩ := post
      exact fileWriterReplies written

/-- The tokenizer's failed-open fprintf produces the writer histories of
    its emitted chunks followed by the actual temporary-buffer flush. -/
theorem openMessageReplies {session v m log} (h : Reported .openFile session v m log) : SafeLog log := by
  obtain ⟨_,_,_,_,_,_,mid,_,body,_⟩ := h
  obtain ⟨_,_,_,_,_,_,_,prior,_,_,tail,_,before,_,_,flush,rfl,_⟩ := body
  obtain ⟨_,_,sent,left,_,trace,_⟩ := before
  exact safeAppend (emittedReplies trace) (writevReplies flush)

end ProvableZdr.Llama2c.BuildTokenizer.Build
