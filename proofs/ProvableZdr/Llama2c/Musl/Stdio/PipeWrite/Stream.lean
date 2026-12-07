import ProvableZdr.Llama2c.Musl.Stdio.PipeWrite.Fwrite
import ProvableZdr.Llama2c.Musl.Stdio.WriteInvTarget

namespace ProvableZdr.Llama2c.Musl.Stdio.PipeWrite
open X86 X86Proofs X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM WriteRequest

/-- At the reset instruction, normalization of a pipe reply has touched only
the writer stack and errno. This covers error and successful replies. -/
theorem Post.beforeReset {c fd id tid before raw k resumed v out}
    (h : Post c fd id tid before raw k resumed v out) (input : Input c fd) (scratch : Scratch c)
    (apart : ∀ w∈errnoRanges c, Apart c.mem (file c) fileBytes w.1 w.2) :
    ∃ m, Memory.space m=Memory.space c.mem ∧
      (∀ off bits, 0<bits/8 → off+bits/8≤fileBytes → field m (file c) off bits=field c.mem (file c) off bits) ∧
      (out.store=failed c m ∨ out.store=completed c m) := by
  obtain ⟨prior,times,entered⟩ := h.entered
  have beforeMem := entered.memory (entered.current.symm.trans h.current)
  have afterMem := h.phase.memory (h.effect.memory.1.trans h.current)
  have hs := afterMem.1.trans (h.effect.memory.2.2.2.2.2.2.trans (beforeMem.1.trans times.memory.1))
  have hb := afterMem.2.trans (h.effect.memory.2.2.2.2.1.trans (beforeMem.2.trans times.memory.2.1))
  have view : Memory.space resumed=Memory.space c.mem := (congrArg (·.getD {}) hs).trans (frame c).space
  obtain ⟨m,fr,_,_,store⟩ := h.returned.store
  have errors := scratch.replyRanges h.loop.sp (congrArg Prod.fst h.loop.controls) hs hb
  refine ⟨m,fr.space.trans view,?_,?_⟩
  · intro off bits nz hi
    have read := input.access.readAt off (bits/8) hi nz
    apply (fr.load read.1 ?_).trans ((Musl.memLoad_of_memory hs hb _ _).trans ((frame c).load read.1 ?_))
    · intro w hw
      exact Apart.of_space' view (input.access.apartFrame (apart w (errors w hw)).symm off (bits/8) hi nz).symm
    · intro w hw; obtain ⟨q,_,rfl⟩ := List.mem_map.mp hw
      exact (input.access.apartFrame (input.apart q.1) off (bits/8) hi nz).symm
  · rw [store]; split <;> simp

/-- The native pipe callback returns a drained, represented output FILE. -/
theorem Post.stream {c fd id tid before raw k resumed v out kind}
    (h : Post c fd id tid before raw k resumed v out) (input : Input c fd) (scratch : Scratch c)
    (rep : FileRep c.mem (file c) kind) (which : kind=.stdout ∨ kind=.stderr)
    (apart : ∀ w∈errnoRanges c, Apart c.mem (file c) fileBytes w.1 w.2) :
    FileRep out.store (file c) kind ∧ pending out.store (file c)=0 :=
  streamAfterReset rep which input.access (h.keeps scratch).1 (h.beforeReset input scratch apart)

end ProvableZdr.Llama2c.Musl.Stdio.PipeWrite
