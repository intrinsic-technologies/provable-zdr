import ProvableZdr.Llama2c.ChatLoop.Output.Balance
import ProvableZdr.Llama2c.Musl.Stdio.PutcharBuffered
import ProvableZdr.Llama2c.Musl.Stdio.PutcharInv

namespace ProvableZdr.Llama2c.ChatLoop.Output
open X86 X86Proofs LinuxUser LinuxUserProofs Musl.Stdio

/-- Direct putchar appends one byte to the stdout window. Only its cursor
    and that byte are written; the other FILE's pending bytes are retained. -/
theorem bufferedNewlineCost {c o s files} (post : Putchar.BufferedPost c o) (h : Putchar.BufferedRoom c)
    (away : OutputRetained c.mem stdout files (Putchar.writes c)) :
    outputUsed s o.store ≤ outputUsed s c.mem+1 := by
  have fr : KeptBytes c.mem o.store (Putchar.writes c) := post.memory ▸ Putchar.frame c
  have cursor := h.rep.advanceOutput (.inl rfl) fr.space 1 h.window.2.1 h.window.2.2 post.position (by
    intro off bits lo hi outside
    apply fr.load (h.file.readAt off _ hi lo).1
    intro w hw; simp only [Putchar.writes,List.mem_cons,List.not_mem_nil,or_false] at hw
    rcases hw with rfl|rfl
    · exact h.file.apartAt off _ 40 8 hi (by decide) lo (by decide) outside
    · exact (h.file.apartFrame h.byteFile off _ hi lo).symm)
  obtain ⟨_,eq⟩ := fr.eq
  have delivered : written s o.store=written s c.mem := by rw [eq]; rfl
  exact away.cost (.inl rfl) (fun _ _ => fr.load) (by rw [delivered,cursor.2]; simp [Nat.add_assoc])

/-- On first use putchar can establish the write window inside __overflow
    and buffer the character there. No tty write is charged for setup. -/
theorem slowBufferedNewlineCost {c o s H files phase}
    (post : Putchar.slowBufferSpec.post c o) (h : Putchar.SlowBuffer c)
    (geo : ∀ inner, Putchar.Tail c inner → Overflow.SetupRoom inner files ∧
      OutputRetained inner.mem (Overflow.fp inner) files (Overflow.putWrites inner))
    (inv : StdioInv s (FileHeap.owns H) files phase c.mem) :
    outputUsed s o.store ≤ outputUsed s c.mem+1 := by
  obtain ⟨_,_,inner,tail,body⟩ := post
  obtain ⟨g,put⟩ := geo inner tail
  have ready := h.core inner tail
  have initial : StdioInv s (FileHeap.owns H) files phase inner.mem := tail.memory ▸ inv
  have start := costOfRoom initial.budget (fun k room => (g.preserve ready.entry initial (n:=k) room).2)
  have state := (g.preserve ready.entry initial (n:=0) (by simpa [OutputRoom] using initial.budget)).1
  have fr : KeptBytes (Overflow.setup inner) o.store (Overflow.putWrites inner) := body.memory ▸ Overflow.putFrame inner
  obtain ⟨_,eq⟩ := fr.eq
  have delivered : written s o.store=written s (Overflow.setup inner) := by rw [eq]; rfl
  have pendingEq : Musl.Stdio.pending o.store (Overflow.fp inner)=Musl.Stdio.pending (Overflow.setup inner) (Overflow.fp inner)+1 := by
    rcases g.stream with which|which
    · exact (body.stream ready (which ▸ state.staticOut) (.inl rfl)).2
    · exact (body.stream ready (which ▸ state.staticErr) (.inr rfl)).2
  have cost := (put.ofSpace (Overflow.setupFrame inner).space).cost g.stream (fun _ _ => fr.load)
    (n:=1) (by rw [delivered,pendingEq]; omega)
  rw [tail.memory] at start
  omega

/-- The overflow writer is called with one fresh byte. Its postcondition
    bounds the delivered-plus-pending increment on every reply, including an
    error that follows a partial write. -/
theorem writerNewlineCost {c first o rs s H files phase} (post : Putchar.WritePost c first o rs)
    (h : Putchar.SlowWrite c first)
    (geo : ∀ inner, Putchar.Tail c inner → Overflow.WriterRoom inner first s files)
    (inv : StdioInv s (FileHeap.owns H) files phase c.mem) :
    outputUsed s o.store ≤ outputUsed s c.mem+1 := by
  obtain ⟨_,_,inner,tail,_,_,v,a,mid,live,child,ready,body,_,store,_⟩ := post
  have g := geo inner tail
  have entry := (h.core inner tail).entry
  have initial : StdioInv s (FileHeap.owns H) files phase inner.mem := tail.memory ▸ inv
  have start := costOfRoom initial.budget (fun k room => (g.toSetupRoom.preserve entry initial (n:=k) room).2)
  have state := (g.toSetupRoom.preserve entry initial (n:=0) (by simpa [OutputRoom] using initial.budget)).1
  have push : KeptBytes (Overflow.setup inner) (WriterCase.caller first a).mem [(Overflow.childSlot inner,8)] :=
    child.memory ▸ KeptBytes.store _ _ _
  have apart := g.stack.restrict (Overflow.setupFrame inner).space (fun w (hw : w∈[(Overflow.childSlot inner,8)]) =>
    List.mem_append_right _ hw)
  have pushCost := costOfRoom state.budget (fun _ => apart.outputRoom push state)
  have writer := WriterCase.cost ready body (g.writer v a live child ready) (state.afterStack push apart)
  rw [child.count] at writer
  rw [tail.memory] at start
  rw [store]
  exact Nat.le_trans writer (Nat.add_le_add_right (Nat.le_trans pushCost start) 1)

end ProvableZdr.Llama2c.ChatLoop.Output
