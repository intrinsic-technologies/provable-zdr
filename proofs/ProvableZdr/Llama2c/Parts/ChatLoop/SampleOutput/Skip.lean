import ProvableZdr.Llama2c.Parts.ChatLoop.SampleOutput.Handoff

namespace ProvableZdr.Llama2c.Parts.ChatLoop.SampleOutput
open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Concrete CallLegs Llama2c.ChatLoop Mallocng Parts.Chat
open Parts.Chat.NativePrompt Llama2c.Main.BuildTokenizerSampler ScratchDepth.Interior

theorem skipOutput {l ds H t out p x store phase epoch user}
    (transport : PureTransport l ds) (f : CounterFacts l ds H t out)
    (mem : Loop.ReservedPipeMemoryAt l ((chatActivationAt l ds H).loop t.tokens)
      store t.J phase epoch user (t.pos+1))
    (count : memLoad store (Alloc.sp (chatActivationAt l ds H).caller + 92) 32 = Assistant.length t.v)
    (spent : Loop.pipeSpent l store ≤ prefixLimit t.pos + Output.guideBytes t.pos t.fresh)
    (run : Running x l.tid ((t.site.atPhase .finish Img.place_chat out store).withStack mainCaller))
    (mark : Mark l ds t.J t.visits p x) (pending : Output.pending out = true)
    (ordinary : Output.eos t.site out = false) :
    Chunk .output l ds t.J t.visits (StageAt l ds H .limit) p x := by
  have fit := mem.capacity
  rw [show memLoad store (Alloc.sp ((chatActivationAt l ds H).loop t.tokens).caller + 92) 32 =
      Assistant.length t.v from count] at fit
  have i := f.selected.indexBound
  obtain ⟨w,path,passed⟩ := route t.site out store (by rw [f.index]; omega) (by rw [f.length]; omega)
  rw [pending,ordinary] at path
  rw [pending] at passed
  have eq : store = x.machine.external := (running_relation mark.agrees run).store
  have pers := eq ▸ mark.persistent
  have apart : Basic.Space.FilesApart store := eq ▸ mark.phys.kernel.filesApart
  obtain ⟨n,_,walk⟩ := path apart
  change Walk n _ ((Output.atAction t.site .next w store []).withStack mainCaller) at walk
  cases n with
  | zero =>
    have labels {a b} (walk : Walk 0 a b) : a.label = b.label := by cases walk; rfl
    have neq : t.site.label .finish ≠ Output.nextLabel t.site := by cases t.site <;> decide
    exact (neq (labels walk)).elim
  | succ n =>
    apply Chunk.ofPure
    apply mapChunk (transport mark.cursor run walk.steps (walk.purePath apart))
    rintro q y ⟨cur,atEnd,elapsed⟩
    have held := heldTimes pers mem elapsed
    apply f.limit (Loop.afterSkip passed f.sampled.token) held ((loadTimes elapsed _ _).trans count)
    · have budget := f.cost (piece := 0) (by decide)
      rw [pending,ordinary] at budget
      rw [spentTimes elapsed]
      exact Nat.le_trans spent (by simpa [Output.action,Output.actionBytes] using budget)
    · exact atEnd
    · apply cur.mark (pers.afterTimers elapsed) held.heap
      rw [loadTimes elapsed,eq]
      exact mark.sorted

end ProvableZdr.Llama2c.Parts.ChatLoop.SampleOutput
