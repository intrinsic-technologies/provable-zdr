import ProvableZdr.Llama2c.Musl.Stdio.PipeInv
import ProvableZdr.Llama2c.Game.Carry

namespace ProvableZdr.Llama2c.Main.BuildTokenizerSampler
open X86Proofs LinuxUser LinuxUserProofs Composition Concrete Musl.Stdio

namespace BeforeChat

theorem atLaunch (l : Launch) : BeforeChat l.initial.external := by
  have data := LaunchImage.dataAtLaunch l.ok.loaded
  constructor
  · simp (disch := decide) only [field, data.load]
    decide +kernel
  · exact (PipeStdioInv.atLaunch l (fun _ _ _ => False)).stderrLbf

end BeforeChat

theorem Pristine.atLaunch (l : Launch) : Pristine l l.initial := by
  have data := LaunchImage.dataAtLaunch l.ok.loaded
  obtain ⟨_,_,_,_,source,_,found,empty,_,_⟩ := l.ok.queues
  refine ⟨source,(BeforeChat.atLaunch l).empty,?_⟩
  have sink : Spec.Llama2c.pipeBytes l.initial l.ports.sink = [] := by
    simp [Spec.Llama2c.pipeBytes,found,empty]
  simp (disch := decide) only [sink, List.length_nil, stdoutPending, stderrPending, filePending, data.load]
  decide +kernel

/-- Both builder FILEs are closed at the call to chat. The current source
queue and empty libc input window determine B's phase-free stdin cursor. -/
theorem stdioAtChat {l : Launch} {s : KernelState} {H : Mallocng.HeapState}
    {base} (streams : Concrete.StdioInv l s H) (locals : MainLocalsMem l H s base) :
    PipeStdioInv l (FileHeap.owns H) [] s := by
  have before := locals.beforeChat
  refine {
    staticIn := streams.staticIn, staticOut := streams.staticOut, staticErr := streams.staticErr
    references := streams.references, pipes := streams.endpoints, stderrLbf := before.lineBuffer
    noThreads := streams.threads, needLocks := streams.locks, listLock := streams.listLock
    listHead := streams.listHead, links := locals.noFiles
    distinct := .nil, kinds := .nil, two := by decide, heapFiles := by simp
    slotsApart := by simp, staticApart := by simp, input := ?_, budget := streams.budget }
  obtain ⟨consumed, _, source⟩ := streams.input
  refine ⟨consumed, [], ⟨?_, by simp, by simp⟩, source⟩
  simpa only [List.length_nil, Nat.add_zero] using congrArg BitVec.toNat before.empty.symm


/-- The heap witness chosen at the reached chat CALL supplies both S's object
slot and B's pipe-backed FILEs. The pre-chat input queue and zero charge are
those of this same machine state. -/
theorem chatResourcesAt {l ds H} (cut : CutState l .chat ds H) :
    let s := atPrefix l ds
    ChatLoop.ChatSlot l H s ∧ PipeStdioInv l (FileHeap.owns H) [] s ∧ Pristine l s := by
  have slot : ChatLoop.ChatSlot l H (atPrefix l ds) := cut.extra
  exact ⟨slot,stdioAtChat cut.files slot.locals,slot.locals.pristine⟩

end ProvableZdr.Llama2c.Main.BuildTokenizerSampler
