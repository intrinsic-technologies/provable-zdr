import ProvableZdr.Mallocng.ScratchDepth.Interior.CompletePrefix
import ProvableZdr.Mallocng.Reply
import LinuxUserProofs.VM.CallContract

namespace ProvableZdr.Mallocng.ScratchDepth.Interior

open X86Proofs X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM

/-- Record precisely the physical pending state and the decision that answers
    it. The accumulator is extended only by the call constructor. -/
private abbrev replyRecord (s : KernelState) (d : Decision) := [(s,d)]

private theorem observations (rs : List (KernelState × Decision)) :
    callsObserved replyRecord rs = rs := by
  induction rs with
  | nil => rfl
  | cons r rs ih => exact congrArg (r :: ·) ih

/-- A reply in the accumulator of a live suffix of this invocation satisfies
    the concrete allocator trace. The endpoint proof supplies its actual raw
    syscall number, arguments and result through `HeapReply.returned`. -/
theorem heapReplyRule_of_prefix {img : Image KernelData} {G : Image.Instrs engineMachine img}
    {S : CallsSpec} {c : S.Ctx} {selected : Option Tid} {rule tid outer}
    (post : ∀ o rs, S.post c o rs → HeapTrace selected rule rs)
    (noExit : ∀ t rs, ¬ S.exit c tid t rs)
    {n acc t} (remaining : CallSteps G.lifting tid replyRecord ExpiryKeeps
      (CallsEnd (K := G.knows) img S c outer tid replyRecord []) n acc t)
    {x : State img} (ag : Agrees G.lifting x) (running : Running x tid t) (only : OnlyTask x.machine tid)
    {r} (already : r ∈ acc) : HeapReply selected r ∧ rule r := by
  obtain ⟨suffix,final,endpoint⟩ := complete_prefix remaining ag running only
  rcases endpoint with ⟨_,_,rs,_,_,_,_,hs,history⟩ | ⟨_,rs,exit,_⟩
  · have seen : r ∈ acc ++ suffix := List.mem_append_left _ already
    rw [history,List.nil_append,observations] at seen
    exact ⟨(post _ rs hs).replies r seen,(post _ rs hs).allowed r seen⟩
  · exact (noExit final rs exit).elim

theorem heapReply_of_prefix {img : Image KernelData} {G : Image.Instrs engineMachine img}
    {S : CallsSpec} {c : S.Ctx} {selected : Option Tid} {rule tid outer}
    (post : ∀ o rs, S.post c o rs → HeapTrace selected rule rs)
    (noExit : ∀ t rs, ¬ S.exit c tid t rs)
    {n acc t} (remaining : CallSteps G.lifting tid replyRecord ExpiryKeeps
      (CallsEnd (K := G.knows) img S c outer tid replyRecord []) n acc t)
    {x : State img} (ag : Agrees G.lifting x) (running : Running x tid t) (only : OnlyTask x.machine tid)
    {r} (already : r ∈ acc) : HeapReply selected r :=
  (heapReplyRule_of_prefix post noExit remaining ag running only already).1

end ProvableZdr.Mallocng.ScratchDepth.Interior
