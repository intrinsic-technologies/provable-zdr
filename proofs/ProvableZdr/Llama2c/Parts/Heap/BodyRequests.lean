import ProvableZdr.Llama2c.Parts.ChatNativeRules

namespace ProvableZdr.Llama2c.Parts.Heap

open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Concrete CallLegs Llama2c.ChatLoop Mallocng Parts.Chat

open ScratchDepth.Interior

namespace BodyRequests

private theorem pendingArguments {s : KernelState} {tid task e nr check}
    (current : s.external.current = some tid) (found : s.external.task? tid = some task)
    (phase : task.phase = .syscall e) (made : MadeCall s nr check) :
    e.context.get .rax &&& 0xffffffff = nr ∧ check (Engine.syscallArguments e.context) := by
  obtain ⟨tid', ref, lookup, num, args⟩ := made
  obtain rfl := Option.some.inj (current.symm.trans ref.selected)
  obtain ⟨_, seen, _, entry⟩ := pendingSyscall?_of current found phase
  obtain rfl := Option.some.inj (seen.symm.trans lookup)
  rw [entry, syscallNumber_eq] at num
  rw [entry] at args
  exact ⟨num, args⟩

end BodyRequests

/-- Classify a pending allocator syscall from its admitted native walk. -/
theorem bodyRequests {l ds H} (cut : CutState l .chat ds H)
    (here : Here Concrete.carry l .chat (atPrefix l ds))
    (header : AllocatorHeaderOutside l ds) (low : AllocatorLowPages l ds) : BodyRequests l ds := by
  intro q x r active body
  obtain ⟨i, tid, _, _, states⟩ := body.walked
  have state := (states body.inside).1
  refine ⟨fun _ pipe => (Llama2c.Main.BuildTokenizerSampler.heapWalkNoRequest tid state pipe).elim, ?_⟩
  rintro e _ _ ⟨task, found, phase⟩
  cases state with
  | user _ run _ _ _ _ _ _ =>
    obtain ⟨_, seen, user⟩ := run.user
    rw [tid, found] at seen
    cases seen
    rw [user] at phase
    contradiction
  | pending facts keeps call replies tail held callers =>
    obtain ⟨answers, z, go⟩ := (replies _ _ _ call).some
    have reply := WalkState.acceptedReply (i := i) (.pending facts keeps call replies tail held callers) go
    have current : x.machine.external.current = some l.tid := tid ▸ call.pending.current
    obtain ⟨v, k, record | record | record | record⟩ := reply.returnedAtSite
    all_goals
      obtain ⟨raw, policy, made, _⟩ := record
      obtain ⟨num, eqRaw⟩ := BodyRequests.pendingArguments current found phase made
    · apply ChatNonPipeSyscall.brk num
      simpa only [num, Syscalls.Memory.Brk.number] using (low body.admitted body.inside).2 found phase (.inl num)
    · apply ChatNonPipeSyscall.mmap num (eqRaw.symm ▸ policy)
      simpa only [num, Syscalls.Memory.Mmap.number] using (low body.admitted body.inside).2 found phase (.inr num)
    · exact .mprotect num (eqRaw.symm ▸ policy)
    · exact .munmap num (header body.admitted body.inside found phase (.inl num))

end ProvableZdr.Llama2c.Parts.Heap
