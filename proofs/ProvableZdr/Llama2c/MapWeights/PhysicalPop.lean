import ProvableZdr.Llama2c.Basic.Contracts
import ProvableZdr.Mallocng.ScratchDepth.Interior.MallocBound
import ProvableZdr.Llama2c.MapWeights.ReceiptBound
import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointFileSites

namespace ProvableZdr.Llama2c.MapWeights
open X86Proofs X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Composition Concrete CallLegs Llama2c.Main.BuildTokenizerSampler Mallocng ScratchDepth.Interior Img

/-- Advance both the page history and heap closure at the physical first RET.
    One application accounts for one invocation, even if schedules revisit its entry. -/
theorem physicalMapperPop {l ds entry start outer now x d ns n} {c : HeapCall} {args t}
    (pre : (mallocSpec replyRule).pre c args start.machine.external)
    (enter : Thread.enterFn image "malloc" args start.machine.external outer = some t)
    (ag : Agrees instrs.lifting start) (run : Running start l.tid t) (only : OnlyTask start.machine l.tid)
    (floor : 0x401100 ≤ (reg start.machine .rsp).toNat)
    (sockets : ∀ id, start.machine.external.socket? id = none) (zombies : NoExternalZombie start.machine.external)
    (path : AllocatorInterior l instrs entry start outer now x)
    (room : (reg (atPrefix l entry) .rsp).toNat + 8 < 2^64)
    (size : (reg start.machine .rdi).toNat = n)
    (prior : MapperPops l ds entry ns) (closed : heapCallsClosed l entry)
    (actual : ReturnedCall l entry (now ++ [d]) (some n)) (pop : poppedAt l entry (now ++ [d])) :
    MapperPops l ds (now ++ [d]) (ns ++ [n]) ∧ heapCallsClosed l (now ++ [d]) := by
  have reach : MallocReach.certificate.InteriorPC l entry start outer := MallocReach.interiorPC replyRule l entry start outer c args t pre enter ag run only floor sockets zombies
  have repeated : WrapperIdentity 0x40639d l entry start outer := MallocReach.wrapperIdentity replyRule l entry start outer c args t pre enter ag run only floor sockets zombies
  have bound : AllocatorStackBound l instrs entry start outer := malloc_stackBound replyRule l entry start outer c args t pre enter ag run only floor sockets zombies
  have anchor : entry <+: now := by
    clear actual pop
    induction path with
    | entryState => exact List.prefix_refl _
    | step _ _ _ ih => exact ih.trans (List.prefix_append _ _)
  have classify : ∀ a, entry <+: a → a <+: now → publicAt l a →
      (atPrefix l a).RIP = 0x40639d ∧ WrapperEntry l entry a ∧ (reg (atPrefix l a) .rdi).toNat = n := by
    intro a lo hi pub
    obtain ⟨z,inside⟩ := ReadCheckpoint.checkpointInteriorPrefix path lo hi
    rcases MallocReach.classify reach inside with ⟨u,_,_,pc⟩ | off
    · have same := repeated inside pc
      have arg := ReadCheckpoint.checkpointWrapperArgument inside ag run only same.history
      rw [←inside.physical.2] at arg
      exact ⟨pc,same,(congrArg BitVec.toNat arg).trans size⟩
    · exact (MallocReach.noPublic off pub).elim
  constructor
  · apply prior.atFirstRet actual closed anchor room
    · intro a lo hi
      obtain ⟨z,inside⟩ := ReadCheckpoint.checkpointInteriorPrefix path lo hi
      exact bound inside
    · intro a lo hi pc req at_ request
      obtain ⟨rip,wrap,bytes⟩ := classify a lo hi ⟨pc,req,at_,request⟩
      have addr := at_.rip.symm.trans rip
      simpa [publicRequest,addr,bytes] using And.intro wrap.rsp request.symm
  · apply closedAtMapperPop closed anchor pop
    intro a lo hi pub
    obtain ⟨_,wrap,_⟩ := classify a lo hi pub
    refine ⟨wrap.rsp,?_⟩
    rw [wrap.rsp]
    generalize addr : reg (atPrefix l entry) .rsp = sp
    have times := wrap.timers
    generalize (atPrefix l entry).external = k at times ⊢
    generalize (atPrefix l a).external = k' at times ⊢
    induction times with
    | refl => rfl
    | expire _ _ _ _ _ ih => exact ih

/-- Build the receipt from the indexed first RET itself. The allocator's
    stack bound rules out every earlier pop, including kernel decisions. -/
theorem mapperReturnReceipt {l entry start outer now x d n} {caller : BitVec 64}
    (path : AllocatorInterior l instrs entry start outer now x)
    (bound : AllocatorStackBound l instrs entry start outer)
    (room : (reg (atPrefix l entry) .rsp).toNat + 8 < 2^64)
    (admitted : AtPC l (atPrefix l entry) 0x40639d)
    (size : (reg (atPrefix l entry) .rdi).toNat = n)
    (saved : Word (atPrefix l entry) (reg (atPrefix l entry) .rsp) 8 caller.toNat)
    (ex : (Ladder.trace Spec.P l.initial (now ++ [d])).ending = .exhausted)
    (pc : AtPC l (atPrefix l (now ++ [d])) caller)
    (pop : poppedAt l entry (now ++ [d])) :
    ReturnedCall l entry (now ++ [d]) (some n) := by
  let key : HeapEntryKey := ⟨entry,some n,caller⟩
  have receipt : OpenHeapCall l key now := by
    clear ex pc pop
    induction path with
    | entryState =>
      apply OpenHeapCall.start _ saved
      exact ⟨_,admitted,by simp [key, publicRequest,size]⟩
    | step prior _ _ ih => exact ih.stepOfStackBound _ (bound prior) room
  apply (receipt.stepOfStackBound d (bound path) room).close _ ex pc pop
  have before : entry.length ≤ now.length := receipt.span.length_le
  simp only [key,List.length_append,List.length_singleton]
  omega

end ProvableZdr.Llama2c.MapWeights
