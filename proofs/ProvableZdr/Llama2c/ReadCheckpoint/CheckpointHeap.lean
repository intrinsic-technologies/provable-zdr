import ProvableZdr.Llama2c.CallLegs.AllocatorInterior
import ProvableZdr.Llama2c.CallLegs.AnnotatedCall

namespace ProvableZdr.Llama2c.ReadCheckpoint
open X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.Platform Spec Spec.Llama2c Composition Concrete Mallocng

open X86Proofs.VM X86Proofs.Lift LinuxUserProofs.VM

/-- The indexed reader track retains both the open receipt and the
    physical interior of this precise FILE allocator invocation. -/
structure CheckpointAllocatorInterior {img : Image KernelData} (l : Launch)
    (G : Image.Instrs engineMachine img) (k : CallLegs.HeapEntryKey)
    (start : State img) (stack : List (Frame KernelData))
    (now : List Decision) (x : State img) : Prop where
  receipt : CallLegs.OpenHeapCall l k now
  inside : CallLegs.AllocatorInterior l G k.entry start stack now x

theorem CheckpointAllocatorInterior.start {img : Image KernelData} {l : Launch}
    {G : Image.Instrs engineMachine img} {k : CallLegs.HeapEntryKey} {start : State img}
    {stack : List (Frame KernelData)}
    (openCall : CallLegs.OpenHeapCall l k k.entry)
    (live : (Ladder.trace P l.initial k.entry).ending = .exhausted)
    (entry : atPrefix l k.entry = start.machine) :
    @CheckpointAllocatorInterior img l G k start stack k.entry start :=
  ⟨openCall, .entryState live entry⟩

theorem CheckpointAllocatorInterior.step {l img G k start stack now x d y}
    (h : @CheckpointAllocatorInterior img l G k start stack now x)
    (bound : CallLegs.AllocatorStackBound l G k.entry start stack)
    (room : (reg (atPrefix l k.entry) .rsp).toNat + 8 < 2^64)
    (before : ¬ CallLegs.AllocatorRetDecision l stack x d)
    (go : (linuxUserVM img G.knows).step x d = .next y []) :
    CheckpointAllocatorInterior l G k start stack (now ++ [d]) y :=
  ⟨h.receipt.stepOfStackBound d (bound h.inside) room, h.inside.step before go⟩

theorem checkpointAllocatorReceipt {l img G k start stack now x d}
    (h : @CheckpointAllocatorInterior img l G k start stack now x)
    (bound : CallLegs.AllocatorStackBound l G k.entry start stack)
    (room : (reg (atPrefix l k.entry) .rsp).toNat + 8 < 2^64)
    (later : k.entry.length < (now ++ [d]).length)
    (ex : (Ladder.trace P l.initial (now ++ [d])).ending = .exhausted)
    (pc : AtPC l (atPrefix l (now ++ [d])) k.caller)
    (pop : Llama2c.Main.BuildTokenizerSampler.poppedAt l k.entry (now ++ [d])) :
    ReturnedCall l k.entry (now ++ [d]) k.request :=
  (h.receipt.stepOfStackBound d (bound h.inside) room).close later ex pc pop

/-- At the first public malloc RET, pay the actual FILE request once in both
    the physical ledger and the schedule needed by the mapper. -/
theorem checkpointMallocPop {l a b J o depth} {c : HeapCall}
    (before : HeapAt l a c.H) (initial : BudgetAt l .checkpoint c.H)
    (env : c.E = heapEnv l) (bytes : (word c.call.args 7).toNat = 1264)
    (ret : ReturnedCall l a b (some 1264)) (post : HeapPost c o J depth)
    (mem : o.store = (atPrefix l b).external) (rax : word o.values 0 = reg (atPrefix l b) .rax) :
    HeapAt l b J ∧ BudgetAt l .weights J := by
  have inv := post.inv
  rw [env] at inv
  have charge := post.charge
  rw [bytes] at charge
  refine ⟨CallLegs.heapAtAnnotatedPop before ret mem rax inv post.dataBase charge, ?_⟩
  change c.H = firstHeap l at initial
  change Budget.Ordinary (firstHeap l) J [1264] 0
  exact .fixed (initial ▸ Budget.Ordinary.nil _) charge

/-- fclose returns the FILE to the allocator. The free receipt updates the
    heap while leaving the one-element allocation schedule unchanged. -/
theorem checkpointFreePop {l a b J o depth} {c : HeapCall}
    (before : HeapAt l a c.H) (scheduled : BudgetAt l .weights c.H)
    (env : c.E = heapEnv l) (ret : ReturnedCall l a b none)
    (post : HeapPost c o J depth none)
    (mem : o.store = (atPrefix l b).external) (rax : word o.values 0 = reg (atPrefix l b) .rax) :
    HeapAt l b J ∧ BudgetAt l .weights J := by
  have inv := post.inv
  rw [env] at inv
  exact ⟨CallLegs.heapAtAnnotatedPop before ret mem rax inv post.dataBase post.charge,
    Budget.Ordinary.free scheduled post.charge⟩

end ProvableZdr.Llama2c.ReadCheckpoint
