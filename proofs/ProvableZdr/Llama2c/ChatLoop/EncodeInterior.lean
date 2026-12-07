import ProvableZdr.Llama2c.CallLegs.InvocationReceipts
import ProvableZdr.Llama2c.ChatLoop.EncodeReceipt
import ProvableZdr.Llama2c.ChatLoop.TokenWalk
import ProvableZdr.Mallocng.ScratchDepth.Interior.AllocatorRestart
import ProvableZdr.Mallocng.ScratchDepth.Interior.Observe.Allocators

namespace ProvableZdr.Llama2c.ChatLoop
open X86 X86Proofs X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Composition.Concrete Composition.CallLegs Mallocng Llama2c.BuildTokenizer.Encode EncodeNative

/-- At either encode allocation the pushed PC and arguments identify the native
    cursor for this invocation, including every accepted timer restart. -/
theorem encodeMallocInterior {l : Launch} {ds c w outer H tp keep rule x} (a : Allocation)
    (pre : (mallocSpec rule).pre ⟨a.child c w,heapEnv l,H,tp,keep⟩ w (a.child c w).mem)
    (ag : Agrees Img.instrs.lifting x) (run : Running x l.tid (mallocAt a c w outer))
    (alone : OnlyTask x.machine l.tid) (floor : 0x401100 ≤ (reg x.machine .rsp).toNat)
    (caller : KernelState) (mem : c.mem = caller.external) (kernel : KernelFacts l caller) :
    ScratchDepth.Interior.Observe.Facts l ds x (frames a outer) ∧
      ScratchDepth.Interior.NativeReturn l ds x (frames a outer) (mallocSpec rule)
        ⟨a.child c w,heapEnv l,H,tp,keep⟩ ∧ AllocatorPhysical l ds x (frames a outer) := by
  have store : (a.child c w).mem = x.machine.external := (ScratchDepth.Interior.running_relation ag run).store
  have enter : Thread.enterFn Img.image "malloc" w (a.child c w).mem (frames a outer) =
      some (mallocAt a c w outer) := rfl
  have fr := (a.frame c).trans (KeptBytes.store (a.prepared c) (c.rsp-8) a.guard)
  obtain ⟨_,writes⟩ := fr.eq
  obtain ⟨_,_,staged,_,_⟩ := kernel.staged
  have sockets (id) : x.machine.external.socket? id = none := by
    rw [←store]
    change (memStore (a.prepared c) (c.rsp-8) a.guard).socket? id = none
    rw [writes]
    change c.mem.socket? id = none
    rw [mem]
    exact kernel.socketAbsent id
  have zombies : NoExternalZombie x.machine.external := by
    rw [←store]
    change NoExternalZombie (memStore (a.prepared c) (c.rsp-8) a.guard)
    rw [writes]
    change NoExternalZombie c.mem
    rw [mem]
    exact staged.zombies
  exact mallocAtEntry rule l ds x (frames a outer)
    ⟨a.child c w,heapEnv l,H,tp,keep⟩ w (mallocAt a c w outer)
    (store ▸ pre) (store ▸ enter) ag run alone floor sockets zombies

/-- Each invocation opens its own ledger key at the physical scratch or
    sorted-table allocation. The restart and page guarantee share that key. -/
theorem encodeInvocationEntry {l : Launch} {ds c w outer H tp keep rule x} (a : Allocation)
    (pre : (mallocSpec rule).pre ⟨a.child c w,heapEnv l,H,tp,keep⟩ w (a.child c w).mem)
    (ag : Agrees Img.instrs.lifting x) (run : Running x l.tid (mallocAt a c w outer))
    (alone : OnlyTask x.machine l.tid) (floor : 0x401100 ≤ (reg x.machine .rsp).toNat)
    (caller : KernelState) (mem : c.mem = caller.external) (kernel : KernelFacts l caller)
    (eqn : atPrefix l ds = x.machine) (ex : (Ladder.trace P l.initial ds).ending = .exhausted)
    (room : AllocRoom a c) (args : AllocArgs a c w) (canReturn : (a.child c w).Returnable)
    (top : (a.child c w).rsp.toNat+8 ≤ AddressSpace.userAddressLimit) :
    HeapInvocation.Live l ⟨⟨ds,some a.size.toNat,a.guard⟩,x,frames a outer⟩ ds x ∧
      ScratchDepth.Interior.Observe.Facts l ds x (frames a outer) ∧
      ScratchDepth.Interior.NativeReturn l ds x (frames a outer) (mallocSpec rule)
        ⟨a.child c w,heapEnv l,H,tp,keep⟩ ∧ AllocatorPhysical l ds x (frames a outer) := by
  obtain ⟨facts,restart⟩ := encodeMallocInterior (ds := ds) a pre ag run alone floor caller mem kernel
  have entry : ThreadRel Img.instrs 0 (mallocAt a c w outer) (atPrefix l ds) :=
    eqn ▸ ScratchDepth.Interior.running_relation ag run
  have opened := encodeMallocStart a entry room args canReturn top ex (eqn ▸ run.current) (eqn ▸ run.user)
  have sp : (a.child c w).rsp = reg (atPrefix l ds) .rsp := congrArg (Value.get 64)
    (entry.boundary.at_knows 4 4 (by change (4,4) ∈ entryMap (Img.Fn.malloc.live 0); decide +kernel)).2
  refine ⟨⟨.entryState ex eqn,opened,facts.stackBound,?_⟩,facts,restart⟩
  change (reg (atPrefix l ds) .rsp).toNat+8 < 2^64
  rw [←sp]
  exact Nat.lt_of_le_of_lt top (by decide)

end ProvableZdr.Llama2c.ChatLoop
