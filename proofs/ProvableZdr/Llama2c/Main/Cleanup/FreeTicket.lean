import ProvableZdr.Llama2c.CallLegs.InvocationReceipts
import ProvableZdr.Mallocng.ScratchDepth.Interior.AllocatorFacts
import ProvableZdr.Llama2c.Main.Cleanup.Receipts

namespace ProvableZdr.Llama2c.Main.Cleanup
open X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Composition.Concrete Composition.CallLegs Mallocng

/-- The saved caller word identifies this invocation even when another
    release later executes the same CALL instruction. -/
def freeInvocation (entry : List Decision) (x : State Img.image) (stack : List (Frame KernelData))
    (caller : BitVec 64) : HeapInvocation := ⟨⟨entry,none,caller⟩,x,stack⟩

theorem openFreeInvocation {l entry x stack caller rule} {c : HeapCall} {args t}
    (pre : (freeSpec rule).pre c args x.machine.external)
    (enter : Thread.enterFn Img.image "free" args x.machine.external stack=some t)
    (ag : Agrees Img.instrs.lifting x) (run : Running x l.tid t) (only : OnlyTask x.machine l.tid)
    (floor : 0x401100≤(reg x.machine .rsp).toNat) (sockets : ∀ id, x.machine.external.socket? id=none)
    (zombies : NoExternalZombie x.machine.external)
    (ex : (Ladder.trace P l.initial entry).ending=.exhausted) (at_ : atPrefix l entry=x.machine)
    (pc : AtPC l (atPrefix l entry) Cut.freeSampler.pc)
    (word_ : Word (atPrefix l entry) (reg (atPrefix l entry) .rsp) 8 caller.toNat)
    (room : (reg (atPrefix l entry) .rsp).toNat+8<2^64) :
    (freeInvocation entry x stack caller).Live l entry x ∧
    ScratchDepth.Interior.AllocatorMprotectAnon l entry x stack := by
  obtain ⟨depth,protect⟩ := ScratchDepth.Interior.free_interiorFacts rule l entry x stack c args t pre enter ag run only floor sockets zombies
  exact ⟨⟨.entryState ex at_,OpenHeapCall.start ⟨_,pc,rfl⟩ word_,depth,room⟩,protect⟩

/-- The annotated RET supplies the actual output and the ticket's successor.
    Sealing the ticket returns both the paid heap interval and the remaining
    invocation ledger to the caller. -/
theorem sealFreeInvocation {l row entry start stack caller source z i y active pending H o rs rule} {c : HeapCall}
    (ledger : let r : InvocationReturn := ⟨freeInvocation entry start stack caller,source,z,.run i,y⟩
              InvocationLedger l row r.finish y active (r::pending))
    (pc : AtPC l (atPrefix l (source++[.run i])) caller)
    (popped : BuildTokenizerSampler.poppedAt l entry (source++[.run i]))
    (before : HeapAt l entry H) (env : c.E=heapEnv l) (heap : c.H=H)
    (memory : o.store=(atPrefix l (source++[.run i])).external)
    (post : (freeSpec rule).post c o rs) :
    InvocationLedger l row (source++[.run i]) y active pending ∧
    ∃ J, Released l entry (source++[.run i]) H J ∧ HeapAt l (source++[.run i]) J ∧
      HeapPost c o J freeScratch none ∧ J.allocs=H.allocs.filter (·.1 != word c.call.args 7) ∧
      BytesKept c.call.mem o.store J.allocs := by
  obtain ⟨receipt,rest⟩ := ledger.seal ⟨pc,popped⟩
  obtain ⟨_,J,hp,allocs,bytes⟩ := post
  have released : Released l entry (source++[.run i]) H J :=
    ⟨receipt,popped.2,by rw [←memory,←env]; exact hp.inv,heap ▸ hp.dataBase,heap ▸ hp.charge⟩
  exact ⟨rest,J,released,released.heap before,hp,heap ▸ allocs,bytes⟩

end ProvableZdr.Llama2c.Main.Cleanup
