import ProvableZdr.Llama2c.RunState.Machine.FrontEntry
import ProvableZdr.Llama2c.RunState.Machine.TailLedger

namespace ProvableZdr.Llama2c.RunState.Machine
open X86Proofs X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Img Spec Composition Composition.Concrete Composition.CallLegs Mallocng ScratchDepth.Interior

/-- Feed the admission from the physical front to the actual nested RET.
    This reuses the original malloc arguments, enclosing ledger and physical heap. -/
theorem returnToClearing {l row ds start now x y i args target aliases t o} {root : HeapInvocation}
    (f : Field) (c : HeapCall)
    (opened : NestedAdmission l args c (.call "calloc" 3 (some ⟨64,Calloc.mallocPC⟩)::root.stack) target start)
    (ag : Agrees instrs.lifting start) (single : OnlyTask start.machine l.tid)
    (floor : 0x401100≤(reg start.machine .rsp).toNat) (sockets : ∀ id,start.machine.external.socket? id=none)
    (zombies : NoExternalZombie start.machine.external) (size : (word args 7).toNat=f.bytes) (env : c.E=heapEnv l)
    (account : HeapAt l ds c.H)
    (ledger : InvocationLedger l row ds start (aliases++[root]) [])
    (matching : ∀ a∈aliases, SameCaller l root a) (keys : ∀ a∈aliases++[root], FieldKey l f a)
    (inner : let a : HeapInvocation := ⟨⟨ds,some f.bytes,Calloc.mallocPC⟩,start,
      .call "calloc" 3 (some ⟨64,Calloc.mallocPC⟩)::root.stack⟩
      a.Live l ds start)
    (inside : AllocatorInterior l instrs ds start (.call "calloc" 3 (some ⟨64,Calloc.mallocPC⟩)::root.stack) now x)
    (source : Agrees instrs.lifting x) (running : Running x l.tid t)
    (ret : ReturnThread image (.call "calloc" 3 (some ⟨64,Calloc.mallocPC⟩)::root.stack) o t)
    (go : (linuxUserVM image instrs.knows).step x (.run i)=.next y []) :
    let last := now++[.run i]
    TailLedger l f row root aliases last y ∧ ReturnedCall l ds last (some f.bytes) ∧ ∃ J, HeapAt l last J := by
  intro last
  have atStart := inner.inside.physical.2
  have mem : c.call.mem=(atPrefix l ds).external := by
    rw [atStart];exact opened.pre.1.holds.2.symm
  have rsp : c.call.rsp=reg (atPrefix l ds) .rsp := by
    rw [atStart]
    change word c.call.args 4=_
    rw [←opened.pre.1.holds.1]
    exact (mallocEntryRegisters opened.entered ag opened.running).2.1
  obtain ⟨ns,k,history⟩ := account.history
  have under : ∀ a∈aliases++[root],a.stack=root.stack := by
    intro a member
    rcases List.mem_append.mp member with old|self
    · exact (matching a old).stack
    · exact List.mem_singleton.mp self ▸ rfl
  obtain ⟨closed,receipt,tail,J,paid,_⟩ := nestedFirstReturn f c root.stack opened.pre opened.entered ag opened.running single
    floor sockets zombies size opened.saved env mem rsp account history ledger under inside source running ret go inner
  exact ⟨⟨tail,closed,matching,keys⟩,receipt,J,paid⟩

end ProvableZdr.Llama2c.RunState.Machine
