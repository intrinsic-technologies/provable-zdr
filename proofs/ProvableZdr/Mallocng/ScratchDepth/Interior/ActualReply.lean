import ProvableZdr.Mallocng.ScratchDepth.Interior.SettledReply
import ProvableZdr.Mallocng.ScratchDepth.Interior.BrkFrame
import ProvableZdr.Mallocng.ScratchDepth.Interior.ProtectFrame
import ProvableZdr.Mallocng.ScratchDepth.Interior.PhysicalFacts

namespace ProvableZdr.Mallocng.ScratchDepth.Interior
open X86Proofs X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open LinuxUser.Syscalls.Memory

variable {img : Image KernelData} {G : Image.Instrs engineMachine img} {x z : State img}

/-- Complete the actual pending call using the syscall family and raw arguments
    from the same invocation's allocator trace. -/
theorem acceptedHeap {tid f site cont stack regs answers t selected}
    (ag : Agrees G.lifting x) (pend : PendingCall x tid f site cont stack regs)
    (go : (linuxUserVM img G.knows).step x (.reply answers) = .next z [])
    (run : Running z tid t) (facts : CallFacts x.machine.external)
    (reply : HeapReply selected (x.machine,.reply answers)) :
    (∃ scope, Thread.enter img f cont scope z.machine.external stack = some t) ∧
      rsp z.machine = rsp x.machine ∧ CallFacts z.machine.external := by
  obtain ⟨task,space,current,sp⟩ := pending_space ag pend
  obtain ⟨saved,entry,found,phase,_⟩ := pend.entry
  have finish {num check val dest} (record : Musl.CallReplied x.machine (.reply answers) num check val dest)
      (frame : ∀ raw, check raw →
        Syscalls.execute x.machine.external num raw answers profileCpu = .ok ⟨.returns val,dest,[]⟩ →
        MemoryOnly x.machine.external dest) :
      (∃ scope, Thread.enter img f cont scope z.machine.external stack = some t) ∧
        rsp z.machine = rsp x.machine ∧ CallFacts z.machine.external := by
    obtain ⟨raw,property,execute⟩ := raw_of_record pend record
    have kept := frame raw property (execute saved entry found phase).2
    obtain ⟨enters,same,changed⟩ := settled_memory pend go run facts.quiet
      (fun task e found phase => (execute task e found phase).1) kept
    exact And.intro enters (And.intro same ((facts.memory kept).phase changed))
  obtain ⟨v,k,b | m | p | u⟩ := reply.returned
  · exact finish b fun _ _ => brkFrame current facts.kvm
  · exact finish m fun _ flags => anonFrame current sp facts.kvm flags.2.1
  · exact finish p fun _ prot => protectFrame current sp facts.kvm prot
  · exact finish u fun _ _ => unmapFrame current sp facts.kvm

end ProvableZdr.Mallocng.ScratchDepth.Interior
