import ProvableZdr.Llama2c.Main.Cleanup.FreePhysics
import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.NativeRunFiles
import ProvableZdr.Llama2c.Calls.AllocatorReplies.AfterReply
import ProvableZdr.Llama2c.RunState.Machine.Ticket
import ProvableZdr.Mallocng.ScratchDepth.Interior.Observe.Allocators
import ProvableZdr.Mallocng.ScratchDepth.Interior.ClosureWalk

namespace ProvableZdr.Llama2c.RunState.Machine
open X86Proofs X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM Composition Composition.Concrete Composition.CallLegs
open Mallocng ScratchDepth.Interior Llama2c.Main

/-- All properties refer to the same actual calloc entry, lifted caller stack,
    and decision prefix, including the prefixes after accepted expiries. -/
structure FieldRuntime (C : ClosureCertificate) (l : Launch) (entry : List Decision)
    (start : LinuxUserProofs.VM.State Img.image) (stack : Frames) (c : HeapCall) : Prop where
  walk : Walked l entry start stack
  pc : C.InteriorPC l entry start stack
  user : Observe.InteriorObserved l entry start stack
  ranked : RankedReturn l entry start stack (callocSpec replyRule) c

theorem fieldRuntime (C : ClosureCertificate) (member : C.Member "calloc") :
    AdmittedReturn "calloc" (callocSpec replyRule) (FieldRuntime C) := by
  intro l entry start stack c v t pre enter ag run only floor sockets zombies
  have walked := admitted_walk (Calloc.calloc_satisfies (Malloc.Public.malloc_satisfies replyRule)) (by decide)
    (fun _ _ _ p => ⟨p.1.sys.ready.quiet,p.1.sys.ready.kvm⟩)
    (fun c => ⟨c.call.mem.current,replyRule,fun _ _ p => p.1⟩) (fun _ _ _ _ h => h.elim)
    l entry start stack c v t pre enter ag run only floor sockets zombies
  have initial : C.InFunction stack t := by
    obtain ⟨_,_,_,_,rfl⟩ := Thread.enterFn_eq_some enter
    exact ⟨member,.root⟩
  exact ⟨walked,ClosureCertificate.ofWalk walked run initial,
    (calloc_observedInteriorFacts replyRule l entry start stack c v t pre enter ag run only floor sockets zombies).observed,
    calloc_rankedReturn replyRule l entry start stack c v t pre enter ag run only floor sockets zombies⟩

theorem FieldRuntime.runFiles {C l entry start stack c now x input y} (h : FieldRuntime C l entry start stack c)
    (writes : BuildTokenizerSampler.ClosureWrites C) (inside : AllocatorInterior l Img.instrs entry start stack now x)
    (before : ¬AllocatorRetDecision l stack x (.run input))
    (go : (linuxUserVM Img.image Img.instrs.knows).step x (.run input)=.next y [])
    (apart : Basic.Space.FilesApart x.machine.external) : BuildTokenizerSampler.NativeFileFrame x.machine y.machine :=
  writes.nativeRun h.walk inside (h.pc inside).1 before go apart

theorem FieldRuntime.reply {C l entry start stack c now x answers y} (h : FieldRuntime C l entry start stack c)
    (inside : AllocatorInterior l Img.instrs entry start stack now x)
    (go : (linuxUserVM Img.image Img.instrs.knows).step x (.reply answers)=.next y [])
    (current : Calls.AllocatorReplies.SpaceFacts l.ports.model x.machine.external) :
    Calls.AllocatorReplies.MemoryPhase l.tid x.machine.external y.machine.external ∧
    Calls.AllocatorReplies.Update l.ports.model x.machine.external y.machine.external ∧
    (Basic.Space.FilesApart x.machine.external → Basic.Space.FilesApart y.machine.external) := by
  obtain ⟨i,tid,_,_,at_⟩ := h.walk
  simpa only [tid] using Calls.AllocatorReplies.atReply (at_ inside).1 go current

end ProvableZdr.Llama2c.RunState.Machine
