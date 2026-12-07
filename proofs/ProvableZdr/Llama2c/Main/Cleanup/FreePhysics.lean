import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.HeapTimers
import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.SamplerDecisions
import ProvableZdr.Mallocng.ScratchDepth.Interior.AllocatorRestart
import ProvableZdr.Mallocng.ScratchDepth.Interior.Observe.Walk

namespace ProvableZdr.Llama2c.Main.Cleanup
open X86Proofs X86Proofs.VM LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUserProofs.VM
open Spec Spec.Llama2c Composition Composition.Concrete Composition.CallLegs Mallocng

/-- The single decode obligation at a physically reached user instruction.
    This includes the register-dependent cache-line condition on LOCK. -/
abbrev FreeUserForms := ScratchDepth.Interior.Observe.InteriorObserved

theorem freeWalked (rule : KernelState × Decision → Prop) :
    ScratchDepth.Interior.AdmittedProperty "free" (freeSpec rule) ScratchDepth.Interior.Walked :=
  ScratchDepth.Interior.admitted_walk (public_free_satisfies rule) (by decide)
    (fun _ _ _ p => ⟨p.1.sys.ready.quiet,p.1.sys.ready.kvm⟩)
    (fun c => ⟨c.call.mem.current,rule,fun _ _ p => p.1⟩) (fun _ _ _ _ h => h.elim)

variable {l : Launch} {entry : List Decision} {start : State Img.image} {stack : List (Frame KernelData)}

theorem freeNoPipe {now x e} (walk : ScratchDepth.Interior.Walked l entry start stack)
    (inside : AllocatorInterior l Img.instrs entry start stack now x) : ¬PendingPipe l x.machine e := by
  obtain ⟨i,tid,_,_,path⟩ := walk
  exact BuildTokenizerSampler.heapWalkNoRequest tid (path inside).1

theorem freeObserved {now x y d} (walk : ScratchDepth.Interior.Walked l entry start stack)
    (forms : FreeUserForms l entry start stack) (inside : AllocatorInterior l Img.instrs entry start stack now x)
    (go : (linuxUserVM Img.image Img.instrs.knows).step x d=.next y []) : Observed l x.machine d := by
  obtain ⟨i,tid,_,_,path⟩ := walk
  have phase := (path inside).1
  cases d with
  | reply a => exact BuildTokenizerSampler.heapWalkReplyObserved tid phase go
  | run input => exact forms inside go
  | _ => exact ⟨by simp [Composition.callAt],by simp [Composition.decodeAt]⟩

theorem freeExternal {now x} (walk : ScratchDepth.Interior.Walked l entry start stack)
    (inside : AllocatorInterior l Img.instrs entry start stack now x) :
    NoExternalZombie x.machine.external ∧ ∀ id, x.machine.external.socket? id=none := by
  obtain ⟨i,_,_,_,path⟩ := walk
  cases (path inside).1 with
  | user _ _ _ facts _ _ _ _ => exact ⟨facts.zombies,facts.socketAbsent⟩
  | pending facts _ _ _ _ _ _ => exact ⟨facts.zombies,facts.socketAbsent⟩

/-- Brk, anonymous mmap, mprotect and munmap preserve the open descriptions
    at the raw reply. Returning the selected task to user mode does too. -/
theorem freeReplyFiles {now x answers y} (walk : ScratchDepth.Interior.Walked l entry start stack)
    (inside : AllocatorInterior l Img.instrs entry start stack now x)
    (go : (linuxUserVM Img.image Img.instrs.knows).step x (.reply answers)=.next y []) :
    y.machine.external.openFiles=x.machine.external.openFiles := by
  obtain ⟨i,_,_,_,path⟩ := walk
  have phase := (path inside).1
  have reply := phase.acceptedReply go
  cases phase with
  | user _ run _ _ _ _ _ _ =>
    obtain ⟨task,found,user⟩ := run.user
    rw [vm_reject (engine_reply_user answers run.current found user)] at go; contradiction
  | pending facts _ call every _ _ _ =>
    rcases (every _ _ _ call).every answers with rejected|⟨z,t,step,run,_,_⟩
    · rw [rejected] at go; contradiction
    rw [go] at step
    cases step
    obtain ⟨task,space,current,sp⟩ := ScratchDepth.Interior.pending_space call.agrees call.pending
    obtain ⟨saved,sys,found,pending,_⟩ := call.pending.entry
    have finish {num check val dest} (replied : Musl.CallReplied x.machine (.reply answers) num check val dest)
        (kept : ∀ raw, check raw → Syscalls.execute x.machine.external num raw answers profileCpu =
          .ok ⟨.returns val,dest,[]⟩ → ScratchDepth.Interior.MemoryOnly x.machine.external dest) :
        y.machine.external.openFiles=x.machine.external.openFiles := by
      obtain ⟨raw,ok,execute⟩ := ScratchDepth.Interior.raw_of_record call.pending replied
      have memory := kept raw ok (execute saved sys found pending).2
      obtain ⟨_,_,taskPhase⟩ := ScratchDepth.Interior.settled_memory call.pending go run facts.quiet
        (fun t e h p => (execute t e h p).1) memory
      obtain ⟨_,_,_,_,_,eqn⟩ := taskPhase
      rw [eqn]
      exact memory.fields.2.2.2.1
    obtain ⟨v,k,b|m|p|u⟩ := reply.returned
    · exact finish b fun _ _ => ScratchDepth.Interior.brkFrame current facts.kvm
    · exact finish m fun _ flags => ScratchDepth.Interior.anonFrame current sp facts.kvm flags.2.1
    · exact finish p fun _ prot => ScratchDepth.Interior.protectFrame current sp facts.kvm prot
    · exact finish u fun _ _ => ScratchDepth.Interior.unmapFrame current sp facts.kvm

theorem freeSafeAndPipe {now x} (walk : ScratchDepth.Interior.Walked l entry start stack)
    (inside : AllocatorInterior l Img.instrs entry start stack now x)
    (cur : start.machine.external.current=some l.tid)
    (safe : Safe l.initial start.machine l.tid l.ports) (pipe : PipeFrame l start.machine)
    (kept : KernelKept start.machine.external x.machine.external) (files : FileSystemUnchanged start.machine x.machine)
    (mapping : MappedOnly start.machine x.machine l.tid l.ports.model) :
    Safe l.initial x.machine l.tid l.ports ∧ PipeFrame l x.machine := by
  obtain ⟨i,tid,_,_,path⟩ := walk
  have phase : BuildTokenizerSampler.UserOrSyscall x.machine l.tid := by
    rw [←tid]
    cases (path inside).1 with
    | user _ run _ _ _ _ _ _ => obtain ⟨t,found,user⟩ := run.user; exact ⟨t,found,.inl user⟩
    | pending _ _ call _ _ _ _ =>
      obtain ⟨t,e,found,pending,_⟩ := call.pending.entry
      exact ⟨t,found,.inr ⟨e,pending⟩⟩
  exact ⟨BuildTokenizerSampler.heapSafeAtPhase cur safe kept phase files mapping,BuildTokenizerSampler.heapPipeAtPhase cur pipe kept⟩

theorem freeReads {now x} (walk : ScratchDepth.Interior.Walked l entry start stack)
    (inside : AllocatorInterior l Img.instrs entry start stack now x) : PendingReadOpen x.machine l.tid := by
  obtain ⟨i,tid,_,_,path⟩ := walk
  exact BuildTokenizerSampler.heapWalkReads tid (path inside).1

theorem freeCalls {now x} (walk : ScratchDepth.Interior.Walked l entry start stack)
    (inside : AllocatorInterior l Img.instrs entry start stack now x) : PendingCallAllowed x.machine l.tid := by
  obtain ⟨i,tid,_,_,path⟩ := walk
  exact BuildTokenizerSampler.heapWalkCalls tid (path inside).1

end ProvableZdr.Llama2c.Main.Cleanup
