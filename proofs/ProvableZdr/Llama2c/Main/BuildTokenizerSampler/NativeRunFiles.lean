import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.ClosureWrites
import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.NativeNextPage
import ProvableZdr.Mallocng.ScratchDepth.Interior.InvocationBound

namespace ProvableZdr.Llama2c.Main.BuildTokenizerSampler
open X86Proofs X86Proofs.VM LinuxUser LinuxUserPrelude LinuxUserProofs LinuxUserProofs.VM
open Composition Concrete CallLegs Mallocng.ScratchDepth.Interior

/-- Memory facts used at the next raw kernel reply. -/
structure NativeFileFrame (x y : KernelState) : Prop where
  apart : Basic.Space.FilesApart y.external
  files : FileSystemUnchanged x y
  allocated : Basic.Space.Allocated x.external → Basic.Space.Allocated y.external

private theorem allocatedOfMemory {a b : KernelData} (space : b.currentSpace? = a.currentSpace?)
    (tree : b.fileSystem = a.fileSystem) (pages : b.backing.nextPage = a.backing.nextPage)
    (h : Basic.Space.Allocated a) : Basic.Space.Allocated b := by
  constructor
  · simpa only [tree,pages] using h.files
  · simpa only [Memory.space,space,pages] using h.mapped

/-- An admitted ordinary run preserves the old file system and its backing bytes,
including the instruction that parks the current thread at a syscall. -/
theorem ClosureWrites.nativeRun {C : ClosureCertificate} (cert : ClosureWrites C)
    {l entry start stack now x input y}
    (walk : Walked l entry start stack)
    (inside : AllocatorInterior l Img.instrs entry start stack now x)
    (location : C.Location l.tid stack x)
    (before : ¬ AllocatorRetDecision l stack x (.run input))
    (go : (linuxUserVM Img.image Img.instrs.knows).step x (.run input) = .next y [])
    (apart : Basic.Space.FilesApart x.machine.external) :
    NativeFileFrame x.machine y.machine := by
  obtain ⟨i,tid,outer,_,states⟩ := walk
  have localAt : C.Location i.tid i.outer x := by rwa [tid,outer]
  cases (states inside).1 with
  | user ag run only facts shift suffix active callers =>
    have rel := running_relation ag run
    obtain ⟨_,_,_,_,_,_,member,_⟩ := active
    have localBody := cursor_local (shift.boundary rel.boundary) (shift.member member)
    cases suffix with
    | stop endAt =>
      obtain ⟨out,ret⟩ := i.returned endAt
      obtain ⟨actual,pop⟩ := shift.returned localBody ret
      exact (before ⟨input,_,actual,rfl,tid ▸ run,outer ▸ pop⟩).elim
    | step instruction tail =>
      obtain ⟨u,next,_⟩ := shift.next localBody instruction
      obtain ⟨z,fired,run',ag'⟩ := Img.instrs.run_step next ag run input
      rw [go] at fired
      cases fired
      have kept := cert.run localAt ag run ag' run' next apart
      have store := thread_step_store next
      have pages := threadNextPage next
      rw [rel.store,(running_relation ag' run').store] at store pages
      have space := congrArg KernelData.currentSpace? store
      exact ⟨kept.1,kept.2,allocatedOfMemory space kept.2.1 pages⟩
    | call P keeps instruction site ready every tail =>
      have physical := shift.syscall (shift.boundary rel.boundary) instruction site
      obtain ⟨z,fired,_,phase,_,_,_,_⟩ := ag.run_call Img.instrs run physical site input
      rw [go] at fired
      cases fired
      obtain ⟨space,bytes⟩ := phase.memory run.current
      have tree : y.machine.external.fileSystem = x.machine.external.fileSystem := by
        obtain ⟨_,_,_,_,_,eqn⟩ := phase
        rw [eqn]
        rfl
      refine ⟨?_,⟨tree,?_⟩,allocatedOfMemory space tree (congrArg BackingStore.nextPage bytes)⟩
      · simpa only [Basic.Space.FilesApart,Memory.space,space,tree] using apart
      · intro page _ offset _
        rw [bytes]
  | pending facts keeps call every tail held callers =>
    rcases call.pending.any call.agrees (.run input) with
      rejected | ⟨bad,_⟩ | ⟨_,bad⟩ | ⟨_,_,bad,_⟩ | ⟨_,bad,_⟩ | ⟨_,_,bad,_⟩ | ⟨_,bad,_⟩
    · rw [rejected] at go
      contradiction
    all_goals contradiction

end ProvableZdr.Llama2c.Main.BuildTokenizerSampler
