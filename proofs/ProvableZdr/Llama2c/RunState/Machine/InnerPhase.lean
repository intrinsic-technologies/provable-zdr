import ProvableZdr.Llama2c.RunState.Machine.NestedHandoff

namespace ProvableZdr.Llama2c.RunState.Machine
open X86Proofs X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Img Spec Composition Composition.Concrete Composition.CallLegs Mallocng ScratchDepth.Interior

/-- Fixed witnesses for the one malloc invocation inside this field's calloc. -/
structure InnerRun (l : Launch) (f : Field) (row : List Decision) (root : HeapInvocation)
    (aliases : List HeapInvocation) (entry : List Decision) (start : LinuxUserProofs.VM.State image)
    (c : HeapCall) (args : Regs) (target : Thread KernelData) : Prop where
  native : NestedAdmission l args c (.call "calloc" 3 (some ⟨64,Calloc.mallocPC⟩)::root.stack) target start
  agrees : Agrees instrs.lifting start
  only : OnlyTask start.machine l.tid
  floor : 0x401100≤(reg start.machine .rsp).toNat
  facts : CallFacts start.machine.external
  size : (word args 7).toNat=f.bytes
  env : c.E=heapEnv l
  account : HeapAt l entry c.H
  every : EveryReceipt l entry (allowanceBefore f)
  limit : CurrentDataLimit (atPrefix l entry).external
  ledger : InvocationLedger l row entry start (aliases++[root]) []
  matching : ∀ a∈aliases, SameCaller l root a
  keys : ∀ a∈aliases++[root], FieldKey l f a
  active : let a : HeapInvocation := ⟨⟨entry,some f.bytes,Calloc.mallocPC⟩,start,
    .call "calloc" 3 (some ⟨64,Calloc.mallocPC⟩)::root.stack⟩
    a.Live l entry start

/-- All accepted decisions stay in this same native invocation until the
    first matching RET. That decision transfers control to the actual clearing path. -/
theorem InnerRun.next {l f row root aliases entry start c args target now x d y}
    (body : InnerRun l f row root aliases entry start c args target)
    (path : AllocatorInterior l instrs entry start (.call "calloc" 3 (some ⟨64,Calloc.mallocPC⟩)::root.stack) now x)
    (ag : Agrees instrs.lifting x) (go : (linuxUserVM image instrs.knows).step x d=.next y []) :
    AllocatorInterior l instrs entry start (.call "calloc" 3 (some ⟨64,Calloc.mallocPC⟩)::root.stack) (now++[d]) y ∨
    TailLedger l f row root aliases (now++[d]) y := by
  by_cases ret : AllocatorRetDecision l (.call "calloc" 3 (some ⟨64,Calloc.mallocPC⟩)::root.stack) x d
  · obtain ⟨i,u,o,rfl,run,end_⟩ := ret
    exact .inr (returnToClearing f c body.native body.agrees body.only body.floor body.facts.socketAbsent
      body.facts.zombies body.size body.env body.account body.ledger body.matching body.keys body.active
      path ag run end_ go).1
  · exact .inl (path.step ret go)

end ProvableZdr.Llama2c.RunState.Machine
