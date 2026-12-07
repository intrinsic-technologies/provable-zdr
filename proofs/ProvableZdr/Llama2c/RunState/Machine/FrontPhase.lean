import ProvableZdr.Llama2c.RunState.Machine.FrontLedger

namespace ProvableZdr.Llama2c.RunState.Machine
open X86Proofs X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Img Spec Composition Composition.Concrete Composition.CallLegs Mallocng ScratchDepth.Interior

structure FrontPhase (l : Launch) (f : Field) (row : List Decision) (root : HeapInvocation)
    (target : Thread KernelData) (now : List Decision) (x : LinuxUserProofs.VM.State image) (n : Nat) : Prop where
  inside : AllocatorInterior l instrs root.key.entry root.start root.stack now x
  cursor : ProperCursor l.tid target x n
  earlier : OnlyCallocSoFar l root.key.entry now
  entries : OuterLog l f row root now x

theorem FrontPhase.start {l f row root target n}
    (active : HeapInvocation.Live l root root.key.entry root.start)
    (cursor : ProperCursor l.tid target root.start n)
    (ledger : InvocationLedger l row root.key.entry root.start [] []) :
    FrontPhase l f row root target root.key.entry root.start n :=
  ⟨active.inside,cursor,OnlyCallocSoFar.start,.start ledger⟩

theorem FrontPhase.next {l f row root target now x d y n t args k}
    (current : FrontPhase l f row root target now x (n+1))
    (active : HeapInvocation.Live l root root.key.entry root.start) (size : root.key.request=some f.bytes)
    (walk : Walked l root.key.entry root.start root.stack) (loc : CallocReach.certificate.InteriorPC l root.key.entry root.start root.stack)
    (ag : Agrees instrs.lifting root.start) (run : Running root.start l.tid t) (only : OnlyTask root.start.machine l.tid)
    (en : Thread.enterFn image "calloc" args k root.stack=some t) (rootPC : (atPrefix l root.key.entry).RIP=0x406040)
    (initial : EveryReceipt l root.key.entry (allowanceBefore f)) (closed : OrdinaryTravel.OutsideHeap l root.key.entry)
    (facts : CallFacts x.machine.external) (before : ¬AllocatorRetDecision l root.stack x d)
    (go : (linuxUserVM image instrs.knows).step x d=.next y []) :
    (∃ i,d=.run i ∧ FrontPhase l f row root target (now++[d]) y n) ∨
      ((d=.schedule l.tid ∨ ∃ g a,d=.trigger g a) ∧ FrontPhase l f row root target (now++[d]) y (n+1)) := by
  have classify := current.cursor.public loc current.inside
  obtain ⟨suffix,eqn,gap⟩ := beforeFirstMalloc walk loc ag run only en current.inside current.earlier closed active.bound active.room
  have every : EveryReceipt l now (allowanceBefore f) := eqn ▸ initial.travel gap
  have ledger := current.entries.next active size current.inside before go every (by
    by_cases pub : OrdinaryTravel.HeapEntry l now
    · have pc := classify pub
      obtain ⟨q,req,here,_⟩ := pub
      obtain rfl : q=(0x406040 : BitVec 64) := here.rip.symm.trans pc
      obtain ⟨stamp,regs⟩ := EntryEdges.callocIdentity walk loc ag run only en current.inside pc
      obtain ⟨q,entryPC,request⟩ := active.opened.admitted
      obtain rfl : q=(0x406040 : BitVec 64) := entryPC.rip.symm.trans rootPC
      refine .inr ⟨stamp,0x406040,here,?_⟩
      change some (some ((reg (atPrefix l now) .rdi).toNat*(reg (atPrefix l now) .rsi).toNat))=_
      rw [regs .rdi,regs .rsi]
      exact request
    · exact .inl pub)
  have proper := current.earlier.next (d:=d) classify
  have path := current.inside.step before go
  rcases current.cursor.next facts go with ⟨i,rfl,next⟩|⟨tag,next⟩
  · exact .inl ⟨i,rfl,path,next,proper,ledger⟩
  · exact .inr ⟨tag,path,next,proper,ledger⟩

/-- At the first actual malloc the enclosing root and each stuttering alias
    remain live, and the original heap and every alternative receipt reach that same prefix. -/
theorem FrontPhase.arrived {l f row root target now x t args k H}
    (current : FrontPhase l f row root target now x 0)
    (active : HeapInvocation.Live l root root.key.entry root.start)
    (walk : Walked l root.key.entry root.start root.stack) (loc : CallocReach.certificate.InteriorPC l root.key.entry root.start root.stack)
    (ag : Agrees instrs.lifting root.start) (run : Running root.start l.tid t) (only : OnlyTask root.start.machine l.tid)
    (en : Thread.enterFn image "calloc" args k root.stack=some t)
    (rootPC : (atPrefix l root.key.entry).RIP=0x406040) (nowPC : (atPrefix l now).RIP=0x40639d)
    (closed : OrdinaryTravel.OutsideHeap l root.key.entry) (source : HeapAt l root.key.entry H)
    (initial : EveryReceipt l root.key.entry (allowanceBefore f)) (inv : HeapInv (heapEnv l) (atPrefix l now).external H) :
    HeapAt l now H ∧ EveryReceipt l now (allowanceBefore f) ∧
    ∃ aliases, InvocationLedger l row now x (aliases++[root]) [] ∧
      (∀ a∈aliases, SameCaller l root a) ∧ ∀ a∈aliases++[root], FieldKey l f a := by
  obtain ⟨suffix,eqn,gap⟩ := beforeFirstMalloc walk loc ag run only en current.inside current.earlier closed active.bound active.room
  refine ⟨eqn ▸ Llama2c.Main.BuildTokenizerSampler.heapOnMain source gap (eqn ▸ inv),eqn ▸ initial.travel gap,?_⟩
  cases current.entries with
  | start => exact absurd (rootPC.symm.trans nowPC) (by decide)
  | pushed aliases ledger same keys => exact ⟨aliases,ledger,same,keys⟩

end ProvableZdr.Llama2c.RunState.Machine
