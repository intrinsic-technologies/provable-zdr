import ProvableZdr.Llama2c.ChatLoop.TokenWalk
import ProvableZdr.Llama2c.CallLegs.InvocationReceipts
import ProvableZdr.Llama2c.CallLegs.AnnotatedSites

namespace ProvableZdr.Llama2c.ChatLoop
open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Composition.Concrete Composition.CallLegs Mallocng

def tokenInvocation (prefix_ : List Decision) (x : State Img.image) (outer : List (Frame KernelData)) : HeapInvocation :=
  ⟨⟨prefix_,some 4608,Alloc.pc⟩,x,Alloc.frames outer⟩

/-- Open the ledger on the reached token entry. The same typed malloc
    admission supplies both the memory-safety and native restart projections. -/
theorem tokenInvocationEntry {l : Launch} {a c outer H tp keep rule x}
    (pre : (mallocSpec rule).pre ⟨Alloc.call c,heapEnv l,H,tp,keep⟩ (Alloc.args c) (Alloc.stored c))
    (ag : Agrees Img.instrs.lifting x) (run : Running x l.tid (Alloc.atMalloc c outer))
    (alone : OnlyTask x.machine l.tid) (floor : 0x401100 ≤ (reg x.machine .rsp).toNat)
    (caller : KernelState) (mem : c.mem = caller.external) (kernel : KernelFacts l caller)
    (ex : (Ladder.trace P l.initial a).ending = .exhausted) (eqn : atPrefix l a = x.machine)
    (room : Alloc.Room c) (top : (Alloc.sp c-8).toNat+8 ≤ AddressSpace.userAddressLimit) :
    (tokenInvocation a x outer).Live l a x ∧
      ScratchDepth.Interior.Observe.Facts l a x (Alloc.frames outer) ∧
      ScratchDepth.Interior.NativeReturn l a x (Alloc.frames outer) (mallocSpec rule)
        ⟨Alloc.call c,heapEnv l,H,tp,keep⟩ ∧ AllocatorPhysical l a x (Alloc.frames outer) := by
  obtain ⟨facts,restart⟩ := tokenMallocInterior (a := a) pre ag run alone floor caller mem kernel
  have rel := ScratchDepth.Interior.running_relation ag run
  have opened := tokenReceiptStart rel run eqn.symm ex room top
  have rsp : reg x.machine .rsp = Alloc.bottom c+1024 := (congrArg (Value.get 64)
    (rel.boundary.at_knows 4 4 (by change (4,4) ∈ entryMap (Img.Fn.malloc.live 0); decide +kernel)).2).symm
  refine ⟨⟨.entryState ex eqn,opened,facts.stackBound,?_⟩,facts,restart⟩
  change (reg (atPrefix l a) .rsp).toNat+8 < 2^64
  rw [eqn,rsp,show Alloc.bottom c+1024 = Alloc.sp c-8 by unfold Alloc.sp; bv_omega]
  exact Nat.lt_of_le_of_lt top (by decide)

/-- Build the token malloc handoff using its native restart on the actual
    expired state. The chat walk supplies its tracked prefix and site facts. -/
theorem tokenHandoff {l : Launch} {ds start x c outer H tp keep rule}
    {stop : KernelState → Prop} {F : CallerFrame l Img.instrs stop}
    {I : List Decision → State Img.image → Prop}
    (native : ScratchDepth.Interior.NativeReturn l start x (Alloc.frames outer) (mallocSpec rule)
      ⟨Alloc.call c,heapEnv l,H,tp,keep⟩)
    (held : ∀ {p z}, I p z → (Ladder.trace P l.initial (ds++p)).ending = .exhausted →
      atPrefix l (ds++p) = z.machine → F.holds z)
    (step : ∀ {p z y d}, I p z → (Ladder.trace P l.initial (ds++p)).ending = .exhausted →
      atPrefix l (ds++p) = z.machine → ¬stop z.machine →
      (linuxUserVM Img.image Img.instrs.knows).step z d = .next y [] → I (p++[d]) y)
    (sites : ∀ {p z}, I p z → atPrefix l (ds++p) = z.machine → ¬stop z.machine → SiteFacts l (ds++p))
    (boundary : ∀ {p z}, I p z → (Ladder.trace P l.initial (ds++p)).ending = .exhausted →
      atPrefix l (ds++p) = z.machine → stop z.machine → SitesFrom l .chatBack (ds++p))
    (inside : ∀ {p z acc}, I p z → ¬stop z.machine →
      NativeCursor l Img.instrs (NativeEnd l Img.instrs (mallocSpec rule)
        ⟨Alloc.call c,heapEnv l,H,tp,keep⟩ (Alloc.frames outer)) acc z →
      AllocatorInterior l Img.instrs start x (Alloc.frames outer) (ds++p) z) :
    NativeHandoff l Img.instrs .chatBack stop ds F I (NativeEnd l Img.instrs (mallocSpec rule)
      ⟨Alloc.call c,heapEnv l,H,tp,keep⟩ (Alloc.frames outer)) :=
  ⟨held,step,sites,boundary,fun inv before cursor go => native.expiry (inside inv before cursor) cursor go⟩

/-- Seal the ledger with the allocator post returned at the exact indexed
    successor. The continuation receives both the heap history and its physical
    reply trace, so it can compose the guide or close the interval at a cut. -/
theorem tokenIndexedResume {l : Launch} {dest stop ds from_ x c outer H tp keep rule I suffix active pending}
    (entry : ThreadRel Img.instrs 0 (Alloc.atMalloc c outer) (atPrefix l from_))
    (old : HeapAt l from_ H) (room : Alloc.Room c)
    (tracked : ∀ p z u o i y, I p z → Running z l.tid u → ReturnThread Img.image (Alloc.frames outer) o u →
      (linuxUserVM Img.image Img.instrs.knows).step z (.run i) = .next y [] →
      I (p ++ [.run i]) y → Running y l.tid (Alloc.resumed o.values o.store outer) →
      let r : InvocationReturn := ⟨tokenInvocation from_ x outer,ds ++ p,z,.run i,y⟩
      InvocationLedger l ds r.finish y active (r :: pending))
    (continueAt : ∀ p z i y (o : X86Proofs.CFG.Output Value KernelData Reg.count) rs J,
      (linuxUserVM Img.image Img.instrs.knows).step z (.run i) = .next y [] →
      I (p ++ [.run i]) y → Running y l.tid (Alloc.resumed o.values o.store outer) →
      (mallocSpec rule).post ⟨Alloc.call c,heapEnv l,H,tp,keep⟩ o rs → NativeReplies l from_ (ds ++ p) rs →
      HeapPost ⟨Alloc.call c,heapEnv l,H,tp,keep⟩ o J →
      ReturnedCall l from_ ((ds ++ p) ++ [.run i]) (some 4608) → HeapAt l ((ds ++ p) ++ [.run i]) J →
      InvocationLedger l ds ((ds ++ p) ++ [.run i]) y active pending →
      IndexedToCut l dest stop ((ds ++ p) ++ [.run i]) y.machine suffix) :
    IndexedResume l Img.instrs dest stop ds from_ I (mallocSpec rule)
      ⟨Alloc.call c,heapEnv l,H,tp,keep⟩ (Alloc.frames outer) suffix := by
  intro p z u o rs inv _ _ _ run _ ret post history
  have evidence := post
  obtain ⟨_,J,hp,_,_⟩ := evidence
  refine ⟨_,Alloc.back room hp.returns outer,?_⟩
  intro i y _ go kept agree returned _ ex atY _
  let ticket : InvocationReturn := ⟨tokenInvocation from_ x outer,ds ++ p,z,.run i,y⟩
  have ledger := tracked p z u o i y inv run ret go kept returned
  have first := ledger.first ticket List.mem_cons_self
  have openAtPop := first.live.opened.stepOfStackBound (.run i) (first.live.bound first.live.inside) first.live.room
  have later : from_.length < ticket.finish.length := by
    have le : from_.length ≤ (ds ++ p).length := first.live.opened.span.length_le
    change from_.length < ((ds ++ p) ++ [Decision.run i]).length
    simpa only [List.length_append,List.length_singleton] using Nat.lt_succ_of_le le
  have back := atY ▸ (ScratchDepth.Interior.running_relation agree returned)
  have current := atY ▸ returned.current
  have user := atY ▸ returned.user
  obtain ⟨_,popped,heap⟩ := tokenReceiptReturn entry back room old hp openAtPop later ex current user
  have physical : ticket.Physical l := ⟨tokenAtCaller (o := o) back ex current user,popped⟩
  obtain ⟨receipt,sealed⟩ := ledger.seal physical
  exact continueAt p z i y o rs J go kept returned post history hp receipt heap sealed

/-- The physical token call can now be composed with the rest of the chat
    interval using its checked malloc budget and traced return. -/
theorem tokenIndexedThen {l : Launch} {entry ds p x c outer H tp keep rule I suffix}
    (device : PipeDevice l) (w : RowWalk l .chat entry Img.instrs I)
    (handoff : NativeHandoff l Img.instrs .chatBack (RowStop l .chat entry) ds
      (rowFrame ds device w) I (NativeEnd l Img.instrs (mallocSpec rule)
        ⟨Alloc.call c,heapEnv l,H,tp,keep⟩ (Alloc.frames outer)))
    (live : (Ladder.trace P l.initial (ds ++ p)).ending = .exhausted)
    (state : atPrefix l (ds ++ p) = x.machine) (inv : I p x)
    (ag : Agrees Img.instrs.lifting x) (run : Running x l.tid (Alloc.atMalloc c outer)) (alone : OnlyTask x.machine l.tid)
    (pre : (mallocSpec rule).pre ⟨Alloc.call c,heapEnv l,H,tp,keep⟩ (Alloc.args c) (Alloc.stored c))
    (time : w.budget ≤ suffix)
    (resume : IndexedResume l Img.instrs .chatBack (RowStop l .chat entry) ds (ds ++ p) I (mallocSpec rule)
      ⟨Alloc.call c,heapEnv l,H,tp,keep⟩ (Alloc.frames outer) suffix) :
    IndexedToCut l .chatBack (RowStop l .chat entry) (ds ++ p) x.machine
      (suffix+1+callsBudget Img.image "malloc" (mallocSpec rule) 0) := by
  have store : Alloc.stored c = x.machine.external := (ScratchDepth.Interior.running_relation ag run).store
  have task : CallsTaskEntry (Alloc.stored c) l.tid := by rw [store]; exact ⟨run.current,alone⟩
  exact allocatorThenAndSites device w handoff (tokenMallocBody pre task) live state inv ag run alone time
    (by intro _ _; exact id) resume

end ProvableZdr.Llama2c.ChatLoop
