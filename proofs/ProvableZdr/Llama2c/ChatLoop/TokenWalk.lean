import ProvableZdr.Llama2c.ChatLoop.AllocatorReply
import ProvableZdr.Mallocng.ScratchDepth.Interior.Observe.Allocators
import ProvableZdr.Mallocng.ScratchDepth.Interior.AllocatorRestart
import ProvableZdr.Llama2c.CallLegs.AnnotatedCall
import ProvableZdr.Llama2c.ChatLoop.TokenReceipt
import ProvableZdr.Llama2c.ChatLoop.Alloc.Site

namespace ProvableZdr.Llama2c.ChatLoop
open X86 X86Proofs X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Composition.Concrete Composition.CallLegs Mallocng

/-- Instantiate the public malloc certificate on the token call's pushed frame.
    Its native post and reply history are the ones consumed by tokenMallocThen. -/
theorem tokenMallocBody {l : Launch} {c outer H tp keep rule}
    (pre : (mallocSpec rule).pre ⟨Alloc.call c,heapEnv l,H,tp,keep⟩ (Alloc.args c) (Alloc.stored c))
    (task : CallsTaskEntry (Alloc.stored c) l.tid) :
    CallsSegment Img.instrs.lifting l.tid ReplyHistory
      (CallsEnd (K := Img.instrs.knows) Img.image (mallocSpec rule)
        ⟨Alloc.call c,heapEnv l,H,tp,keep⟩ (Alloc.frames outer) l.tid ReplyHistory [])
      (callsBudget Img.image "malloc" (mallocSpec rule) 0) [] (Alloc.atMalloc c outer) := by
  have malloc := public_malloc_of_impl (Malloc.Public.malloc_satisfies rule)
  obtain ⟨u,entered,game⟩ := malloc.budget 0 _ _ _ (Nat.le_refl _) pre (Alloc.frames outer)
  obtain rfl := Option.some.inj (entered.symm.trans (Alloc.mallocEntry c outer))
  exact game _ Img.instrs.lifting l.tid task.current task.alone _ ReplyHistory []

private theorem keyPrefix {l start now keys} (log : RowReceiptLog l start now keys) :
    ∀ k ∈ keys, k.entry <+: now ∧ k.entry.length < now.length := by
  induction log with
  | nil => simp
  | gap old path _ ih =>
    intro k mem
    have h := ih k mem
    exact ⟨h.1.trans path, Nat.lt_of_lt_of_le h.2 path.length_le⟩
  | @push k keys old d ih =>
    intro key mem
    have path : k.entry <+: k.entry ++ [d] := ⟨_,rfl⟩
    rcases List.mem_cons.mp mem with rfl | tail
    · exact ⟨path, by simp⟩
    · have h := ih key tail
      exact ⟨h.1.trans path, Nat.lt_of_lt_of_le h.2 path.length_le⟩
  | pop old _ _ ih =>
    intro k mem
    exact ih k (List.mem_cons_of_mem _ mem)

/-- Both the stack bound and the per-reply anonymous-page proof use the
    physical token allocation and its saved caller frames. -/
theorem tokenMallocInterior {l : Launch} {a c outer H tp keep rule x}
    (pre : (mallocSpec rule).pre ⟨Alloc.call c,heapEnv l,H,tp,keep⟩ (Alloc.args c) (Alloc.stored c))
    (ag : Agrees Img.instrs.lifting x) (run : Running x l.tid (Alloc.atMalloc c outer))
    (alone : OnlyTask x.machine l.tid) (floor : 0x401100 ≤ (reg x.machine .rsp).toNat)
    (callerState : KernelState) (callerMem : c.mem = callerState.external) (kernel : KernelFacts l callerState) :
    ScratchDepth.Interior.Observe.Facts l a x (Alloc.frames outer) ∧
      ScratchDepth.Interior.NativeReturn l a x (Alloc.frames outer) (mallocSpec rule)
        ⟨Alloc.call c,heapEnv l,H,tp,keep⟩ ∧ AllocatorPhysical l a x (Alloc.frames outer) := by
  have store : Alloc.stored c = x.machine.external := (ScratchDepth.Interior.running_relation ag run).store
  obtain ⟨_,writes⟩ := (Alloc.frame c).eq
  obtain ⟨_,_,staged,_,_⟩ := kernel.staged
  have sockets (id) : x.machine.external.socket? id = none := by
    rw [←store,writes]
    change c.mem.socket? id = none
    rw [callerMem]
    exact kernel.socketAbsent id
  have zombies : NoExternalZombie x.machine.external := by
    rw [←store,writes]
    change NoExternalZombie c.mem
    rw [callerMem]
    exact staged.zombies
  exact mallocAtEntry rule l a x (Alloc.frames outer)
    ⟨Alloc.call c,heapEnv l,H,tp,keep⟩ (Alloc.args c) (Alloc.atMalloc c outer)
    (store ▸ pre) (store ▸ Alloc.mallocEntry c outer) ag run alone floor sockets zombies

/-- Reflect the token-buffer malloc in the row walk. The tracked prefix
    identifies its first pop. The native segment supplies the charge, heap,
    and success or failure outcome at that very RET successor. -/
theorem tokenMallocThen {l : Launch} {entry ds a c outer H tp keep rule x suffix keys}
    {I : List Decision → State Img.image → Prop}
    (device : PipeDevice l) (w : RowWalk l .chat entry Img.instrs I)
    (pre : (mallocSpec rule).pre ⟨Alloc.call c,heapEnv l,H,tp,keep⟩ (Alloc.args c) (Alloc.stored c))
    (held : RowHeld l ds I x) (ag : Agrees Img.instrs.lifting x)
    (run : Running x l.tid (Alloc.atMalloc c outer)) (alone : OnlyTask x.machine l.tid)
    (time : w.budget ≤ suffix) (state : x.machine = atPrefix l a) (before : HeapAt l a H)
    (room : Alloc.Room c)
    (entryLive : (Ladder.trace P l.initial a).ending = .exhausted)
    (top : (Alloc.sp c-8).toNat+8 ≤ AddressSpace.userAddressLimit)
    (floor : 0x401100 ≤ (reg x.machine .rsp).toNat)
    (callerState : KernelState) (callerMem : c.mem = callerState.external)
    (kernel : KernelFacts l callerState)
    (trackInterior : ∀ p z u o, I p z → Running z l.tid u →
      ReturnThread Img.image (Alloc.frames outer) o u →
      AllocatorInterior l Img.instrs a x (Alloc.frames outer) (ds ++ p) z)
    (tracked : ∀ p y (o : X86Proofs.CFG.Output Value KernelData Reg.count),
      I p y → Running y l.tid (Alloc.resumed o.values o.store outer) →
      RowReceiptLog l ds (ds ++ p) (⟨a,some 4608,Alloc.pc⟩ :: keys))
    (continueAt : ∀ p y (o : X86Proofs.CFG.Output Value KernelData Reg.count) rs J, I p y → Running y l.tid (Alloc.resumed o.values o.store outer) →
      (mallocSpec rule).post ⟨Alloc.call c,heapEnv l,H,tp,keep⟩ o rs →
      HeapPost ⟨Alloc.call c,heapEnv l,H,tp,keep⟩ o J →
      HeapAt l (ds ++ p) J → RowReceiptLog l ds (ds ++ p) keys →
      ToCut l (RowStop l .chat entry) y.machine suffix) :
    ToCut l (RowStop l .chat entry) x.machine (suffix+1+callsBudget Img.image "malloc" (mallocSpec rule) 0) := by
  have store : Alloc.stored c = x.machine.external := (ScratchDepth.Interior.running_relation ag run).store
  have task : CallsTaskEntry (Alloc.stored c) l.tid := by rw [store]; exact ⟨run.current,alone⟩
  have body := tokenMallocBody (outer := outer) pre task
  have bound : AllocatorStackBound l Img.instrs a x (Alloc.frames outer) := (tokenMallocInterior (a := a) pre ag run alone floor callerState callerMem kernel).1.stackBound
  apply allocatorThen device w body held ag run alone time (by intro _ _; exact id)
  intro p z u o rs heldRet _ _ _ runRet _ nativeRet post
  have evidence := post
  obtain ⟨_,J,hp,_,_⟩ := evidence
  refine ⟨_,Alloc.back room hp.returns outer,?_⟩
  intro i y go inv agree returned only ex atY store
  let es := (ds ++ p) ++ [.run i]
  have index : ds ++ (p ++ [.run i]) = es := (List.append_assoc ..).symm
  have log := tracked _ y o inv returned
  rw [index] at log
  have ⟨_,later⟩ := keyPrefix log ⟨a,some 4608,Alloc.pc⟩ List.mem_cons_self
  have atEntry := state ▸ (ScratchDepth.Interior.running_relation ag run)
  have started := tokenReceiptStart (ScratchDepth.Interior.running_relation ag run) run state entryLive room top
  have entrySP := congrArg (Value.get 64) (atEntry.boundary.at_knows 4 4
    (by change (4,4) ∈ entryMap (Img.Fn.malloc.live 0); decide +kernel)).2
  have stack : reg (atPrefix l a) .rsp = Alloc.sp c-8 := by
    change Alloc.bottom c+1024 = reg (atPrefix l a) .rsp at entrySP
    rw [←entrySP]; unfold Alloc.sp; bv_omega
  have noWrap : (reg (atPrefix l a) .rsp).toNat + 8 < 2^64 := by
    rw [stack]
    have limit : AddressSpace.userAddressLimit < 2^64 := by decide
    omega
  have advance {now y} (inside : AllocatorInterior l Img.instrs a x (Alloc.frames outer) now y) :
      OpenHeapCall l ⟨a,some 4608,Alloc.pc⟩ now := by
    induction inside with
    | entryState => exact started
    | step prior _ _ ih => exact ih.stepOfStackBound _ (bound prior) noWrap
  have inside := trackInterior p z u o heldRet runRet nativeRet
  have open_ := (advance inside).stepOfStackBound (.run i) (bound inside) noWrap
  have atBack := atY ▸ (ScratchDepth.Interior.running_relation agree returned)
  obtain ⟨call,popped,heap⟩ := tokenReceiptReturn atEntry atBack room before hp open_ later ex
    (atY ▸ returned.current) (atY ▸ returned.user)
  apply continueAt (p ++ [.run i]) y o rs J inv returned post hp
  · exact index ▸ heap
  · exact index ▸ log.pop call popped

end ProvableZdr.Llama2c.ChatLoop
