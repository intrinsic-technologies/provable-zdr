import ProvableZdr.Llama2c.Main.Cleanup.FreeLog
import ProvableZdr.Llama2c.Main.Cleanup.AllocatorScope
import ProvableZdr.Llama2c.Main.Cleanup.FreePhysics
import ProvableZdr.Mallocng.ScratchDepth.Interior.FreePagesRestart
import ProvableZdr.Mallocng.ScratchDepth.Interior.Observe.Free

namespace ProvableZdr.Llama2c.Main.Cleanup
open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM LinuxUser LinuxUser.Machine LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Composition.Concrete Composition.CallLegs Mallocng

set_option maxRecDepth 12000

/-- At an inner free, RDI is live on entry to the linked wrapper and is
    therefore the physical pointer removed by the returned allocation filter. -/
private theorem enteredFreePtr {args m stack u x tid}
    (enter : Thread.enterFn Img.image "free" args m stack=some u)
    (ag : Agrees Img.instrs.lifting x) (run : Running x tid u) :
    word args 7=reg x.machine .rdi := by
  obtain ⟨F,body,found,block,rfl⟩ := Thread.enterFn_eq_some enter
  have lookup : Img.image.func "free"=some (Img.Fn.free.ir Img.place_free) :=
    Image.ofList_func (code:=Img.code) Img.namesNodup (i:=39) rfl
  cases Option.some.inj (found.symm.trans lookup)
  have b0 : (Img.Fn.free.ir Img.place_free).blocks 0=some (Img.Fn.free.b0 Img.place_free) := rfl
  cases Option.some.inj (block.symm.trans b0)
  have live : (7,7)∈entryMap (Img.Fn.free.live 0) := by decide +kernel
  have val := ((runningAt ag run).2.at_knows 7 7 live).2
  exact congrArg (Value.get 64) val

/-- The allocation filter and the retained byte frame apply at the exact
    entry and first-RET prefixes for the same returned heap. -/
private theorem physicalFilter {l entry finish} {H J : HeapState} {d : Call} {o : CFG.Output Value KernelData Reg.count}
    (input : d.mem=(atPrefix l entry).external) (ptr : word d.args 7=reg (atPrefix l entry) .rdi)
    (output : o.store=(atPrefix l finish).external)
    (removed : J.allocs=H.allocs.filter (·.1 != word d.args 7)) (kept : BytesKept d.mem o.store J.allocs) :
    J.allocs=H.allocs.filter (·.1 != reg (atPrefix l entry) .rdi) ∧
    BytesKept (atPrefix l entry).external (atPrefix l finish).external J.allocs := by
  rw [←ptr,←input,←output]; exact ⟨removed,kept⟩

/-- On a null or directly mapped free, the linked munmap path either keeps
    the old mapping or removes it. A retired heap address stays separate
    from the file system's physical pages. -/
def RetiredFileBytes (H J : HeapState) (m : KernelData) : Prop :=
  ∀ addr, (∃ r ∈ H.regions, r.base.toNat ≤ addr ∧ addr < r.base.toNat+r.len) →
    (∀ r∈J.regions, ¬(r.base.toNat ≤ addr ∧ addr < r.base.toNat+r.len)) →
    ∀ pg off, pg ∈ m.fileSystem.pages → Memory.location (Memory.space m) addr ≠ some (pg,off)

/-- The outer destructor returns with RSP eight above its entry. An ordinary
    nested free stays at or below its own entry RSP until its actual RET. -/
private theorem beforeOuterReturn {outer : Site} {l row entry start stack now x}
    (depth : AllocatorStackBound l Img.instrs entry start stack)
    (inside : AllocatorInterior l Img.instrs entry start stack now x)
    (below : (reg (atPrefix l entry) .rsp).toNat≤(reg (atPrefix l row) .rsp).toNat)
    (high : (reg (atPrefix l row) .rsp).toNat+8<2^64) :
    ¬RowStop l outer (atPrefix l row) x.machine := by
  intro cut
  have sp := congrArg BitVec.toNat cut.2
  rw [←inside.physical.2,BitVec.toNat_add,Nat.mod_eq_of_lt (by exact high)] at sp
  have bound := depth inside
  change (reg (atPrefix l now) .rsp).toNat=(reg (atPrefix l row) .rsp).toNat+8 at sp
  omega

/-- The two linked facts about the caller at one ordinary CALL to free.
    Repeated calls may instantiate this same return address and block. -/
structure InnerFreeReturn where
  pc : BitVec 64
  frames : List (Frame KernelData)
  returned : CFG.Output Value KernelData Reg.count → Thread KernelData
  pops : ∀ {c : HeapCall} {o J}, c.call.ret=pc → HeapPost c o J freeScratch none →
    Thread.ret Img.image frames o=.next (returned o)
  registers : ∀ {x tid o}, Agrees Img.instrs.lifting x → Running x tid (returned o) →
    reg x.machine .rsp=word o.values 4 ∧ x.machine.RIP=pc

private theorem InnerFreeReturn.paid (site : InnerFreeReturn) {l row entry start source z i y active pending H o rs rule} {c : HeapCall}
    (before : HeapAt l entry H) (env : c.E=heapEnv l) (heap : c.H=H)
    (sp : c.call.rsp=reg (atPrefix l entry) .rsp) (initial : c.call.mem=(atPrefix l entry).external)
    (word_ : c.call.ret=site.pc)
    (ledger : let r : InvocationReturn := ⟨freeInvocation entry start site.frames site.pc,source,z,.run i,y⟩
              InvocationLedger l row r.finish y active (r::pending))
    (post : (freeSpec rule).post c o rs)
    (ex : (Ladder.trace P l.initial (source++[.run i])).ending=.exhausted)
    (state : atPrefix l (source++[.run i])=y.machine)
    (ag : Agrees Img.instrs.lifting y) (run : Running y l.tid (site.returned o))
    (memory : o.store=(atPrefix l (source++[.run i])).external) :
    InvocationLedger l row (source++[.run i]) y active pending ∧
    ∃ J, Released l entry (source++[.run i]) H J ∧ HeapAt l (source++[.run i]) J ∧
      HeapPost c o J freeScratch none ∧ J.allocs=H.allocs.filter (·.1 != word c.call.args 7) ∧
      BytesKept c.call.mem o.store J.allocs := by
  obtain ⟨rsp,rip⟩ := site.registers ag run
  have pcAt : AtPC l (atPrefix l (source++[.run i])) site.pc :=
    ⟨⟨_,ex,rfl⟩,state ▸ run.current,state ▸ run.user,state ▸ rip⟩
  obtain ⟨_,J,hp,_,_⟩ := id post
  have saved : site.pc=memLoad (atPrefix l entry).external (reg (atPrefix l entry) .rsp) 64 := by
    rw [←initial,←sp]; exact word_.symm
  exact sealFreeInvocation ledger pcAt
    ⟨state ▸ (rsp.trans (hp.returns.2.1.trans (congrArg (fun p : BitVec 64 => p+8) sp))),pcAt.rip.trans saved⟩
    before env heap memory post

/-- Each ordinary or classifier CALL pays its own physical free before the
    destructor continues from the saved program counter. -/
theorem InnerFreeReturn.thenFree {outer : Site} {l row entry x t n b H c rule} (site : InnerFreeReturn)
    {I : List Decision → State Img.image → Prop}
    (F : CallerFrame l Img.instrs (RowStop l outer (atPrefix l row)))
    (held : ∀ {now z}, I now z → F.holds z)
    (step : ∀ {now z d y}, AllocatorInterior l Img.instrs entry x site.frames now z →
      I now z → ¬RowStop l outer (atPrefix l row) z.machine →
      (linuxUserVM Img.image Img.instrs.knows).step z d=.next y [] →
      AllocatorInterior l Img.instrs entry x site.frames (now++[d]) y → I (now++[d]) y)
    (original : FreeEntryAt l site.pc entry entry)
    (body : CallsSegment Img.instrs.lifting l.tid ReplyHistory
      (NativeEnd l Img.instrs (freeSpec rule) c site.frames) n [] t)
    (pre : (freeSpec rule).pre c c.call.args x.machine.external)
    (enters : Thread.enterFn Img.image "free" c.call.args x.machine.external site.frames=some t)
    (ex : (Ladder.trace P l.initial entry).ending=.exhausted)
    (state : atPrefix l entry=x.machine) (initialI : I entry x)
    (agree : Agrees Img.instrs.lifting x) (run : Running x l.tid t) (only : OnlyTask x.machine l.tid)
    (floor : 0x401100≤(reg x.machine .rsp).toNat) (sockets : ∀ id, x.machine.external.socket? id=none)
    (zombies : NoExternalZombie x.machine.external)
    (below : (reg (atPrefix l entry) .rsp).toNat≤(reg (atPrefix l row) .rsp).toNat)
    (high : (reg (atPrefix l row) .rsp).toNat+8<2^64)
    (budget : F.expiryBudget≤b) (before : HeapAt l entry H)
    (env : c.E=heapEnv l) (heap : c.H=H) (sp : c.call.rsp=reg (atPrefix l entry) .rsp)
    (initial : c.call.mem=(atPrefix l entry).external) (word_ : c.call.ret=site.pc)
    (next : ∀ {q z i y} {o : CFG.Output Value KernelData Reg.count} {rs J}, let finish := q++[.run i]
      AllocatorInterior l Img.instrs entry x site.frames q z → I q z →
      ¬RowStop l outer (atPrefix l row) z.machine →
      (linuxUserVM Img.image Img.instrs.knows).step z (.run i)=.next y [] → NativeReplies l entry q rs → o.store=(atPrefix l finish).external →
      word c.call.args 7=reg (atPrefix l entry) .rdi →
      ((Ladder.trace P l.initial finish).ending=.exhausted ∧ atPrefix l finish=y.machine) → Agrees Img.instrs.lifting y →
      Running y l.tid (site.returned o) → OnlyTask y.machine l.tid →
      WalkReceipts l finish entry finish → Released l entry finish H J → HeapAt l finish J →
      HeapTrace c.call.mem.current rule rs → HeapPost c o J freeScratch none →
      J.allocs=H.allocs.filter (·.1 != reg (atPrefix l entry) .rdi) →
      BytesKept (atPrefix l entry).external (atPrefix l finish).external J.allocs →
      ((word c.call.args 7=0 ∨ Mallocng.Free.MappedAllocation c (word c.call.args 7)) →
        RetiredFileBytes H J (atPrefix l finish).external) →
      IndexedToCut l outer.back (RowStop l outer (atPrefix l row)) finish y.machine b) :
    IndexedToCut l outer.back (RowStop l outer (atPrefix l row)) entry x.machine (b+1+n) := by
  let frames := site.frames
  have bounds := ScratchDepth.Interior.free_observedInteriorFacts rule l entry x frames c _ t pre enters agree run only floor sockets zombies
  have walked := freeWalked rule l entry x frames c _ t pre enters agree run only floor sockets zombies
  have pcs : ScratchDepth.Interior.FreeInteriorPC l entry x frames :=
    ScratchDepth.Interior.free_interiorPC rule l entry x frames c _ t pre enters agree run only floor sockets zombies
  have wrapper : ScratchDepth.Interior.WrapperIdentity 0x406127 l entry x frames :=
    ScratchDepth.Interior.free_wrapperIdentity rule l entry x frames c _ t pre enters agree run only floor sockets zombies
  have native := ScratchDepth.Interior.free_rankedReturn rule l entry x frames c _ t pre enters agree run only floor sockets zombies
  have room : (reg (atPrefix l entry) .rsp).toNat+8<2^64 := by omega
  have scope : AllocatorScope l (freeSpec rule) c entry x frames outer.back
      (RowStop l outer (atPrefix l row)) b I F := by
    refine ⟨held,step,fun inside go => freeObserved walked bounds.observed inside go,
      (fun inside _ => FreePCExclusion.sites (FreePCExclusion.ofInterior pcs) inside),fun inside _ done_ =>
      (beforeOuterReturn bounds.stackBound inside below high done_).elim,native,fun _ _ bad => bad,?_⟩
    intro q z rs u o inside inv log _ running ret post
    obtain ⟨_,J,hp,_,_⟩ := id post
    have pop := site.pops word_ hp
    refine ⟨_,pop,?_⟩
    intro i y early go ag back alone
    have physical := rowPrefixNext inside.physical.1 (inside.physical.2.symm ▸ (step_next go).1)
    obtain ⟨task,found,user⟩ := back.user
    have stored : o.store=(atPrefix l (q++[.run i])).external :=
      ((LinuxUserProofs.VM.ret_store pop).symm.trans ((ag.tasks l.tid _ back.position).user found user).2.2.2.2.2).trans
        (congrArg (fun s : KernelState => s.external) physical.2).symm
    have ticket := FreeLog.atReturn original bounds.stackBound room (FreeEntryAt.ofWrapper original (FreePCExclusion.ofInterior pcs) wrapper) inside running ret go
    obtain ⟨closed,J',paid,after_,hp',allocs,bytes⟩ :=
      site.paid before env heap sp initial word_ ticket post physical.1 physical.2 ag back stored
    have ptr := (enteredFreePtr enters agree run).trans (congrArg (fun s => reg s .rdi) state).symm
    have frame := physicalFilter initial ptr stored allocs bytes
    apply next inside inv early go log stored ptr physical ag back alone closed.receipts paid after_ post.1 hp' frame.1 frame.2
    intro mapped
    have larger := ScratchDepth.Interior.free_pagesNativeReturn rule l entry x frames c _ t
      ⟨pre.1,mapped,pre.2.2⟩ enters agree run only floor sockets zombies
    have pages := (larger.post inside log running ret).2
    have inv : HeapInv c.E c.call.mem c.H := by rw [initial,state]; exact pre.1.inv
    rw [←stored,←heap]
    exact pages.retired inv hp'
  obtain ⟨_,progress,_,init⟩ := body
  have rank := AllocatorRank.running agree run only (progress.callSteps n [] t init)
  have result := scope.toCut (.entryState ex state) initialI .start rank budget
  simpa only [Nat.add_assoc,Nat.add_comm 1 n] using result

end ProvableZdr.Llama2c.Main.Cleanup
