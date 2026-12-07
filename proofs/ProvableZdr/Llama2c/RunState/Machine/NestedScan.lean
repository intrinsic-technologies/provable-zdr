import ProvableZdr.Llama2c.RunState.Machine.InnerKinds
import ProvableZdr.Llama2c.RunState.Machine.InnerReturn

namespace ProvableZdr.Llama2c.RunState.Machine
open X86Proofs X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Img Spec Composition Composition.Concrete Composition.CallLegs Mallocng ScratchDepth.Interior

/-- Push the root key on its first outgoing decision and push later aliases
    separately. A prefix at the initial VM has not consumed that first turn. -/
theorem scanFromRoot {l row root now x enclosing pending}
    (initial : HeapInvocation.Live l root root.key.entry root.start)
    (startLog : InvocationLedger l row root.key.entry root.start enclosing pending)
    (inside : AllocatorInterior l instrs root.key.entry root.start root.stack now x)
    (classify : ∀ {p z}, AllocatorInterior l instrs root.key.entry root.start root.stack p z →
      (¬OrdinaryTravel.HeapEntry l p) ∨ WrapperEntry l root.key.entry p ∧
        ∃ pc, AtPC l (atPrefix l p) pc ∧ publicRequest (atPrefix l p) pc=some root.key.request)
    (outer : ∀ {p z d y}, AllocatorInterior l instrs root.key.entry root.start root.stack p z →
      (linuxUserVM image instrs.knows).step z d=.next y [] → ∀ a∈enclosing, ¬AllocatorRetDecision l a.stack z d) :
    (now=root.key.entry ∧ x=root.start) ∨
      ∃ aliases, InvocationLedger l row now x ((aliases++[root])++enclosing) pending ∧
        ∀ a∈aliases, SameCaller l root a := by
  induction inside with
  | entryState => exact .inl ⟨rfl,rfl⟩
  | @step p z y d source before go ih =>
    apply Or.inr
    rcases ih with ⟨rfl,rfl⟩|⟨prior,ledger,same⟩
    · have fresh := startLog.push root initial (by
        intro a member
        rcases List.mem_cons.mp member with rfl|old
        · exact before
        · exact outer source go _ old) go
      exact ⟨[],fresh,by simp⟩
    · exact scanAliases initial source ((AllocatorInterior.entryState source.physical.1 source.physical.2).step before go)
        ledger same classify outer

/-- Seal the real nested pop using only the ledger at its entry and the native
    malloc evidence for this invocation. No caller supplies intermediate aliases. -/
theorem nestedFirstReturn {l row ds start now x i y t u o ns k enclosing pending args}
    (f : Field) (c : HeapCall) (outer : Frames)
    (pre : (mallocSpec replyRule).pre c args start.machine.external)
    (ent : Thread.enterFn image "malloc" args start.machine.external
      (.call "calloc" 3 (some ⟨64,Calloc.mallocPC⟩)::outer)=some t)
    (ag : Agrees instrs.lifting start) (run : Running start l.tid t) (single : OnlyTask start.machine l.tid)
    (floor : 0x401100≤(reg start.machine .rsp).toNat) (sockets : ∀ id,start.machine.external.socket? id=none)
    (zombies : NoExternalZombie start.machine.external) (size : (word args 7).toNat=f.bytes)
    (saved : c.call.ret=Calloc.mallocPC) (env : c.E=heapEnv l)
    (input : c.call.mem=(atPrefix l ds).external) (sp : c.call.rsp=reg (atPrefix l ds) .rsp)
    (heap : HeapAt l ds c.H) (prior : Receipts l ds c.H ns k)
    (startLog : InvocationLedger l row ds start enclosing pending)
    (under : ∀ a∈enclosing, a.stack=outer)
    (inside : AllocatorInterior l instrs ds start (.call "calloc" 3 (some ⟨64,Calloc.mallocPC⟩)::outer) now x)
    (source : Agrees instrs.lifting x) (running : Running x l.tid u)
    (ret : ReturnThread image (.call "calloc" 3 (some ⟨64,Calloc.mallocPC⟩)::outer) o u)
    (go : (linuxUserVM image instrs.knows).step x (.run i)=.next y []) :
    let root : HeapInvocation := ⟨⟨ds,some f.bytes,Calloc.mallocPC⟩,start,.call "calloc" 3 (some ⟨64,Calloc.mallocPC⟩)::outer⟩
    root.Live l ds start →
    let last := now++[.run i]
    InvocationLedger l row last y enclosing pending ∧ ReturnedCall l ds last (some f.bytes) ∧
      AfterMalloc.After l.tid outer y ∧ ∃ J, HeapAt l last J ∧ Receipts l last J (f.bytes::ns) k := by
  intro root initial last
  have logs {p z} (path : AllocatorInterior l instrs ds start root.stack p z) : ∃ log, NativeReplies l ds p log := by
    induction path with
    | entryState => exact ⟨[],.start⟩
    | step _ _ _ ih => obtain ⟨log,history⟩ := ih;exact ⟨_,history.step _⟩
  obtain ⟨rs,replies⟩ := logs inside
  have body := malloc_nativeReturn replyRule l ds start root.stack c args t pre ent ag run single floor sockets zombies
  have post : (mallocSpec replyRule).post c o rs := body.post inside replies running ret
  obtain ⟨pcs,sites⟩ := nestedAliasKinds f c _ pre ent ag run single floor sockets zombies size
  have away := mallocRetNoEntry (i:=i) ent ag run single inside
    ((sites inside).imp id (fun h => h.1)) running ret
  have made := scanFromRoot initial startLog inside (by
    intro p z along
    exact (sites along).imp id (fun h => ⟨h.1,0x40639d,h.2⟩)) (by
    intro p z d after_ along _ a member
    exact enclosingNotReturning (pcs along).1 (under a member))
  rcases made with ⟨eqn,_⟩|⟨aliases,ledger,same⟩
  · have excluded := away now (List.prefix_refl _) (List.prefix_append _ _) (by simp)
    obtain ⟨pc,at_,req⟩ := initial.opened.admitted
    exact (excluded (eqn ▸ ⟨pc,root.key.request,at_,req⟩)).elim
  · have nativeSize : (word c.call.args 7).toNat=f.bytes := pre.1.holds.1 ▸ size
    exact sealNestedMalloc f c outer nativeSize saved env input sp source running ret go
      inside.physical.1 inside.physical.2 post heap prior away under ledger same

end ProvableZdr.Llama2c.RunState.Machine
