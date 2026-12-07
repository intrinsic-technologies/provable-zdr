import ProvableZdr.Llama2c.Parts.ChatNativeRules
import ProvableZdr.Llama2c.ChatLoop.EncodeOpenHistory
import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.ReceiptPrefix
import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.MallocInterior
import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.ReturnRegisters

namespace ProvableZdr.Llama2c.Parts.Heap

open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Concrete CallLegs Llama2c.ChatLoop Mallocng Parts.Chat

namespace CloseBody

open Llama2c.Main.BuildTokenizerSampler Llama2c.Main.Cleanup ScratchDepth.Interior OrdinaryTravel

set_option maxRecDepth 24000
set_option maxHeartbeats 2500000

private theorem mallocAway {l : Launch} {entry} {start : State Img.image} {stack now x t u out} {c : HeapCall}
    (pre : (mallocSpec replyRule).pre c c.call.args start.machine.external)
    (ent : Thread.enterFn Img.image "malloc" c.call.args start.machine.external stack = some t)
    (ag : Agrees Img.instrs.lifting start) (run : Running start l.tid t)
    (phys : Llama2c.ChatLoop.ChatPhysInv l start.machine) (floor : 0x401100 ≤ (reg start.machine .rsp).toNat)
    (inside : AllocatorInterior l Img.instrs entry start stack now x)
    (active : Running x l.tid u) (ret : ReturnThread Img.image stack out u) : ¬ HeapEntry l now := by
  have reach : MallocReach.certificate.InteriorPC l entry start stack := MallocReach.interiorPC replyRule l entry start stack c _ t pre ent ag run phys.only floor
    phys.kernel.socketAbsent phys.noExternalZombie
  rcases MallocReach.classify reach inside with ⟨_,_,_,rip⟩ | away
  · have wrap := MallocReach.wrapperIdentity replyRule l entry start stack c _ t pre ent ag run phys.only
      floor phys.kernel.socketAbsent phys.noExternalZombie inside rip
    obtain rfl := active.thread_eq (wrapperBeforeRun inside ag run phys.only wrap.history).2
    rw [Thread.enterFn_of_func (show Img.image.func "malloc" = some (Img.Fn.malloc.ir Img.place_malloc) from rfl)] at ent
    cases ent
    obtain ⟨_,_,_,_,last⟩ := ret
    exact nomatch last
  · exact MallocReach.noPublic away

private theorem freeAway {l : Launch} {entry} {start : State Img.image} {stack now x t u out} {c : HeapCall}
    (pre : (freeSpec replyRule).pre c c.call.args start.machine.external)
    (ent : Thread.enterFn Img.image "free" c.call.args start.machine.external stack = some t)
    (ag : Agrees Img.instrs.lifting start) (run : Running start l.tid t)
    (phys : Llama2c.ChatLoop.ChatPhysInv l start.machine) (floor : 0x401100 ≤ (reg start.machine .rsp).toNat)
    (inside : AllocatorInterior l Img.instrs entry start stack now x)
    (active : Running x l.tid u) (ret : ReturnThread Img.image stack out u) : ¬ HeapEntry l now := by
  have reach : FreeInteriorPC l entry start stack := free_interiorPC replyRule l entry start stack c _ t pre ent ag run phys.only floor
    phys.kernel.socketAbsent phys.noExternalZombie
  rintro ⟨pc,n,atPC,req⟩
  have except := FreePCExclusion.ofInterior reach inside
  have a : pc ≠ 0x40639d := by rintro rfl; exact except _ (by decide) atPC
  have b : pc ≠ 0x406040 := by rintro rfl; exact except _ (by decide) atPC
  by_cases free : pc = 0x406127
  · have wrap := free_wrapperIdentity replyRule l entry start stack c _ t pre ent ag run phys.only
      floor phys.kernel.socketAbsent phys.noExternalZombie inside (atPC.rip.trans free)
    obtain rfl := active.thread_eq (wrapperBeforeRun inside ag run phys.only wrap.history).2
    rw [Thread.enterFn_of_func (show Img.image.func "free" = some (Img.Fn.free.ir Img.place_free) from rfl)] at ent
    cases ent
    obtain ⟨_,_,_,_,last⟩ := ret
    exact nomatch last
  · rw [publicRequest,ite_eq_right a,ite_eq_right b,ite_eq_right free] at req
    contradiction

private theorem retAway {l row q x r active u out}
    (b : ChatBody l row q x r active) (run : Running x l.tid u)
    (ret : ReturnThread Img.image r.invocation.stack out u) : ¬ HeapEntry l q := by
  obtain ⟨t,ent,started⟩ := b.admitted.entered
  have pre := b.admitted.pre
  have ag := b.admitted.agrees
  have phys := b.admitted.phys
  have floor := b.admitted.floor
  cases r with | mk inv site c pos visits =>
    cases site <;> first
      | exact mallocAway (c := c) pre ent ag started phys floor b.inside run ret
      | exact freeAway (c := c) pre ent ag started phys floor b.inside run ret

/-- Replay the return with a bare stack to observe the output store independently
    of the liveness mask at the caller. -/
private theorem retStore {tid x y u stack out i} (atU : AtThread tid x u)
    (ret : ReturnThread Img.image stack out u)
    (go : (linuxUserVM Img.image Img.instrs.knows).step x (.run i) = .next y []) :
    out.store = y.machine.external := by
  let bare := {u with stack := []}
  have rel := atU.relation
  have bareRel : ThreadRel Img.instrs 0 bare x.machine := by
    refine ⟨?_,rel.store,rel.ready,rel.code⟩
    obtain ⟨e,ent,body,is,block,pos,code,counts,lock,rip,regs,bytes,linked,_⟩ := rel.boundary
    exact ⟨e,ent,body,is,block,pos,code,counts,lock,rip,regs,bytes,linked,.nil (by simp [maskLe])⟩
  have done_ : ReturnThread Img.image [] out bare := by
    obtain ⟨f,ent,last,_,result⟩ := ret
    exact ⟨f,ent,last,rfl,result⟩
  obtain ⟨_,_,cert⟩ := Img.instrs.step_done bareRel done_.step
  obtain ⟨_,next,_,_,observed⟩ := cert i
  rw [(step_next go).1] at next
  cases next
  exact observed.store

private theorem rootLive {l a q x} (root : HeapInvocation.Live l a a.key.entry a.start)
    (path : AllocatorInterior l Img.instrs a.key.entry a.start a.stack q x) : a.Live l q x := by
  induction path with
  | entryState => exact root
  | step _ before go ih => exact ih.step before go

private theorem pathPrefix {l e start stack q x}
    (path : AllocatorInterior l Img.instrs e start stack q x) : e <+: q := by
  induction path with
  | entryState => exact List.prefix_refl _
  | step _ _ _ ih => exact ih.trans (List.prefix_append _ _)

private theorem pagesWithin {l e q a cap} (pages : ReceiptPagesAt l e cap)
    (gap : ∃ turns, q = e ++ turns ∧ NoReturn l e turns) (lo : e <+: a) (hi : a <+: q) :
    ReceiptPagesAt l a cap := by
  obtain ⟨t,rfl⟩ := lo
  apply pages.afterGap
  obtain ⟨turns,eqn,empty⟩ := gap
  obtain ⟨more,path⟩ := hi
  have same : turns = t ++ more := List.append_cancel_left (by rw [←eqn,←path,List.append_assoc])
  subst turns
  intro entry stop rest ending lt n
  exact empty entry stop (rest ++ more) (by rw [←List.append_assoc,ending,List.append_assoc]) lt n

/-- All accounts ending here start at one of the open aliases. Move the
    root's allowance to that alias along the same return-free interval. -/
private theorem accountEntries {l row q x r active d H}
    (cut : CutState l .chat row H) (b : ChatBody l row q x r active) (away : ¬ HeapEntry l q) :
    ∀ e n, ReturnedCall l e (q ++ [d]) n → n = r.site.request ∧
      ReceiptPagesAt l e (paidPageCap (r.site.fixed r.visits) r.visits) := by
  apply historyAtRet (b.log.log (by simp)) cut.closed away
  intro key mem
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp mem
  have live := b.log.live a ha
  have alias_ := b.aliases a ha
  exact ⟨live.opened,fun _ => ⟨alias_.request.trans b.admitted.request,
    pagesWithin b.admitted.paid.pages b.gap (pathPrefix alias_.fromRoot) live.opened.span⟩⟩

private theorem closeLog {l row q x r active d y}
    (b : ChatBody l row q x r active) (away : ¬ HeapEntry l q)
    (ret : AllocatorRetDecision l r.invocation.stack x d)
    (go : (linuxUserVM Img.image Img.instrs.knows).step x d = .next y []) :
    RowReceiptLog l row (q ++ [d]) [] := by
  have none : NoEntry l q (q ++ [d]) := by
    intro e lo _ lt
    obtain rfl := lo.eq_of_length_le (by simpa only [List.length_append,List.length_singleton,
      Nat.lt_succ_iff] using lt)
    exact away
  have ledger : InvocationLedger l row q x (active ++ []) [] := by simpa using b.log
  have next := ledger.atRet active none (fun a ha => (b.aliases a ha).stack ▸ ret) (by simp) go
  apply next.log
  intro t ht
  simp only [List.append_nil,List.mem_map] at ht
  obtain ⟨a,ha,rfl⟩ := ht
  exact (b.aliases a ha).returned _ rfl (next.first _ (by simpa using List.mem_map.mpr ⟨a,ha,rfl⟩))

/-- The row log records a key at the root prefix. The stack bound rules out
    its appearance among the calls which the log has already closed. -/
private theorem rootReceipt {l row q x r active d y H}
    (cut : CutState l .chat row H) (b : ChatBody l row q x r active) (away : ¬ HeapEntry l q)
    (ret : AllocatorRetDecision l r.invocation.stack x d)
    (go : (linuxUserVM Img.image Img.instrs.knows).step x d = .next y []) :
    ReturnedCall l r.invocation.key.entry (q ++ [d]) r.site.request := by
  have live := rootLive b.admitted.live b.inside
  obtain ⟨pc,entry,decode⟩ := live.opened.admitted
  have public_ : HeapEntry l r.invocation.key.entry := ⟨pc,_,entry,decode⟩
  have strict : r.invocation.key.entry.length < q.length := by
    apply Nat.lt_of_not_ge
    intro ge
    exact away (live.opened.span.eq_of_length_le ge ▸ public_)
  rcases openOrSeen (b.log.log (by simp)) cut.closed _ live.opened.span strict public_ with
    ⟨key,member,eqn⟩ | ⟨s,lo,hi,pop⟩
  · obtain ⟨a,ha,rfl⟩ := List.mem_map.mp member
    have alias_ := b.aliases a ha
    let ticket : InvocationReturn := ⟨a,q,x,d,y⟩
    have first : ticket.First l := ⟨b.log.live a ha,alias_.stack ▸ ret,go⟩
    have paid := first.receipt (alias_.returned ticket rfl first)
    change ReturnedCall l a.key.entry (q ++ [d]) a.key.request at paid
    rwa [eqn,alias_.request,b.admitted.request] at paid
  · have opened := live.opened.stepOfStackBound d (live.bound b.inside) live.room
    exact (opened.first _ lo (hi.trans (List.prefix_append q [d]))
      (by have := hi.length_le; simp; omega) pop).elim

private theorem freePages {l start finish cap} (paid : ReturnedCall l start finish none)
    (entries : ∀ e n, ReturnedCall l e finish n → n = none ∧ ReceiptPagesAt l e cap) :
    ReceiptPagesAt l finish cap := by
  intro J ns k h
  generalize stopEq : finish = ending at h
  induction h with
  | start =>
    obtain ⟨turns,ne,eqn⟩ := paid.interval
    exact (ne (List.append_eq_nil_iff.mp (eqn.symm.trans stopEq)).2).elim
  | @travel ds H ns k prev turns gap ih =>
    cases turns with
    | nil => exact ih (by simpa using stopEq)
    | cons d tail =>
      exact (gap start finish [] (by simpa using stopEq.symm) (by rw [stopEq]; simp) _ paid).elim
  | fixed prev ret _ _ charge _ =>
    subst finish
    exact nomatch (entries _ _ ret).1
  | encode prev ret _ _ charge _ =>
    subst finish
    exact nomatch (entries _ _ ret).1
  | free prev ret _ _ charge _ =>
    subst finish
    rw [show _ = _ from charge]
    exact (entries _ _ ret).2 _ _ _ prev

private theorem pay {l row r finish J} (admits : ChatRoot.Admitted l row r)
    (receipt : ReturnedCall l r.invocation.key.entry finish r.site.request)
    (entries : ∀ e n, ReturnedCall l e finish n → n = r.site.request ∧
      ReceiptPagesAt l e (paidPageCap (r.site.fixed r.visits) r.visits))
    (closed : RowReceiptLog l row finish [])
    (inv : HeapInv (heapEnv l) (atPrefix l finish).external J)
    (base : J.dataBase = r.call.H.dataBase)
    (charge : Budget.CallCharge r.site.request (reg (atPrefix l finish) .rax) r.call.H J) :
    ChatPaid l row finish J (r.site.afterFixed r.visits) (r.site.afterVisits r.visits) := by
  have ledger := admits.paid.selected
  obtain ⟨a,site,c,pos,v⟩ := r
  cases site with
  | tokens | index =>
    refine ⟨ledger.fixedReturn receipt inv base charge,?_,closed⟩
    have h := receiptPagesAtReturn receipt entries
    simpa only [ChatCallSite.afterFixed,ChatCallSite.afterVisits,ChatCallSite.fixed,ChatCallSite.request,
      paidPageCap,List.map_cons,List.sum_cons,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm,
      reduceCtorEq,ite_false] using h
  | scratch =>
    refine ⟨ledger.scratchReturn receipt inv base charge,?_,closed⟩
    have h := receiptPagesAtReturn receipt entries
    simpa only [ChatCallSite.afterFixed,ChatCallSite.afterVisits,ChatCallSite.request,paidPageCap,
      ite_true,Nat.add_mul,Nat.one_mul,Nat.add_assoc] using h
  | release | tail => exact ⟨ledger.freeReturn receipt inv base charge,freePages receipt entries,closed⟩

private theorem postAt {l row r finish out rs}
    (admits : ChatRoot.Admitted l row r) (post : r.site.spec.post (r.site.ctx r.call) out rs)
    (storeEq : out.store = (atPrefix l finish).external)
    (ax : word out.values 0 = reg (atPrefix l finish) .rax)
    (receipt : ReturnedCall l r.invocation.key.entry finish r.site.request)
    (entries : ∀ e n, ReturnedCall l e finish n → n = r.site.request ∧
      ReceiptPagesAt l e (paidPageCap (r.site.fixed r.visits) r.visits))
    (log : RowReceiptLog l row finish []) :
    ∃ J, ChatClosed l row finish r out rs J := by
  have mkPaid {J depth} (hp : HeapPost r.call out J depth r.site.request) :=
    pay admits receipt entries log (admits.env ▸ storeEq ▸ hp.inv) hp.dataBase (ax ▸ hp.charge)
  obtain ⟨a,site,c,pos,v⟩ := r
  cases site with
  | tokens | index | scratch =>
    change (mallocSpec replyRule).post c out rs at post
    obtain ⟨trace,J,hp,mem⟩ := post
    have req := admits.bytes rfl
    have selected : HeapPost c out J stackScratch _ := req.symm ▸ hp
    exact ⟨J,mkPaid selected,trace,storeEq,selected,mem⟩
  | release | tail =>
    change (freeSpec replyRule).post c out rs at post
    obtain ⟨trace,J,hp,mem⟩ := post
    exact ⟨J,mkPaid hp,trace,storeEq,hp,mem⟩

end CloseBody

open CloseBody Llama2c.Main.BuildTokenizerSampler Llama2c.Main.Cleanup in
/-- Seal every alias, charge the native post once and retain its exact output heap. -/
theorem closeBody {l ds H} (cut : CutState l .chat ds H)
    (here : Here Concrete.carry l .chat (atPrefix l ds)) : CloseBody l ds := by
  intro q x r active u out i y b run ret go
  have away := retAway b run ret
  have returning : AllocatorRetDecision l r.invocation.stack x (.run i) := ⟨i,u,out,rfl,run,ret⟩
  have paid := rootReceipt cut b away returning go
  have log := closeLog b away returning go
  obtain ⟨rs,replies⟩ := interiorReplies b.inside
  have post := b.native.post b.inside replies run ret
  obtain ⟨_,_,_,_,walk⟩ := b.walked
  have atU : AtThread l.tid x u := ⟨((walk b.inside).1.environment).1,run⟩
  have finish := rowPrefixNext b.inside.physical.1 (b.inside.physical.2.symm ▸ (step_next go).1)
  have ax : word out.values 0 = reg y.machine .rax :=
    congrArg (Value.get 64) (physicalReturnRegisters atU ret go 0 (by decide) (by decide))
  obtain ⟨J,closed⟩ := postAt b.admitted post (by rw [show atPrefix l (q ++ [.run i]) = y.machine from finish.2]; exact retStore atU ret go)
    (by rw [show atPrefix l (q ++ [.run i]) = y.machine from finish.2]; exact ax)
    paid (accountEntries cut b away) log
  exact ⟨rs,J,replies,closed⟩

end ProvableZdr.Llama2c.Parts.Heap
