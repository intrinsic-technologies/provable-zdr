import ProvableZdr.Llama2c.Parts.ChatNativeRules
import ProvableZdr.Llama2c.ReadCheckpoint.CheckpointFileSites
import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.SamplerFirstReturn

namespace ProvableZdr.Llama2c.Parts.Heap

open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Composition Concrete CallLegs Llama2c.ChatLoop Mallocng Parts.Chat

namespace PushBody
open ScratchDepth.Interior Llama2c.Main.BuildTokenizerSampler Llama2c.Main.Cleanup

set_option maxRecDepth 24000
set_option maxHeartbeats 2000000

private theorem appendInterior {l e start stack q x z y}
    (h : AllocatorInterior l Img.instrs e start stack q x)
    (suffix : AllocatorInterior l Img.instrs q x stack z y) :
    AllocatorInterior l Img.instrs e start stack z y := by
  induction suffix with
  | entryState => exact h
  | step _ before go ih => exact ih.step before go

private def Wrapper (l : Launch) (a : HeapInvocation) : Prop :=
  ∀ {q x}, AllocatorInterior l Img.instrs a.key.entry a.start a.stack q x →
    publicAt l q → WrapperEntry l a.key.entry q ∧
      ∃ pc, AtPC l (atPrefix l q) pc ∧ publicRequest (atPrefix l q) pc = some a.key.request

private theorem mallocWrapper {l} {a : HeapInvocation} {c : HeapCall} {t}
    (pre : (mallocSpec replyRule).pre c c.call.args a.start.machine.external)
    (entered : Thread.enterFn Img.image "malloc" c.call.args a.start.machine.external a.stack = some t)
    (run : Running a.start l.tid t) (ag : Agrees Img.instrs.lifting a.start)
    (phys : Llama2c.ChatLoop.ChatPhysInv l a.start.machine)
    (floor : 0x401100 ≤ (reg a.start.machine .rsp).toNat)
    (req : a.key.request = some (word c.call.args 7).toNat) :
    Wrapper l a := by
  intro q x path pub
  have reach : MallocReach.certificate.InteriorPC l a.key.entry a.start a.stack := MallocReach.interiorPC replyRule l a.key.entry a.start a.stack c _ t pre entered ag run
    phys.only floor phys.kernel.socketAbsent phys.noExternalZombie
  rcases MallocReach.classify reach path with ⟨_,active,_,pc⟩ | away
  · have wrap := MallocReach.wrapperIdentity replyRule l a.key.entry a.start a.stack c _ t pre entered ag run
      phys.only floor phys.kernel.socketAbsent phys.noExternalZombie path pc
    have arg := Llama2c.ReadCheckpoint.checkpointWrapperArgument path ag run phys.only wrap.history
    have initial := running_relation ag run
    rw [Thread.enterFn_of_func (show Img.image.func "malloc" = some (Img.Fn.malloc.ir Img.place_malloc) from rfl)] at entered
    cases entered
    have size : word c.call.args 7 = reg a.start.machine .rdi := congrArg (Value.get 64)
      (initial.boundary.at_knows 7 7 (by change (7,7) ∈ entryMap (Img.Fn.malloc.live 0); decide +kernel)).2
    exact ⟨wrap,0x40639d,⟨⟨q,path.physical.1,rfl⟩,path.physical.2 ▸ active.current,
      path.physical.2 ▸ active.user,pc⟩,by simp [publicRequest,req,path.physical.2,arg,size]⟩
  · exact (MallocReach.noPublic away pub).elim

private theorem freeWrapper {l} {a : HeapInvocation} {c : HeapCall} {t}
    (pre : (freeSpec replyRule).pre c c.call.args a.start.machine.external)
    (entered : Thread.enterFn Img.image "free" c.call.args a.start.machine.external a.stack = some t)
    (run : Running a.start l.tid t) (ag : Agrees Img.instrs.lifting a.start)
    (phys : Llama2c.ChatLoop.ChatPhysInv l a.start.machine)
    (floor : 0x401100 ≤ (reg a.start.machine .rsp).toNat) (req : a.key.request = none) :
    Wrapper l a := by
  intro q x path pub
  have reach : FreeInteriorPC l a.key.entry a.start a.stack := free_interiorPC replyRule l a.key.entry a.start a.stack c _ t pre entered ag run
    phys.only floor phys.kernel.socketAbsent phys.noExternalZombie
  obtain ⟨pc,n,active,call⟩ := pub
  have no := FreePCExclusion.ofInterior reach path
  have m : pc ≠ 0x40639d := by rintro rfl; exact no _ (by decide) active
  have ca : pc ≠ 0x406040 := by rintro rfl; exact no _ (by decide) active
  by_cases f : pc = 0x406127
  · subst pc
    exact ⟨free_wrapperIdentity replyRule l a.key.entry a.start a.stack c _ t pre entered ag run
      phys.only floor phys.kernel.socketAbsent phys.noExternalZombie path active.rip,_,active,by rw [req]; rfl⟩
  · rw [publicRequest,ite_eq_right m,ite_eq_right ca,ite_eq_right f] at call
    contradiction

private theorem rootWrapper {l row r} (ad : ChatRoot.Admitted l row r) : Wrapper l r.invocation := by
  obtain ⟨t,enter,run⟩ := ad.entered
  have pre := ad.pre
  intro q x path pub
  have bytes := ad.bytes
  cases site : r.site <;> rw [site] at enter pre bytes
  all_goals first
    | exact mallocWrapper pre enter run ad.agrees ad.phys ad.floor
        (ad.request.trans (by rw [site]; exact bytes rfl)) path pub
    | exact freeWrapper pre enter run ad.agrees ad.phys ad.floor (ad.request.trans (by rw [site]; rfl)) path pub

private theorem rootRsp {l row r} (ad : ChatRoot.Admitted l row r) :
    r.call.call.rsp = reg (atPrefix l r.invocation.key.entry) .rsp := by
  obtain ⟨t,enter,run⟩ := ad.entered
  have rel := running_relation ad.agrees run
  rw [ad.atEntry]
  cases site : r.site <;> rw [site] at enter
  all_goals first
    | change Thread.enterFn _ "malloc" _ _ _ = _ at enter
      rw [Thread.enterFn_of_func (show Img.image.func "malloc" = some (Img.Fn.malloc.ir Img.place_malloc) from rfl)] at enter
      cases enter
      exact congrArg (Value.get 64) (rel.boundary.at_knows 4 4 (by change (4,4) ∈ entryMap (Img.Fn.malloc.live 0); decide +kernel)).2
    | change Thread.enterFn _ "free" _ _ _ = _ at enter
      rw [Thread.enterFn_of_func (show Img.image.func "free" = some (Img.Fn.free.ir Img.place_free) from rfl)] at enter
      cases enter
      exact congrArg (Value.get 64) (rel.boundary.at_knows 4 4 (by change (4,4) ∈ entryMap (Img.Fn.free.live 0); decide +kernel)).2

private theorem rootReturns {l row q x r active z y u out}
    (body : ChatBody l row q x r active)
    (path : AllocatorInterior l Img.instrs r.invocation.key.entry r.invocation.start r.invocation.stack z y)
    (run : Running y l.tid u) (ret : ReturnThread Img.image r.invocation.stack out u) :
    r.call.call.Returns out := by
  obtain ⟨rs,log⟩ := interiorReplies path
  have post := body.native.post path log run ret
  cases site : r.site <;> rw [site] at post <;> obtain ⟨_,J,hp,_⟩ := post <;> exact hp.returns

private theorem retState {l z x stack u out i y c}
    (ag : Agrees Img.instrs.lifting x) (run : Running x l.tid u)
    (ret : ReturnThread Img.image stack out u) (abi : Call.Returns c out)
    (go : (linuxUserVM Img.image Img.instrs.knows).step x (.run i) = .next y [])
    (ex : (Ladder.trace P l.initial z).ending = .exhausted) (state : atPrefix l z = x.machine) :
    AtPC l (atPrefix l (z ++ [.run i])) c.ret ∧ reg (atPrefix l (z ++ [.run i])) .rsp = c.rsp + 8 := by
  have finish := rowPrefixNext ex (state.symm ▸ (step_next go).1)
  have atY : atPrefix l (z ++ [.run i]) = y.machine := finish.2
  have src := running_relation ag run
  let bare := {u with stack := []}
  have rel : ThreadRel Img.instrs 0 bare x.machine := by
    refine ⟨?_,src.store,src.ready,src.code⟩
    obtain ⟨e,entry,b,is,bc,pos,code,counts,lock,rip,regs,bytes,linked,_⟩ := src.boundary
    exact ⟨e,entry,b,is,bc,pos,code,counts,lock,rip,regs,bytes,linked,.nil (by simp [maskLe])⟩
  have empty : ReturnThread Img.image [] out bare := by
    obtain ⟨f,lookup,last,_,returned⟩ := ret
    exact ⟨f,lookup,last,rfl,returned⟩
  obtain ⟨_,_,step⟩ := Img.instrs.step_done rel empty.step
  obtain ⟨_,next,same,_,phys⟩ := step i
  rw [(step_next go).1] at next
  cases next
  have rip : y.machine.RIP = c.ret := by
    exact congrArg (Value.get 64) (Option.some.inj (phys.rip.symm.trans abi.1))
  have sp := physicalReturnRegisters ⟨ag,run⟩ ret go
  refine ⟨⟨⟨_,finish.1,rfl⟩,atY ▸ same.current.trans run.current,?_,atY ▸ rip⟩,?_⟩
  · rw [atY]
    obtain ⟨task,found,phase⟩ := run.user
    exact ⟨task,by simpa only [KernelData.task?,same.tasks] using found,phase⟩
  · rw [atY]
    exact (congrArg (Value.get 64) (sp 4 (by decide) (by decide)).symm).trans abi.2.1

private theorem scratchBound {l row q x r active} (body : ChatBody l row q x r active)
    (request : r.invocation.key.request = some 57) : ChatPages l q 511 := by
  have kind := body.admitted.request.symm.trans request
  have site : r.site = .scratch := by cases h : r.site <;> simp [h,ChatCallSite.request] at kind ⊢
  have legal := body.admitted.legal
  rw [site] at legal
  obtain ⟨v,p⟩ := legal
  obtain ⟨turns,rfl,gap⟩ := body.gap
  intro J ns k hist
  have seen := body.admitted.paid.pages J ns k (receiptsBeforeGap hist gap)
  rw [site] at seen
  simp [paidPageCap,ChatCallSite.fixed,chatPageCap,afterSamplerPages,show Budget.need 57 = 24 by decide] at seen ⊢
  omega

theorem push {l row H} (cut : CutState l .chat row H) : PushBody l row := by
  intro q x r active d y body pub before go
  let root := r.invocation
  let a : HeapInvocation := ⟨⟨q,root.key.request,root.key.caller⟩,x,root.stack⟩
  have wrap : Wrapper l root := @rootWrapper _ _ _ body.admitted
  obtain ⟨identity,pc⟩ := wrap body.inside pub
  have saved := identity.word _ body.admitted.live.opened.word
  have fresh : a.Live l q x := by
    refine ⟨.entryState body.inside.physical.1 body.inside.physical.2,OpenHeapCall.start pc saved,?_,?_⟩
    · intro e z path
      change (reg (atPrefix l e) .rsp).toNat ≤ (reg (atPrefix l q) .rsp).toNat
      rw [identity.rsp]
      exact body.admitted.live.bound (appendInterior body.inside path)
    · change (reg (atPrefix l q) .rsp).toNat + 8 < 2^64
      rw [identity.rsp]
      exact body.admitted.live.room
  have returned : ∀ t : InvocationReturn, t.call = a → t.First l → t.Physical l := by
    rintro ⟨call,z,w,d',v⟩ rfl first
    obtain ⟨i,u,out,rfl,run,ret⟩ := first.returned
    have inside := appendInterior body.inside first.live.inside
    obtain ⟨_,_,_,_,walk⟩ := body.walked
    have ag := (walk inside).1.environment.1
    have abi := rootReturns body inside run ret
    obtain ⟨pc,sp⟩ := retState ag run ret abi first.go inside.physical.1 inside.physical.2
    have caller := body.admitted.caller
    refine ⟨caller ▸ pc,?_,?_⟩
    · exact sp.trans (congrArg (· + 8) ((rootRsp body.admitted).trans identity.rsp.symm))
    · exact pc.rip.trans (caller.symm.trans (Epilogue.loadSaved saved).symm)
  have scratch := scratchBound body
  have newAlias : ChatAlias l root a := ⟨body.inside,rfl,rfl,rfl,identity.rsp,returned,scratch⟩
  have log := InvocationLedger.push a body.log fresh (by
    intro f mem
    rcases List.mem_cons.mp mem with rfl | old
    · exact before
    · exact (body.aliases f old).stack ▸ before) go
  refine ⟨a,rfl,rfl,fresh,returned,scratch,⟨body.admitted,body.native,body.walked,body.observe,body.physical,body.inside.step before go,log,?_,?_⟩⟩
  · intro f mem
    rcases List.mem_cons.mp mem with rfl | old
    · exact newAlias
    · exact body.aliases f old
  · obtain ⟨turns,atQ,_⟩ := body.gap
    refine ⟨turns ++ [d],by rw [atQ,List.append_assoc],?_⟩
    have path := body.inside.step before go
    rw [atQ,List.append_assoc] at path
    apply samplerGapInside (body.admitted.paid.closed.receipts.closed cut.closed) path
      body.admitted.live.bound body.admitted.live.room
    intro e lo hi pubAt
    obtain ⟨_,pathAt⟩ := samplerInteriorPrefix path lo hi
    exact (wrap pathAt pubAt).1.rsp

end PushBody

/-- Push the current physical wrapper prefix, including schedule and expiry aliases. -/
theorem pushBody {l ds H} (cut : CutState l .chat ds H)
    (here : Here Concrete.carry l .chat (atPrefix l ds)) : PushBody l ds := PushBody.push cut

end ProvableZdr.Llama2c.Parts.Heap
