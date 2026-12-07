import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.SamplerReturn
import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.SamplerCallerLedger

namespace ProvableZdr.Llama2c.Main.BuildTokenizerSampler
open X86Proofs X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Spec.Llama2c Composition Concrete CallLegs Mallocng ScratchDepth.Interior

/-- Any receipt ending at sampler's first RET began at the original wrapper
    or one of its timer aliases. Its incoming history has the tokenizer bound. -/
private theorem samplerReturnPages {l ds H start now x d}
    (cut : CutState l .sampler ds H) (entry : At l .sampler (atPrefix l ds))
    (root : HeapInvocation.Live l (samplerInvocation ds start) ds start)
    (reach : MallocReach.certificate.InteriorPC l ds start samplerStack)
    (identity : WrapperIdentity 0x40639d l ds start samplerStack)
    (request : ∀ {now z}, AllocatorInterior l Img.instrs ds start samplerStack now z →
      (atPrefix l now).RIP=0x40639d → reg (atPrefix l now) .rdi=reg (atPrefix l ds) .rdi)
    (inside : AllocatorInterior l Img.instrs ds start samplerStack now x) (row : ds <+: now)
    (paid : ReturnedCall l ds (now ++ [d]) (some 256000)) :
    ReceiptPagesAt l (now ++ [d]) afterSamplerPages := by
  apply receiptPagesAtReturn paid
  intro e n ret
  obtain ⟨suffix, ne, endEq⟩ := ret.interval
  have eFinish : e <+: now ++ [d] := ⟨_, endEq.symm⟩
  have eLt : e.length < (now ++ [d]).length := by
    rw [endEq, List.length_append]
    exact Nat.lt_add_of_pos_right (List.length_pos_iff.mpr ne)
  have eNow : e <+: now := List.prefix_of_prefix_length_le eFinish (List.prefix_append now [d])
    (by simpa only [List.length_append, List.length_singleton, Nat.lt_succ_iff] using eLt)
  obtain ⟨pc, atPC, code⟩ := ret.entry
  have pub : publicAt l e := ⟨pc,n,atPC,code⟩
  by_cases old : e.length < ds.length
  · have seen : OrdinaryTravel.SeenReturn l e ds :=
      cut.closed e (List.prefix_of_prefix_length_le eNow row (Nat.le_of_lt old)) old pub
    exact (seen.excludes (row.trans (List.prefix_append now [d]))
      (by have := row.length_le; simp; omega) ret).elim
  have lower := List.prefix_of_prefix_length_le row eNow (Nat.le_of_not_gt old)
  obtain ⟨z, path⟩ := samplerInteriorPrefix inside lower eNow
  rcases MallocReach.classify reach path with ⟨_,_,_,rip⟩ | away
  · have eq : pc = 0x40639d := atPC.rip.symm.trans rip
    have rdi := (request path rip).trans entry.2.1.2
    subst pc
    have nEq : n = some 256000 := by simpa [publicRequest,rdi] using code.symm
    refine ⟨nEq, ?_⟩
    obtain ⟨p,rfl⟩ := lower
    apply ReceiptPagesAt.afterGap cut.extra.2
    apply samplerGapInside cut.closed path root.bound root.room
    intro k lo hi atK
    obtain ⟨w,pre⟩ := samplerInteriorPrefix path lo hi
    rcases MallocReach.classify reach pre with ⟨_,_,_,atWrap⟩ | absent
    · exact (identity pre atWrap).rsp
    · exact (MallocReach.noPublic absent atK).elim
  · exact (MallocReach.noPublic away pub).elim

/-- Seal every visit to the exported wrapper at the same native RET and rebuild
main's cut at the successor of this physical decision. -/
theorem samplerFirstReturn {l ds H start t now x u out rs i y args}
    (cut : CutState l .sampler ds H) (entry : At l .sampler (atPrefix l ds))
    (root : HeapInvocation.Live l (samplerInvocation ds start) ds start)
    (entered : Thread.enterFn Img.image "malloc" args start.machine.external samplerStack=some t)
    (agree : Agrees Img.instrs.lifting start) (running : Running start l.tid t) (only : OnlyTask start.machine l.tid)
    (reach : MallocReach.certificate.InteriorPC l ds start samplerStack)
    (identity : WrapperIdentity 0x40639d l ds start samplerStack)
    (request : ∀ {now z}, AllocatorInterior l Img.instrs ds start samplerStack now z →
      (atPrefix l now).RIP=0x40639d → reg (atPrefix l now) .rdi=reg (atPrefix l ds) .rdi)
    (inside : AllocatorInterior l Img.instrs ds start samplerStack now x)
    (safe : Safe l.initial x.machine l.tid l.ports) (pipes : PipeFrame l x.machine)
    (source : AtThread l.tid x u) (ret : ReturnThread Img.image samplerStack out u)
    (post : (mallocSpec (HeapReply (some l.tid))).post (samplerMappedCall l H (atPrefix l ds)) out rs)
    (go : (linuxUserVM Img.image Img.instrs.knows).step x (.run i)=.next y [])
    (target : AtThread l.tid y (LegPlans.Site.sampler.back out [])) :
    RowStop l .sampler (atPrefix l ds) y.machine ∧ SiteBoundary l .samplerBack (now++[.run i]) := by
  obtain ⟨live,active,ledger,same⟩ := samplerLedgerInside entry root reach identity request inside
  have outside := samplerOutsideAtRet (i:=i) entered agree running only reach identity inside source.running ret
  have returning : AllocatorRetDecision l samplerStack x (.run i) := ⟨i,u,out,rfl,source.running,ret⟩
  let ticket : InvocationReturn := ⟨samplerInvocation ds start,now,x,.run i,y⟩
  have first : ticket.First l := ⟨live,returning,go⟩
  have physical := physicalReturnRegisters source ret go
  have finish := rowPrefixNext inside.physical.1 (inside.physical.2.symm ▸ (step_next go).1)
  obtain ⟨safe',pipe'⟩ := samplerRetFrames entry source target (ret.step.trans (samplerGuardedRet cut.extra.1 entry post))
    post safe pipes
  obtain ⟨J,result⟩ := samplerReturn cut entry finish.1 finish.2 target.agrees target.running physical post safe' pipe'
    (fun pc popped => by
      have paid := first.receipt ⟨pc,popped⟩
      exact ⟨paid,samplerFinishLedger ledger same outside returning go pc popped,
        samplerReturnPages cut entry root reach identity request inside live.opened.span paid⟩)
  have endState : atPrefix l (now++[.run i])=y.machine := finish.2
  exact ⟨result.back cut finish.1 endState pipe',result.boundary cut finish.1 (endState ▸ pipe')⟩

end ProvableZdr.Llama2c.Main.BuildTokenizerSampler
