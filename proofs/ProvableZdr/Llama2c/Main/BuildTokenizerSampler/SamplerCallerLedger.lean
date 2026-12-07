import ProvableZdr.Llama2c.Main.BuildTokenizerSampler.SamplerInteriorSites

namespace ProvableZdr.Llama2c.Main.BuildTokenizerSampler
open X86Proofs X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM Spec Composition Concrete CallLegs Mallocng
open ScratchDepth.Interior

/-- In one decision the half-open source interval contains exactly its first prefix. -/
private theorem singletonOutside {l now d} (absent : ¬publicAt l now) :
    OrdinaryTravel.NoEntry l now (now++[d]) := by
  intro ds ancient _ length
  simp only [List.length_append,List.length_singleton] at length
  obtain rfl := ancient.eq_of_length_le (by omega)
  exact absent

/-- The root is tracked before its first decision, and each encounter with the
wrapper opens an exact-prefix ticket. All active tickets share the main caller. -/
theorem samplerLedgerInside {l ds start now x}
    (entry : At l .sampler (atPrefix l ds))
    (root : HeapInvocation.Live l (samplerInvocation ds start) ds start)
    (reach : MallocReach.certificate.InteriorPC l ds start samplerStack)
    (identity : WrapperIdentity 0x40639d l ds start samplerStack)
    (request : ∀ {now y}, AllocatorInterior l Img.instrs ds start samplerStack now y →
      (atPrefix l now).RIP=0x40639d → reg (atPrefix l now) .rdi=reg (atPrefix l ds) .rdi)
    (inside : AllocatorInterior l Img.instrs ds start samplerStack now x) :
    (samplerInvocation ds start).Live l now x ∧
    ∃ active, InvocationLedger l ds now x active [] ∧ ∀ a∈active, SameSamplerCaller l ds a := by
  induction inside with
  | entryState _ _ => exact ⟨root,[],InvocationLedger.start,by simp⟩
  | @step now x y d interior before go ih =>
    obtain ⟨rootNow,active,ledger,same⟩ := ih
    refine ⟨rootNow.step before go,?_⟩
    have noRet (a) (mem : a∈active) : ¬AllocatorRetDecision l a.stack x d :=
      (same a mem).stack ▸ before
    rcases MallocReach.classify reach interior with ⟨t,run,_,rip⟩|away
    · have atPC : AtPC l (atPrefix l now) 0x40639d :=
        ⟨⟨now,interior.physical.1,rfl⟩,interior.physical.2 ▸ run.current,interior.physical.2 ▸ run.user,rip⟩
      let a := samplerInvocation now x
      have wrapper := identity interior rip
      have word := wrapper.word 0x401240 entry.2.1.1
      have size : reg (atPrefix l now) .rdi=256000 := (request interior rip).trans entry.2.1.2
      have opened : OpenHeapCall l (samplerKey now) now := by
        apply OpenHeapCall.start _ word
        exact ⟨0x40639d,atPC,by simp [samplerKey,publicRequest,size]⟩
      have sameWord : memLoad (atPrefix l now).external (reg (atPrefix l now) .rsp) 64 =
          memLoad (atPrefix l ds).external (reg (atPrefix l ds) .rsp) 64 := by
        rw [wrapper.rsp]
        have bytes := congrArg (fun k => memLoad k (reg (atPrefix l ds) .rsp) 64) (timers_rest wrapper.timers)
        exact bytes
      have caller : SameSamplerCaller l ds a := ⟨rfl,rfl,wrapper.rsp,sameWord⟩
      have fresh := samplerLiveAgain opened interior root.bound wrapper.rsp root.room
      refine ⟨a::active,InvocationLedger.push a ledger fresh ?_ go,?_⟩
      · intro k mem
        rcases List.mem_cons.mp mem with rfl|older
        · exact before
        · exact noRet k older
      · intro k mem
        rcases List.mem_cons.mp mem with rfl|older
        · exact caller
        · exact same k older
    · exact ⟨active,ledger.ordinary (singletonOutside (MallocReach.noPublic away)) noRet go,same⟩

/-- A native RET cannot be the wrapper's first instruction, whose lifted
terminator is a branch directly to __libc_malloc_impl. -/
theorem samplerOutsideAtRet {l ds start now x t u out i args}
    (entered : Thread.enterFn Img.image "malloc" args start.machine.external samplerStack=some t)
    (ag : Agrees Img.instrs.lifting start) (run : Running start l.tid t) (only : OnlyTask start.machine l.tid)
    (reach : MallocReach.certificate.InteriorPC l ds start samplerStack)
    (identity : WrapperIdentity 0x40639d l ds start samplerStack)
    (walk : AllocatorInterior l Img.instrs ds start samplerStack now x)
    (active : Running x l.tid u) (ret : ReturnThread Img.image samplerStack out u) :
    OrdinaryTravel.NoEntry l now (now++[.run i]) := by
  apply singletonOutside
  rcases MallocReach.classify reach walk with ⟨_,_,_,rip⟩|away
  · have still := (wrapperBeforeRun walk ag run only (identity walk rip).history).2
    obtain rfl := active.thread_eq still
    rw [Thread.enterFn_of_func (show Img.image.func "malloc"=some (Img.Fn.malloc.ir Img.place_malloc) from rfl)] at entered
    cases entered
    obtain ⟨_,_,_,_,last⟩ := ret
    exact nomatch last
  · exact MallocReach.noPublic away

end ProvableZdr.Llama2c.Main.BuildTokenizerSampler
