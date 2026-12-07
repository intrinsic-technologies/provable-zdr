import ProvableZdr.Llama2c.RunState.Machine.Aliases
import ProvableZdr.Llama2c.RunState.Machine.EntryIdentity

namespace ProvableZdr.Llama2c.RunState.Machine
open X86Proofs X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM Composition Composition.Concrete Composition.CallLegs
open Mallocng.ScratchDepth.Interior

private theorem appendInterior {l start root now x later y stack}
    (front : AllocatorInterior l Img.instrs start root stack now x)
    (tail : AllocatorInterior l Img.instrs now x stack later y) :
    AllocatorInterior l Img.instrs start root stack later y := by
  induction tail with
  | entryState => exact front
  | step _ before go ih => exact ih.step before go

/-- The same machine entry may appear at many exhausted prefixes. Each alias
    gets a fresh key and keeps the original bound on all subsequent stack pointers. -/
theorem aliasLiveAt {l root now x} (initial : HeapInvocation.Live l root root.key.entry root.start)
    (walk : AllocatorInterior l Img.instrs root.key.entry root.start root.stack now x)
    (idle : WrapperEntry l root.key.entry now)
    (admitted : ∃ pc, AtPC l (atPrefix l now) pc ∧ publicRequest (atPrefix l now) pc=some root.key.request) :
    let alias_ : HeapInvocation := ⟨⟨now,root.key.request,root.key.caller⟩,x,root.stack⟩
    alias_.Live l now x ∧ SameCaller l root alias_ := by
  intro alias_
  have fresh : OpenHeapCall l alias_.key now :=
    OpenHeapCall.start admitted (idle.word _ initial.opened.word)
  refine ⟨⟨.entryState walk.physical.1 walk.physical.2,fresh,?_,idle.rsp ▸ initial.room⟩,
    SameCaller.ofTimers rfl rfl idle.rsp idle.timers⟩
  intro later z rest
  change (reg (atPrefix l later) .rsp).toNat ≤ (reg (atPrefix l now) .rsp).toNat
  rw [idle.rsp]
  exact initial.bound (appendInterior walk rest)

/-- Scan one nested malloc from its first recorded turn up to its native RET.
    Ordinary instructions, raw replies and timer/schedule stutters leave every
    enclosing field call open. Every new wrapper alias is indexed individually. -/
theorem scanAliases {l row root seed seedVM now x enclosing pending firstAliases}
    (initial : HeapInvocation.Live l root root.key.entry root.start)
    (entryToSeed : AllocatorInterior l Img.instrs root.key.entry root.start root.stack seed seedVM)
    (inside : AllocatorInterior l Img.instrs seed seedVM root.stack now x)
    (first : InvocationLedger l row seed seedVM ((firstAliases++[root])++enclosing) pending)
    (matchFirst : ∀ a∈firstAliases, SameCaller l root a)
    (classify : ∀ {p z}, AllocatorInterior l Img.instrs root.key.entry root.start root.stack p z →
      (¬OrdinaryTravel.HeapEntry l p) ∨ WrapperEntry l root.key.entry p ∧
        ∃ pc, AtPC l (atPrefix l p) pc ∧ publicRequest (atPrefix l p) pc=some root.key.request)
    (outer : ∀ {p z d y}, AllocatorInterior l Img.instrs root.key.entry root.start root.stack p z →
      (linuxUserVM Img.image Img.instrs.knows).step z d=.next y [] →
      ∀ a∈enclosing, ¬AllocatorRetDecision l a.stack z d) :
    ∃ aliases, InvocationLedger l row now x ((aliases++[root])++enclosing) pending ∧
      ∀ a∈aliases, SameCaller l root a := by
  induction inside with
  | entryState => exact ⟨firstAliases,first,matchFirst⟩
  | @step p z y d source before go ih =>
    obtain ⟨aliases,ledger,same⟩ := ih
    have walked := appendInterior entryToSeed source
    have older : ∀ a∈(aliases++[root])++enclosing, ¬AllocatorRetDecision l a.stack z d := by
      intro a ha
      rcases List.mem_append.mp ha with group | base
      · rcases List.mem_append.mp group with aliased | self
        · exact (same a aliased).stack ▸ before
        · exact List.mem_singleton.mp self ▸ before
      · exact outer walked go a base
    rcases classify walked with away|⟨idle,admitted⟩
    · have outside : OrdinaryTravel.NoEntry l p (p++[d]) := by
        intro q pq qb len
        have eqn : p=q := pq.eq_of_length_le (by simp only [List.length_append,List.length_singleton] at len;omega)
        exact eqn ▸ away
      exact ⟨aliases,ledger.ordinary outside older go,same⟩
    · let a : HeapInvocation := ⟨⟨p,root.key.request,root.key.caller⟩,z,root.stack⟩
      obtain ⟨fresh,match_⟩ := aliasLiveAt initial walked idle admitted
      have next := ledger.push a fresh (by
        intro k hk
        rcases List.mem_cons.mp hk with rfl|prior
        · exact before
        · exact older k prior) go
      refine ⟨a::aliases,next,?_⟩
      intro j hj
      rcases List.mem_cons.mp hj with rfl|member
      · exact match_
      · exact same j member

end ProvableZdr.Llama2c.RunState.Machine
