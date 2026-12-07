import ProvableZdr.Llama2c.MapWeights.ScopeWith
import ProvableZdr.Llama2c.MapWeights.RankedSites
import ProvableZdr.Llama2c.MapWeights.AllocatorSuffixRank
import ProvableZdr.Llama2c.MapWeights.ExpiryTransport
import ProvableZdr.Llama2c.MapWeights.Scope

namespace ProvableZdr.Llama2c.MapWeights
open X86Proofs X86Proofs.CFG X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Spec Spec.Llama2c Composition Concrete CallLegs Llama2c.Main.BuildTokenizerSampler Llama2c.Main.Cleanup Mallocng ScratchDepth Interior Img

/-- The native return starts both proofs at the same physical RET successor. -/
def RankedRet {l : Launch} (entry : List Decision) (start : State image) (stack : List (Frame KernelData))
    (c : HeapCall) (stop : KernelState → Prop) (b : Nat) : Prop :=
  ∀ {q x rs t o}, AllocatorInterior l instrs entry start stack q x → NativeReplies l entry q rs →
    Agrees instrs.lifting x → Running x l.tid t → ReturnThread image stack o t →
    (mallocTightSpec 720 replyRule).post c o rs → ∃ v, Thread.ret image stack o = .next v ∧ ∀ i y,
      (linuxUserVM image instrs.knows).step x (.run i) = .next y [] → Agrees instrs.lifting y →
      Running y l.tid v → OnlyTask y.machine l.tid →
      RankedSites l stop (q++[.run i]) y b ∧ armedCount y.machine.external ≤ armedCount l.initial.external

/-- The ordinary rank of a mapper malloc includes the remaining native rank
    and an allowance for the timers at its return. -/
noncomputable def rankedMallocCost (l : Launch) : Nat :=
  armedCount l.initial.external + (callsBudget image "malloc" (mallocTightSpec 720 replyRule) 0+1)

private theorem interiorArmed {l start entry stack stop b}
    (root : MapperRank l stop start.machine b)
    (outside : ∀ {q z}, AllocatorInterior l instrs entry start stack q z → ¬stop z.machine)
    {now x} (inside : AllocatorInterior l instrs entry start stack now x) :
    armedCount x.machine.external ≤ armedCount start.machine.external := by
  obtain ⟨inv,n,live,_⟩ := root
  suffices (∃ j, inv.live x.machine j) ∧ armedCount x.machine.external ≤ armedCount start.machine.external from this.2
  induction inside with
  | entryState => exact ⟨⟨n,live⟩,Nat.le_refl _⟩
  | @step q z y d at_ _ moved ih =>
    obtain ⟨⟨j,atRank⟩,bound⟩ := ih
    have go := (step_next moved).1
    by_cases trig : ∃ f a, d = .trigger f a
    · obtain ⟨f,a,rfl⟩ := trig
      rcases engine_trigger_every P z.machine f a with rej | ⟨_,_,_,_,_,_,_,fired,spent⟩
      · rw [rej] at go; contradiction
      rw [go] at fired
      injection fired with same
      have used : armedCount y.machine.external+1 = armedCount z.machine.external := by rw [same]; exact spent
      exact ⟨⟨j,inv.expiry atRank go⟩,by omega⟩
    have ordinary := fun f a e => trig ⟨f,a,e⟩
    rcases inv.turn atRank with done_ | ⟨_,_,next⟩
    · exact (outside at_ done_).elim
    have nextState := next d ordinary
      (by cases d <;> first | trivial | exact (engine_externalPipeEnd_ne_next go).elim)
    split at nextState
    · rw [go] at nextState; contradiction
    · simp only [Step,go,Ladder.exitStatus?,List.findSome?_nil,Option.isSome_none,Bool.false_eq_true,ite_false] at nextState
      obtain ⟨j',nextLive,_⟩ := nextState.2.2.2
      exact ⟨⟨j',nextLive⟩,Nat.le_trans (inv.count atRank ordinary go) bound⟩

/-- Use the already ranked caller suffix at the actual RET, including after
    an accepted expiry. The site induction retains the exact decision history. -/
theorem Allocation.scopedMallocWith {l entry start s a c w t row b}
    (pre : (mallocSpec replyRule).pre c w start.machine.external)
    (enter : Thread.enterFn image "malloc" w start.machine.external (Allocation.frames a s) = some t)
    (ag : Agrees instrs.lifting start) (run : Running start l.tid t) (only : OnlyTask start.machine l.tid)
    (floor : 0x401100 ≤ (reg start.machine .rsp).toNat)
    (sockets : ∀ id, start.machine.external.socket? id = none) (zombies : NoExternalZombie start.machine.external)
    (ex : (Ladder.trace P l.initial entry).ending = .exhausted) (state : atPrefix l entry = start.machine)
    (timers₀ : armedCount start.machine.external ≤ armedCount l.initial.external)
    (physical : ∀ {now x}, AllocatorInterior l instrs entry start (a.frames s) now x →
      Safe l.initial x.machine l.tid l.ports)
    (sites : ∀ {now x}, AllocatorInterior l instrs entry start (a.frames s) now x → SiteFacts l now)
    (next : RankedRet (l:=l) entry start (a.frames s) c (RowStop l .weights row) b) :
    RankedSites l (RowStop l .weights row) entry start (b + rankedMallocCost l) := by
  let stop := RowStop l .weights row
  let S := mallocTightSpec 720 replyRule
  let st := a.frames s
  let timers := armedCount l.initial.external
  let reserve := b+2*timers
  let I := AllocatorInterior l instrs entry start st
  obtain ⟨walk,ranked,rank₀⟩ := mallocRankAtEntry replyRule l entry start st c w t pre enter ag run only floor sockets zombies
  have forms := malloc_observedInteriorFacts replyRule l entry start st c w t pre enter ag run only floor sockets zombies
  have rankAt {now x n rs} (inside : I now x) (replies : NativeReplies l entry now rs)
      (rank : AllocatorRank l S c st n rs x) : MapperRank l stop x.machine (b+timers+n) := by
    apply mallocInteriorSuffixRank (I:=I) walk forms.observed ranked (fun path _ => physical path)
      (fun _ _ _ post => post) _ inside inside replies rank
    intro q z acc u out path _ log agree runs ret post
    obtain ⟨v,pop,back⟩ := next path log agree runs ret post
    refine ⟨v,pop,?_⟩
    intro i y go agrees runs alone
    obtain ⟨suffix,cap⟩ := back i y go agrees runs alone
    exact ⟨suffix.rank,cap⟩
  have excluded : mapperMallocPC.InteriorPC l entry start st := malloc_interiorPC mapperMallocPC (by decide) replyRule l entry start st c w t pre enter ag run only floor sockets zombies
  have startAt : I entry start := .entryState ex state
  have ranked₀ := rankAt startAt .start rank₀
  have capAt {q z} (path : I q z) : armedCount z.machine.external ≤ timers :=
    Nat.le_trans (interiorArmed ranked₀ (fun path done_ => outsideWeightsBack excluded path done_.1) path) timers₀
  have scope : ScopeWithResources l S c entry start st .weightsBack stop reserve I := by
    refine {
      safe := fun path => physical path
      keep := fun _ _ _ _ path => path
      observe := fun path go => freeObserved walk forms.observed path go
      sites := fun path _ => sites path
      boundary := fun path _ done_ => (outsideWeightsBack excluded path done_.1).elim
      ranked := ranked
      returns := fun _ _ h => h.elim
      resume := ?_
      externalStep := ?_
      reads := fun path => freeReads walk path
      calls := fun path => freeCalls walk path }
    · intro now x n acc d path _ log rank ext
      obtain ⟨noneLeft,noSock⟩ := freeExternal walk path
      cases d with
      | network id ev => exact .inl (engine_network_absent id ev (noSock id))
      | reapExternal pid => exact .inl (engine_reap_noExternalZombie pid noneLeft)
      | trigger f a =>
        have agreed : Agrees instrs.lifting x := by
          cases rank with
          | running h _ _ _ => exact h
          | pending _ call _ _ => exact call.agrees
        rcases agreed.trigger_every f a with rej | ⟨_,_,_,_,_,_,_,fired,_⟩
        · exact .inl (step_reject.mp rej)
        obtain ⟨inside', log', rank'⟩ := allocatorExpiryTransport path log rank ranked fired
        obtain ⟨inv,k,held,le⟩ := rankAt inside' log' rank'
        have cap := capAt inside'
        exact .inr ⟨f,a,_,rfl,fired,⟨inv,k,held,by dsimp [reserve,timers] at *; omega⟩,inside',log',rank'⟩
      | _ => contradiction
    · intro now x acc u o path _ log agree runs ret post
      obtain ⟨v,pop,back⟩ := next path log agree runs ret post
      refine ⟨v,pop,?_⟩
      intro i y _ go agrees runs alone
      obtain ⟨suffix,cap⟩ := back i y go agrees runs alone
      exact ⟨suffix.indexed.game.weaken (by dsimp [reserve,timers]; omega),suffix.sites⟩
  have indexed := AllocatorScope.toCutWith scope startAt startAt .start rank₀
  exact ⟨by simpa only [rankedMallocCost,Nat.add_assoc] using ranked₀,indexed.sites⟩

end ProvableZdr.Llama2c.MapWeights
