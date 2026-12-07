import ProvableZdr.Llama2c.RunState.Machine.FrontAccount
import ProvableZdr.Llama2c.RunState.Machine.NestedScan
import ProvableZdr.Llama2c.RunState.Machine.OpenEntries

namespace ProvableZdr.Llama2c.RunState.Machine
open X86Proofs X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Img Spec Composition Composition.Concrete Composition.CallLegs Mallocng ScratchDepth.Interior

inductive OuterLog (l : Launch) (f : Field) (row : List Decision) (root : HeapInvocation) :
    List Decision → LinuxUserProofs.VM.State image → Prop where
  | start (initial : InvocationLedger l row root.key.entry root.start [] []) : OuterLog l f row root root.key.entry root.start
  | pushed {now x} (aliases : List HeapInvocation)
      (ledger : InvocationLedger l row now x (aliases++[root]) [])
      (matching : ∀ a∈aliases, SameCaller l root a)
      (keys : ∀ a∈aliases++[root], FieldKey l f a) : OuterLog l f row root now x

/-- The source of each decision determines whether this adds a new public
    calloc entry or preserves the open calls through an ordinary turn. -/
theorem OuterLog.next {l f row root now x d y}
    (old : OuterLog l f row root now x) (initial : HeapInvocation.Live l root root.key.entry root.start)
    (size : root.key.request=some f.bytes)
    (inside : AllocatorInterior l instrs root.key.entry root.start root.stack now x)
    (before : ¬AllocatorRetDecision l root.stack x d)
    (go : (linuxUserVM image instrs.knows).step x d=.next y [])
    (every : EveryReceipt l now (allowanceBefore f))
    (site : (¬OrdinaryTravel.HeapEntry l now) ∨ WrapperEntry l root.key.entry now ∧
      ∃ pc, AtPC l (atPrefix l now) pc ∧ publicRequest (atPrefix l now) pc=some root.key.request) :
    OuterLog l f row root (now++[d]) y := by
  cases old with
  | start startLog =>
    have after_ := startLog.push root initial (by simpa using before) go
    apply OuterLog.pushed [] after_ (by simp)
    intro a member
    obtain rfl : a=root := by simpa using member
    exact ⟨every,size ▸ initial.opened.admitted⟩
  | pushed aliases ledger same keys =>
    have prior : ∀ a∈aliases++[root], ¬AllocatorRetDecision l a.stack x d := by
      intro a member
      rcases List.mem_append.mp member with alias | self
      · exact (same a alias).stack ▸ before
      · exact List.mem_singleton.mp self ▸ before
    rcases site with plain | ⟨stamp,admitted⟩
    · apply OuterLog.pushed aliases (ledger.ordinary ?_ prior go) same keys
      intro e low hi less
      have eqn : now=e := low.eq_of_length_le (by simp only [List.length_append,List.length_singleton] at less; omega)
      exact eqn ▸ plain
    · let a : HeapInvocation := ⟨⟨now,root.key.request,root.key.caller⟩,x,root.stack⟩
      obtain ⟨fresh,match_⟩ := aliasLiveAt initial inside stamp admitted
      have extended := ledger.push a fresh (by
        intro b member
        rcases List.mem_cons.mp member with rfl|other
        · exact before
        · exact prior b other) go
      apply OuterLog.pushed (a::aliases) extended
      · intro b member
        rcases List.mem_cons.mp member with rfl|other
        · exact match_
        · exact same b other
      · intro b member
        rcases List.mem_cons.mp member with rfl|other
        · exact ⟨every,size ▸ admitted⟩
        · exact keys b other

end ProvableZdr.Llama2c.RunState.Machine
