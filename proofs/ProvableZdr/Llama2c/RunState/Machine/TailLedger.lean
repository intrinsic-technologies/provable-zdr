import ProvableZdr.Llama2c.RunState.Machine.NestedScan
import ProvableZdr.Llama2c.RunState.Machine.OpenEntries

namespace ProvableZdr.Llama2c.RunState.Machine
open X86Proofs X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM
open Img Spec Composition Composition.Concrete Composition.CallLegs Mallocng ScratchDepth.Interior

/-- After the inner pop, the only outstanding public entries are the outer
    calloc and its aliases. Their original allowances are retained until its RET. -/
structure TailLedger (l : Launch) (f : Field) (row : List Decision) (root : HeapInvocation)
    (aliases : List HeapInvocation) (now : List Decision) (x : LinuxUserProofs.VM.State image) : Prop where
  tail : AfterMalloc.After l.tid root.stack x
  ledger : InvocationLedger l row now x (aliases++[root]) []
  matching : ∀ a∈aliases, SameCaller l root a
  keys : ∀ a∈aliases++[root], FieldKey l f a

private theorem TailLedger.noEntry {l f row root aliases now x} (h : TailLedger l f row root aliases now x)
    (ag : Agrees instrs.lifting x) (loc : CallocReach.certificate.Location l.tid root.stack x)
    (state : atPrefix l now=x.machine) (d : Decision) : OrdinaryTravel.NoEntry l now (now++[d]) := by
  have normal := AfterMalloc.ordinary h.tail ag loc state
  simp only [Llama2c.Main.BuildTokenizerSampler.MallocReach.ordinaryPC,Bool.and_eq_true,bne_iff_ne] at normal
  intro p lo hi len
  obtain rfl := lo.eq_of_length_le (by simp only [List.length_append,List.length_singleton] at len; omega)
  rintro ⟨pc,n,at_,req⟩
  rw [←at_.rip] at req
  change publicRequest _ (atPrefix l now).RIP=some n at req
  unfold publicRequest at req
  rw [ite_eq_right normal.1.1.1,ite_eq_right normal.1.1.2,ite_eq_right normal.1.2] at req
  contradiction

theorem TailLedger.next {l f row root aliases now x y d}
    (h : TailLedger l f row root aliases now x)
    (walk : Walked l root.key.entry root.start root.stack)
    (locations : CallocReach.certificate.InteriorPC l root.key.entry root.start root.stack)
    (before : ¬AllocatorRetDecision l root.stack x d)
    (go : (linuxUserVM image instrs.knows).step x d=.next y []) :
    TailLedger l f row root aliases (now++[d]) y := by
  have inside := (h.ledger.live root (List.mem_append_right _ (List.mem_singleton_self _))).inside
  obtain ⟨i,tid,stack,_,states⟩ := walk
  have ordinary := h.noEntry (states inside).1.environment.1 (locations inside).1 inside.physical.2 d
  have state := (states inside).1
  have prior : ∀ a∈aliases++[root], ¬AllocatorRetDecision l a.stack x d := by
    intro a member
    rcases List.mem_append.mp member with old|self
    · exact (h.matching a old).stack ▸ before
    · exact List.mem_singleton.mp self ▸ before
  have tail := h.tail
  rw [←tid,←stack] at tail
  have next := tail.step state (by
    intro input u o eqn active ret
    exact before ⟨input,u,o,eqn,tid ▸ active,stack ▸ ret⟩) go
  exact ⟨tid ▸ stack ▸ next,h.ledger.ordinary ordinary prior go,h.matching,h.keys⟩

/-- Sealing the outer RET delivers a ledger with no open invocations. Any
    alternative receipts ending there pay once, even after the inner malloc returned. -/
theorem TailLedger.close {l f row root aliases now x y d}
    (h : TailLedger l f row root aliases now x) (closed : OrdinaryTravel.OutsideHeap l row)
    (locations : CallocReach.certificate.InteriorPC l root.key.entry root.start root.stack)
    (ag : Agrees instrs.lifting x) (size : root.key.request=some f.bytes)
    (ret : AllocatorRetDecision l root.stack x d)
    (go : (linuxUserVM image instrs.knows).step x d=.next y [])
    (physical : (atDecision now x d y root).Physical l) :
    let last := now++[d]
    InvocationLedger l row last y [] [] ∧ ReturnedCall l root.key.entry last (some f.bytes) ∧
      EveryReceipt l last (allowanceBefore f+Budget.need f.bytes) := by
  intro last
  have inside := (h.ledger.live root (List.mem_append_right _ (List.mem_singleton_self _))).inside
  have ordinary := h.noEntry ag (locations inside).1 inside.physical.2 d
  have prior : InvocationLedger l row now x ((aliases++[root])++[]) [] := by simpa using h.ledger
  obtain ⟨paid,clear⟩ := (aliasesAtRet prior h.matching ordinary ret (by simp) go physical).seal physical
  have charged : ReturnedCall l root.key.entry last (some f.bytes) := size ▸ paid
  refine ⟨clear,charged,chargeAtFirstReturn f (h.ledger.log (by simp)) closed ?_ charged ?_⟩
  · exact ordinary now (List.prefix_refl _) (List.prefix_append _ _) (by simp)
  · intro key member
    obtain ⟨a,at_,rfl⟩ := List.mem_map.mp member
    exact h.keys a at_

end ProvableZdr.Llama2c.RunState.Machine
