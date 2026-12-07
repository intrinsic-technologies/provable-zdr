import ProvableZdr.Llama2c.Free.TransformerPlan

namespace ProvableZdr.Llama2c.Free.Transformer
open X86 X86.Machine X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Mallocng

private theorem postHeap {p : Plan} {H : HeapState} {a : Action} {c : a.spec.Ctx} {o rs v m w z}
    (fields : Fields p a v m) (skip : ¬a.Skip v m) (tested : Action.Tested a v m w) (args : Action.Called a w m z)
    (same : a.caller c=⟨z,a.pushed w m⟩) (env : sameHeap p H a c) (post : a.spec.post c o rs) :
    ∃ H', H'.allocs=balance p a H.allocs ∧ heapEffect H a c o H' := by
  cases a with
  | mapping | fd => exact ⟨H,rfl,rfl⟩
  | classifier =>
    obtain ⟨_,H',heap,removed,kept⟩ := post
    have earlier : c.H=H := env.1
    have val : word c.call.args 7=p.classifier := by
      change c.call=_ at same
      rw [same]; exact args.ptr.trans (tested.value.trans fields.value)
    have separate : ¬p.omit .classifier := mt fields.skips.mpr skip
    exact ⟨H',by simpa only [balance,ite_eq_right separate,earlier,val] using removed,heap,removed,kept⟩

/-- The three optional calls propagate their actual replies and heap effect.
    No condition is imposed on the return value of munmap or close. -/
theorem advance {K : Knows} {L : Lifting Img.image K} {p : Plan} {a : Action} {α : Type}
    (obs : KernelState → Decision → List α) (base : List α) (Q : List α → Thread KernelData → Prop)
    (s : Frames) (n : Nat) {v m H prior} (at_ : OptionalAt p a v m H prior) (cur : CallsTaskEntry m p.tid)
    (next : ∀ w k H' rs, p.holds (a.label+2) w k H' (prior++rs) → H'.allocs=balance p a H.allocs →
      Observed p a rs → SafeLog rs → CallsTaskEntry k p.tid →
      CallsSegment L p.tid obs Q n (base++callsObserved obs (prior++rs)) (Owner.transformer.block (a.label+2) w k s)) :
    CallsSegment L p.tid obs Q (a.cost n) (base++callsObserved obs prior) (Owner.transformer.block a.label v m s) := by
  apply Action.game obs (base++callsObserved obs prior) Q a v m s n at_.room cur
  · intro w tested skip
    have balance' : H.allocs=balance p a H.allocs := by
      cases a with
      | classifier => simp only [balance,ite_eq_left (at_.fields.skips.mp skip)]
      | mapping | fd => rfl
    have seg := next w m H [] (by simpa only [List.append_nil] using at_.skip w tested skip) balance'
      ⟨v,m,at_.fields,.skipped skip⟩ (by intro _ h; contradiction) cur
    simpa only [List.append_nil] using seg
  · intro w tested go
    obtain ⟨wr,rd,admits⟩ := at_.use w tested go
    refine ⟨wr,rd,?_⟩
    intro z args
    obtain ⟨c,same,env,pre,after⟩ := admits z args
    refine ⟨c,same,pre,?_⟩
    intro o rs post now
    obtain ⟨H',live,effect⟩ := postHeap at_.fields go tested args same env post
    obtain ⟨safe,held⟩ := after o rs post
    have seg := next o.values o.store H' rs (held H' effect) live
      ⟨v,m,at_.fields,.returned go tested args same post⟩ safe now
    simpa only [callsObserved,List.flatMap_append,List.append_assoc] using seg

end ProvableZdr.Llama2c.Free.Transformer
