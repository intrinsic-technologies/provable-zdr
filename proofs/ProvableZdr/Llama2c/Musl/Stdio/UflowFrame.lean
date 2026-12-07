import ProvableZdr.Llama2c.Musl.Stdio.UflowCall

namespace ProvableZdr.Llama2c.Musl.Stdio.Uflow
open X86 X86Proofs LinuxUser LinuxUserProofs LinuxUserProofs.VM

/-- The enclosing FILE operation keeps a live range separate from the outer
frame and the matching callback's actual kernel and user writes. -/
structure Keeps (a : Activation) (p : Ptr) (n : Nat) : Prop where
  outer : ∀ w ∈ writes a.caller (word a.caller.args 7), Apart a.caller.mem p n w.1 w.2
  inner : ∀ v m, AfterToread a.caller v m → ∀ c, Reader a.caller m c →
    ∀ w ∈ a.input.writes c, Apart c.mem p n w.1 w.2

theorem Post.boundary {a o rs} (post : Post a o rs) (ready : Ready a) :
    Memory.space o.store = Memory.space a.caller.mem ∧ NoArmedTimer o.store ∧
    ∀ p bits, p.toNat + bits/8 ≤ Memory.userLimit → Keeps a p (bits/8) →
      memLoad o.store p bits = memLoad a.caller.mem p bits := by
  obtain ⟨_,_,_,v,m,c,out,after,child,post,mem⟩ := post
  obtain ⟨pre,_⟩ := ready.child _ _ after _ child
  have res := a.input.result pre post
  have link : KeptBytes m c.mem [(slot a.caller 32,8)] := child.memory ▸ KeptBytes.store ..
  rw [mem]
  refine ⟨res.space.trans (link.space.trans after.frame.space),res.unarmed,?_⟩
  intro p bits low keep
  have away : Apart a.caller.mem p (bits/8) (slot a.caller 32) 8 := keep.outer _ (.tail _ (.head _))
  exact (res.load p bits low (keep.inner _ _ after _ child)).trans ((link.load low (by
    intro w hw; obtain rfl := List.mem_singleton.mp hw; exact Apart.of_space' after.frame.space away)).trans
    (after.frame.load low keep.outer))

end ProvableZdr.Llama2c.Musl.Stdio.Uflow
