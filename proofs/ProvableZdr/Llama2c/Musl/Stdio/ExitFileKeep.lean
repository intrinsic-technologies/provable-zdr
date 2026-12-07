import ProvableZdr.Llama2c.Musl.Stdio.ExitFileCase

namespace ProvableZdr.Llama2c.Musl.Stdio.ExitFile
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img

/-- The exit walker protects the caller's stack and FILE next links, including
a next link in a FILE whose writer updates its cursor fields. -/
def Protects (c : Call) (mode : Mode) (p : Ptr) : Prop :=
  Apart c.mem p 8 (c.rsp-8) 8 ∧
  match mode with
  | .drained => True
  | .pending first => Apart c.mem p 8 (childSlot c) 8 ∧ ∀ v a, Live c v → WriterChild c v (pushed c) (WriterCase.caller first a) →
      WriterCase.PreciseAway first a p 8

theorem Result.memory {c mode o rs} (h : Result c o rs mode) :
    Memory.space o.store=Memory.space c.mem ∧ ∀ p, p.toNat+8≤Memory.userLimit → Protects c mode p →
      memLoad o.store p 64=memLoad c.mem p 64 := by
  cases mode with
  | drained =>
    obtain ⟨_,s⟩ := h; rw [s]; refine ⟨(pushFrame c).space,?_⟩
    intro p low protect; exact memLoad_memStore_apart_kernel _ _ low protect.1
  | pending first =>
    obtain ⟨_,v,a,mid,live,child,ready,out,store⟩ := h
    have link : KeptBytes (pushed c) (WriterCase.caller first a).mem [(childSlot c,8)] := child.memory ▸ KeptBytes.store _ _ writePC
    have room := WriterCase.preciseLoad ready out
    rw [store]; refine ⟨room.1.trans (link.space.trans (pushFrame c).space),?_⟩
    intro p low prot
    obtain ⟨stack,saved,writes⟩ := prot
    apply (room.2 p 64 low (writes v a live child)).trans
    apply Eq.trans (link.load low ?_) (memLoad_memStore_apart_kernel c.mem _ low stack)
    intro w hw; obtain rfl := List.mem_singleton.mp hw; exact Apart.of_space' (pushFrame c).space saved

end ProvableZdr.Llama2c.Musl.Stdio.ExitFile
