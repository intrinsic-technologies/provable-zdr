import ProvableZdr.Llama2c.Musl.Stdio.FgetsFrame
import ProvableZdr.Llama2c.Calls.Segments

namespace ProvableZdr.Llama2c.Musl.Stdio.Fgets
open X86 X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM Img

/-- Compose a single refill with the bounded, syscall-free part of fgets
after the read. The continuation receives the actual machine output and
trace, including the guard for the instruction at 0x408786. -/
theorem singleRefill (S : CallsSpec true) (n : Nat)
    (atEntry : ∀ a v m, S.pre a v m → ∃ (c : Call) (op : Uflow.Input), c.Holds v m ∧ Entry c ∧
      ∀ inner, Child c inner → inner.args[22] = c.args[22] → Uflow.Ready ⟨inner,op⟩ ∧ ∀ out rs, Uflow.Post ⟨inner,op⟩ out rs →
        ∃ final, ExecWithin image n (block 29 Fn.fgets.b29 out.values out.store) final ∧ S.post a final rs) :
    ∀ limit, CallsBudgetAt image "fgets" S limit (25+(115+(n+1))) := by
  intro limit a v k _ hp s
  obtain ⟨c,op,⟨rfl,rfl⟩,entry,h⟩ := atEntry a v k hp
  obtain ⟨base,inner,sub,entry₀,child,entered₀,path⟩ := toUflow c entry []
  obtain ⟨t,u,enter,inside,⟨j,size,steps⟩,df⟩ := Direction.nestedPrefix (by decide) entry₀ entered₀ path s
  change Thread.enterFn image "__uflow" inner.args inner.mem (frames s) = some u at inside
  obtain ⟨ready,after⟩ := h inner child df
  obtain ⟨u',inside',run⟩ := Uflow.budget 0 ⟨inner,op⟩ inner.args inner.mem (Nat.le_refl 0) ⟨⟨rfl,rfl⟩,ready⟩ (frames s)
  rw [inside] at inside'; cases inside'
  obtain ⟨back,eq⟩ := (called_frame c).eq
  have mem : inner.mem = {c.mem with backing := back} := child.mem.trans eq
  refine ⟨t,enter,?_⟩
  intro K L tid current alone α obs acc
  have nested : CallsTaskEntry inner.mem tid := (show CallsTaskEntry c.mem tid from ⟨current,alone⟩).of_tasks
    (by rw [mem]) (by rw [mem])
  have store := enterFn_store (Thread.Outcome.ofOption_eq_next.mpr inside)
  have tail : CallsSegment L tid obs (CallsEnd (K:=K) image S a s tid obs acc) (115+(n+1)) acc u := by
    apply Calls.resumeOrStop (run K L tid nested.current nested.alone α obs acc) (store ▸ nested)
    · intro out rs post _
      have tag := post.1.1.trans (congrArg (fun r : Ptr => some (⟨64,r⟩ : Value)) (child.guard entry))
      refine ⟨_,hardwareReturn out s tag,?_⟩
      obtain ⟨final,path,p⟩ := after out rs post
      apply CallReturn.segment path rfl s (post.boundary ready).2.1 (fun loc => loc "fgets" _ 29 _ lookup rfl)
      intro x hx; exact CallsEnd.of_returnThread hx p rfl
    · intros _ _ _ impossible; exact impossible.elim
    · intros _ _ _ impossible; exact impossible.elim
  exact (CallsInvariant.steps (fun loc => loc.enterFn enter) steps tail).mono (by omega)

end ProvableZdr.Llama2c.Musl.Stdio.Fgets
