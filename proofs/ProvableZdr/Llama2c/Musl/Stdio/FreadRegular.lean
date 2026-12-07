import ProvableZdr.Llama2c.Musl.Stdio.FreadLoop

namespace ProvableZdr.Llama2c.Musl.Stdio.Fread
open X86 X86Proofs X86Proofs.CFG X86Proofs.VM LinuxUser LinuxUserProofs LinuxUserProofs.VM Img

/-- Public one-item fread with an arbitrarily short buffered prefix and
any number of positive short refills before completion, EOF or error. -/
theorem regular_budget : ∀ limit, CallsBudgetAt image "fread" regularSpec limit (144*limit+100) := by
  intro limit c v m sizeCap hp s
  obtain ⟨⟨rfl,rfl⟩,r⟩ := hp
  change Call at c
  obtain ⟨t,w,k,entered,⟨j,bound,path⟩,regs,initial⟩ := startLoop r.entry r.ret r.geometry r.df s
  have taken : (takeCount c).toNat ≤ (size c).toNat := by unfold takeCount; rw [clipped_length]; exact Nat.min_le_right ..
  refine ⟨t,entered,?_⟩
  intro K L tid cur only α obs acc
  have start : CallsTaskEntry c.mem tid := ⟨cur,only⟩
  obtain ⟨b,eq⟩ := initial.frame.eq
  have nested : CallsTaskEntry k tid := start.of_tasks (by rw [eq]) (by rw [eq])
  have tail := regularLoop (L:=L) (tid:=tid) (obs:=obs) r s acc (limit-(takeCount c).toNat) (.start initial) regs
    (initial.live r.geometry r.unarmed) nested taken (by change (size c).toNat≤limit at sizeCap; omega)
  change (size c).toNat≤limit at sizeCap
  simp only [callsObserved,List.flatMap_nil,List.append_nil] at tail
  exact (CallsInvariant.steps (fun loc => loc.enterFn entered) path tail).mono (by unfold Memcpy.bound at bound; unfold loopBudget; omega)

theorem regular_contract : SatisfiesCalls image "fread" regularSpec := fun limit => ⟨_,regular_budget limit⟩

/-- All three public return paths clear the direction bit required by the next fread. -/
theorem regular_df {c o log} (post : regularSpec.post c o log) : o.values[22].get 1=0 :=
  post.2.2

theorem Result.items {c o log} (r : Result c o log) : word o.values 0=1 ∨ word o.values 0=0 := by
  cases r with
  | full _ one => exact .inl one
  | sticky _ _ _ zero => exact .inr zero
  | stopped _ _ _ _ _ zero => exact .inr zero

end ProvableZdr.Llama2c.Musl.Stdio.Fread
