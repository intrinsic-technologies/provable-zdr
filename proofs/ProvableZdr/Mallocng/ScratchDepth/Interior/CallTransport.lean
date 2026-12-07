import LinuxUserProofs.VM.CallContract
import LinuxUserProofs.VM.ExitCallTimers

namespace ProvableZdr.Mallocng.ScratchDepth.Interior

open X86 X86.UserProcess X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM

/-- A certified single-instruction syscall passes the same lifted arguments
    and continuation when its cursor store is refreshed. -/
theorem syscall_store {img : Image KernelData} {G : Image.Instrs engineMachine img}
    {base th s args m f F site cont stack}
    (hat : ThreadAt G base th s) (hs : th.step img = .kernel args m (.block f site cont stack))
    (hc : SysCall img f F site cont) (k : KernelData) :
    (th.withStore k).step img = .kernel args k (.block f site cont stack) := by
  obtain ⟨_, he⟩ | ⟨_, he, -⟩ := Thread.step_kernel hs <;> cases he
  obtain ⟨hone, body₀, hb, hargs⟩ := hc.block
  have hi := hat.index_eq_zero hc.func hone
  obtain ⟨e, he, _, is, _, hd, hbody, _⟩ := hat
  have hF := hc.func
  rw [Image.func_of_entry he, Option.some.injEq] at hF
  subst hF
  rw [hi, InstrsOn.drop_zero] at hd
  have hb' := ((G.fn _ _ he).block _ _ hb).block
  have hbare : Body.sysArgs th.cursor.body = some (List.range Reg.count) := by
    rw [hbody, ← hargs, ← hb']
    exact congrArg (fun p : Σ n, InstrsOn KernelData Target Target.sig n => Body.sysArgs p.2.block) hd.symm
  have hlast : ¬ th.index + 1 < (e.func.counts th.label).length := by omega
  rw [Thread.step_last (Image.func_of_entry he) hlast] at hs
  rw [Thread.step_last (t := th.withStore k) (Image.func_of_entry he) hlast]
  obtain ⟨fn, lbl, ix, ⟨scope, body, store⟩, stack⟩ := th
  change Body.sysArgs body = _ at hbare
  match body, hbare with
  | .terminate (.call ⟨.sys, a⟩ fr), _ =>
    change Thread.transfer img fn lbl stack (.call ⟨.sys, scope.select a, store⟩ (fr.eval scope)) = _ at hs
    change Thread.transfer img fn lbl stack (.call ⟨.sys, scope.select a, k⟩ (fr.eval scope)) = _
    by_cases hl : ∃ b, (fr.eval scope).target = .local b
    · obtain ⟨b, hl⟩ := hl
      rw [Thread.transfer_call_sys_of _ _ _ _ _ _ hl] at hs ⊢
      injection hs with h _ r
      rw [h, r]
    · rw [Thread.transfer_call_nonlocal _ _ _ _ _ _ fun b h => hl ⟨b,h⟩] at hs
      cases hs

private theorem terminator_return {n : Nat} (cm : CodeMap)
    (term : Terminator Target Target.sig Reg.count n) (v : Values Value n) (k k' : KernelData)
    (o : Output Value KernelData Reg.count) (ret : term.eval (dialect cm) v k = .returned o) :
    term.eval (dialect cm) v k' = .returned {o with store := k'} := by
  cases term <;> simp only [Terminator.eval] at ret ⊢
  all_goals first | contradiction | (cases ret <;> rfl) | split at ret <;> contradiction

/-- Expiry preserves the native return and its values at the matching
    pre-RET boundary, including when the instruction reads the return address. -/
theorem returned_expired {n : Nat} {cm : CodeMap} {body : Body KernelData n}
    (loc : ExpiryLocal cm body) {v : Values Value n} {k : KernelData} {o : Output Value KernelData Reg.count}
    (ret : body.eval (dialect cm) v k = .returned o)
    (file : OpenFileId) (timer : Timerfd.State) (dl : Deadline) (tm : TimeState) :
    body.eval (dialect cm) v (expiredKernel k file timer dl tm) =
      .returned {o with store := expiredKernel o.store file timer dl tm} := by
  induction body generalizing k with
  | terminate term =>
    have effect := terminator_return cm term v k (expiredKernel k file timer dl tm) o ret
    have same : o.store = k := by
      cases term <;> simp only [Block.eval,Terminator.eval] at ret
      all_goals first | contradiction | (cases ret <;> rfl) | split at ret <;> contradiction
    simpa only [Block.eval,same] using effect
  | letOp op operands tail ih =>
    obtain ⟨commute,_,remaining⟩ := loc
    simp only [Block.eval,dialect] at ret ⊢
    rw [commute]
    cases ran : op.eval cm (v.select operands) k with
    | none => rw [ran] at ret; contradiction
    | some pair =>
      obtain ⟨result,store⟩ := pair
      rw [ran] at ret
      exact ih remaining ret

end ProvableZdr.Mallocng.ScratchDepth.Interior
