import ProvableZdr.Llama2c.Musl.Fn.ExitHistory
import ProvableZdr.Llama2c.Musl.Stdio.Inv

namespace ProvableZdr.Llama2c.Exit.History
open X86 X86.Machine X86Proofs X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
open LinuxUser LinuxUserProofs LinuxUserProofs.VM LinuxUserProofs.Musl Img Musl.Stdio

private theorem sameTty {a b : KernelData} (h : VM.TimersExpired a b) (id : TtyId) : b.tty? id=a.tty? id := by
  induction h with
  | refl => rfl
  | expire _ _ _ _ _ ih => exact ih

/-- The final return-address push, task phase, backing writes and any timer
    expiries in _Exit preserve the tty counter seen after __stdio_exit. -/
theorem writtenAtSite {w : Regs} {m k : KernelData} {tid : Tid} (s : Session)
    (h : CallsKeptApart (push w m 21) k tid id []) : written s k=written s m := by
  obtain ⟨⟨task,phase,post,_,expired,frame⟩,_⟩ := h
  have view : k.tty? s.pty=m.tty? s.pty := by
    rw [frame]
    exact (sameTty expired s.pty).trans (by
      obtain ⟨_,back⟩ := memStore_kernel_eq m (w[4].get 64-8) (pc 21)
      unfold push
      rw [back]
      rfl)
  unfold written
  rw [view]

/-- The exact budget clause of the checked-error exit, at the store
    entering exit_group. The input bound may include a pending-output flush. -/
theorem terminalBudget {c : ExitCall} {tid U rs u} (s : Session)
    (h : Terminal tid c U rs u) (bound : ∀ w m, U rs w m → written s m ≤ Spec.Llama2c.outMax) :
    ExitThread image tid (fun k status => status=c.status ∧ written s k≤Spec.Llama2c.outMax) u := by
  obtain ⟨w,m,inv,_,ex⟩ := h
  exact ex.imp fun k status hst => ⟨hst.1,(writtenAtSite s hst.2).symm ▸ bound w m inv⟩

/-- A final stdio invariant alone supplies the byte bound; it may be
    produced by either the drained or pending-output shutdown hook. -/
theorem terminalStdio {c : ExitCall} {tid U rs u} {s : Session} {owns : KernelData → BitVec 64 → Nat → Prop}
    (h : Terminal tid c U rs u) (post : ∀ w m, U rs w m → ∃ files phase, StdioInv s owns files phase m) :
    ExitThread image tid (fun k status => status=c.status ∧ written s k≤Spec.Llama2c.outMax) u := by
  apply terminalBudget s h
  intro w m done
  obtain ⟨_,_,inv⟩ := post w m done
  have capped := inv.budget
  omega

end ProvableZdr.Llama2c.Exit.History
